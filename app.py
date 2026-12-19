"""App Hub - a small file server for your own apps.

Each app has its own page, its own rules (file types, size, quota, retention,
categories, who can open the page) and its own API keys with read / write /
delete permissions. Files can also be shared with public links.

Visitors register with an e-mail address and sign in with one-time codes sent
through the anonymous mail API of proxynova.com (adapted from
Anonymous_Mailer/example_sample_v2.py). Apps can be opened by registered users.

Data lives OUTSIDE the code folder: either in a local folder (default
~/apphub_data) or, when DATABASE_URL / S3_* are set, in Postgres and S3-compatible
object storage (Neon + Backblaze B2 on Render). Replacing this file never touches
your files or database.
"""
import base64, os, io, re, json, time, ssl, sqlite3, secrets, hashlib, hmac, html, ipaddress, math, mimetypes, shutil
import struct
import threading
import http.cookiejar
import urllib.error
import urllib.parse
import urllib.request
import certifi
import segno
from cryptography import x509
from cryptography.exceptions import InvalidSignature, InvalidTag, UnsupportedAlgorithm
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import padding as rsa_padding, rsa
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from datetime import datetime, timedelta, timezone
from functools import wraps
from flask import (Flask, request, session, redirect, url_for, abort, jsonify,
                   send_file, render_template, flash, g, Response)
from jinja2 import DictLoader
from markupsafe import Markup
from werkzeug.exceptions import HTTPException
from werkzeug.security import generate_password_hash, check_password_hash
from werkzeug.utils import secure_filename

# ---------------------------------------------------------------- paths and storage backends
DATA_DIR = os.environ.get("APPHUB_DATA", os.path.join(os.path.expanduser("~"), "apphub_data"))
FILES_DIR = os.path.join(DATA_DIR, "files")
TMP_DIR = os.path.join(DATA_DIR, "tmp")
DB_PATH = os.path.join(DATA_DIR, "hub.db")
for d in (DATA_DIR, FILES_DIR, TMP_DIR):
    os.makedirs(d, exist_ok=True)

# External backends (e.g. Render): DATABASE_URL replaces the hub.db SQLite file and
# S3_* replaces the local files/ folder. Without them the app keeps its original
# behaviour: SQLite + a local folder. Upload staging always uses TMP_DIR.
DATABASE_URL = os.environ.get("DATABASE_URL", "")
S3_ENDPOINT = os.environ.get("S3_ENDPOINT_URL", "")
S3_BUCKET = os.environ.get("S3_BUCKET", "")
S3_KEY_ID = os.environ.get("S3_ACCESS_KEY_ID", "")
S3_SECRET = os.environ.get("S3_SECRET_ACCESS_KEY", "")
USE_POSTGRES = bool(DATABASE_URL)
USE_S3 = bool(S3_BUCKET)

ACCOUNT_QUOTA_MB = float(os.environ.get("APPHUB_ACCOUNT_MB", "512"))  # free PythonAnywhere disk
GLOBAL_MAX_MB = float(os.environ.get("APPHUB_MAX_UPLOAD_MB", "100"))   # hard cap for any single request
DEFAULT_CATEGORIES = "updates,diagnostics,json,debug"


def _secret_key():
    env = os.environ.get("SECRET_KEY")
    if env and env.strip():
        return env
    if USE_POSTGRES:
        # A generated key lives on this server's disk. Hosts wipe that on a restart, and with the key
        # every saved e-mail token in the database becomes unreadable for good.
        raise RuntimeError("[apphub] SECRET_KEY is not set, so App Hub will not start: DATABASE_URL is set, and the "
                           "tokens saved in that database can only be read with one fixed SECRET_KEY. Set it in the "
                           "host's environment variables. If this database was used before, set the SAME value as "
                           "before; only for a new database make one with: "
                           "python -c \"import secrets; print(secrets.token_hex(32))\"")
    p = os.path.join(DATA_DIR, "secret_key")
    if not os.path.exists(p):
        with open(p, "w") as f:
            f.write(secrets.token_hex(32))
        os.chmod(p, 0o600)
    return open(p).read().strip()


app = Flask(__name__)
from werkzeug.middleware.proxy_fix import ProxyFix
# The host's proxy sets the scheme, host and client address (used by the per-network limits).
app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1)
app.secret_key = _secret_key()
app.config.update(MAX_CONTENT_LENGTH=int(GLOBAL_MAX_MB * 1024 * 1024),
                  SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Lax",
                  SESSION_COOKIE_SECURE=os.environ.get("APPHUB_INSECURE_COOKIES") != "1")

# ---------------------------------------------------------------- database
SCHEMA = """
CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS apps(
  id INTEGER PRIMARY KEY AUTOINCREMENT, slug TEXT UNIQUE NOT NULL, name TEXT NOT NULL,
  description TEXT DEFAULT '', color TEXT DEFAULT '#2f6690',
  categories TEXT DEFAULT '', allowed_ext TEXT DEFAULT '',
  max_file_mb REAL DEFAULT 25, quota_mb REAL DEFAULT 100,
  retention_days INTEGER DEFAULT 0, keep_versions INTEGER DEFAULT 0,
  page_access TEXT DEFAULT 'admin', page_pw_hash TEXT DEFAULT '',
  page_upload INTEGER DEFAULT 0, page_delete INTEGER DEFAULT 0,
  allow_share INTEGER DEFAULT 1, created_at REAL,
  public_read TEXT DEFAULT '', public_write TEXT DEFAULT '', public_signin INTEGER DEFAULT 0,
  user_category TEXT DEFAULT '', allowed_domains TEXT DEFAULT '', suspended INTEGER DEFAULT 0,
  page_show TEXT DEFAULT '', page_own INTEGER DEFAULT 0, page_who INTEGER DEFAULT 0,
  default_days INTEGER DEFAULT 0, tv_limit INTEGER DEFAULT 0, signed_read TEXT DEFAULT '',
  attest INTEGER DEFAULT 0, attest_package TEXT DEFAULT '', attest_cert TEXT DEFAULT '');
CREATE TABLE IF NOT EXISTS keys(
  id INTEGER PRIMARY KEY AUTOINCREMENT, app_id INTEGER NOT NULL, name TEXT,
  prefix TEXT, hash TEXT UNIQUE, can_read INTEGER DEFAULT 1, can_write INTEGER DEFAULT 0,
  can_delete INTEGER DEFAULT 0, created_at REAL, last_used REAL DEFAULT 0, revoked INTEGER DEFAULT 0,
  when_suspended INTEGER DEFAULT 0, categories TEXT DEFAULT '', own_files INTEGER DEFAULT 0,
  last_day TEXT DEFAULT '');
CREATE TABLE IF NOT EXISTS files(
  id TEXT PRIMARY KEY, app_id INTEGER NOT NULL, category TEXT, filename TEXT, size INTEGER,
  sha256 TEXT, mime TEXT, note TEXT DEFAULT '', version TEXT DEFAULT '', source TEXT,
  created_at REAL, downloads INTEGER DEFAULT 0, owner TEXT DEFAULT '',
  account TEXT DEFAULT '', device TEXT DEFAULT '', device_name TEXT DEFAULT '');
CREATE TABLE IF NOT EXISTS shares(
  token TEXT PRIMARY KEY, file_id TEXT NOT NULL, created_at REAL, expires_at REAL DEFAULT 0,
  max_downloads INTEGER DEFAULT 0, downloads INTEGER DEFAULT 0, revoked INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS log(
  id INTEGER PRIMARY KEY AUTOINCREMENT, app_id INTEGER, ts REAL, actor TEXT, action TEXT, details TEXT);
CREATE TABLE IF NOT EXISTS users(
  id INTEGER PRIMARY KEY AUTOINCREMENT, email TEXT UNIQUE NOT NULL,
  created_at REAL, last_login REAL DEFAULT 0, signed_out REAL DEFAULT 0);
CREATE TABLE IF NOT EXISTS user_codes(
  id INTEGER PRIMARY KEY AUTOINCREMENT, email TEXT NOT NULL, code_hash TEXT NOT NULL,
  purpose TEXT DEFAULT 'login', created_at REAL, expires_at REAL,
  used INTEGER DEFAULT 0, attempts INTEGER DEFAULT 0, app_id INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS user_tokens(
  app_id INTEGER NOT NULL, email TEXT NOT NULL, token TEXT NOT NULL,
  updated_at REAL, PRIMARY KEY(app_id, email));
CREATE TABLE IF NOT EXISTS app_members(
  app_id INTEGER NOT NULL, email TEXT NOT NULL, pw_hash TEXT DEFAULT '', created_at REAL,
  failed INTEGER DEFAULT 0, locked_until REAL DEFAULT 0, signed_out REAL DEFAULT 0, PRIMARY KEY(app_id, email));
CREATE TABLE IF NOT EXISTS app_blocks(
  app_id INTEGER NOT NULL, email TEXT NOT NULL, created_at REAL, PRIMARY KEY(app_id, email));
CREATE TABLE IF NOT EXISTS app_limits(
  app_id INTEGER NOT NULL, email TEXT NOT NULL, last_day TEXT NOT NULL, PRIMARY KEY(app_id, email));
CREATE TABLE IF NOT EXISTS app_sessions(
  token_hash TEXT PRIMARY KEY, app_id INTEGER NOT NULL, email TEXT NOT NULL,
  created_at REAL, last_used REAL, expires_at REAL, public_key TEXT DEFAULT '', key_hash TEXT DEFAULT '',
  device_name TEXT DEFAULT '', challenge TEXT DEFAULT '', challenge_at REAL DEFAULT 0,
  attest_ok INTEGER DEFAULT 0, attest_at REAL DEFAULT 0, attest_note TEXT DEFAULT '');
CREATE TABLE IF NOT EXISTS app_people(
  app_id INTEGER NOT NULL, email TEXT NOT NULL, tv_limit INTEGER, attest_free INTEGER DEFAULT 0,
  PRIMARY KEY(app_id, email));
CREATE TABLE IF NOT EXISTS phone_signins(
  page_hash TEXT PRIMARY KEY, poll_hash TEXT UNIQUE NOT NULL, app_id INTEGER NOT NULL, number TEXT NOT NULL,
  public_key TEXT NOT NULL, device_name TEXT DEFAULT '', state TEXT DEFAULT 'waiting', email TEXT DEFAULT '',
  created_at REAL, expires_at REAL);
CREATE TABLE IF NOT EXISTS hits(kind TEXT NOT NULL, who TEXT NOT NULL, ts REAL NOT NULL);
CREATE TABLE IF NOT EXISTS issues(
  file_id TEXT PRIMARY KEY, app_id INTEGER NOT NULL, type TEXT NOT NULL, label TEXT DEFAULT '',
  message TEXT DEFAULT '', title TEXT DEFAULT '', details TEXT DEFAULT '{}', version TEXT DEFAULT '',
  account TEXT DEFAULT '', device TEXT DEFAULT '', device_name TEXT DEFAULT '', created_at REAL,
  resolved_at REAL DEFAULT 0, admin_note TEXT DEFAULT '');
CREATE INDEX IF NOT EXISTS issues_app ON issues(app_id, created_at);
CREATE INDEX IF NOT EXISTS issues_account ON issues(account);
CREATE INDEX IF NOT EXISTS files_app ON files(app_id, category, created_at);
CREATE INDEX IF NOT EXISTS hits_kind ON hits(kind, who, ts);
"""


class Row(dict):
    """One result row. Works like sqlite3.Row: r["col"] and r[0] both work."""

    def __getitem__(self, key):
        return list(self.values())[key] if isinstance(key, int) else dict.__getitem__(self, key)


class Cursor:
    """Wraps a driver cursor so both backends return the same kind of rows."""

    def __init__(self, cur):
        self._cur = cur

    def _wrap(self, r):
        if r is None:
            return None
        if isinstance(r, dict):
            return Row(r)
        return Row(zip((d[0] for d in self._cur.description), r))

    def fetchone(self):
        return self._wrap(self._cur.fetchone())

    def fetchall(self):
        return [self._wrap(r) for r in self._cur.fetchall()]

    def __iter__(self):
        return iter(self.fetchall())

    @property
    def rowcount(self):
        return self._cur.rowcount


class SqliteCon:
    def __init__(self, path):
        self._con = sqlite3.connect(path)
        self._con.execute("PRAGMA foreign_keys=ON")

    def execute(self, sql, params=()):
        return Cursor(self._con.execute(sql, params))

    def executescript(self, sql):
        self._con.executescript(sql)

    def commit(self):
        self._con.commit()

    def close(self):
        self._con.close()


class PgCon:
    def __init__(self, url):
        import psycopg
        from psycopg.rows import dict_row
        self._con = psycopg.connect(url, row_factory=dict_row)

    def execute(self, sql, params=()):
        return Cursor(self._con.execute(sql.replace("?", "%s"), params))

    def executescript(self, sql):
        for stmt in (s for s in sql.split(";") if s.strip()):
            self._con.execute(stmt)

    def commit(self):
        self._con.commit()

    def close(self):
        self._con.close()


def connect():
    return PgCon(DATABASE_URL) if USE_POSTGRES else SqliteCon(DB_PATH)


def db():
    if "db" not in g:
        g.db = connect()
    return g.db


@app.teardown_appcontext
def _close(_e):
    con = g.pop("db", None)
    if con is not None:
        con.close()


SCHEMA_PG = SCHEMA.replace("INTEGER PRIMARY KEY AUTOINCREMENT", "BIGSERIAL PRIMARY KEY") \
                  .replace(" REAL", " DOUBLE PRECISION")

# Columns added after the first release. CREATE TABLE IF NOT EXISTS leaves an existing table as it
# was, so each one is added here when it is missing.
NEW_COLUMNS = [("apps", "public_read", "TEXT DEFAULT ''"), ("apps", "public_write", "TEXT DEFAULT ''"),
               ("apps", "public_signin", "INTEGER DEFAULT 0"), ("apps", "user_category", "TEXT DEFAULT ''"),
               ("apps", "allowed_domains", "TEXT DEFAULT ''"), ("apps", "suspended", "INTEGER DEFAULT 0"),
               ("files", "owner", "TEXT DEFAULT ''"), ("files", "account", "TEXT DEFAULT ''"),
               ("files", "device", "TEXT DEFAULT ''"), ("files", "device_name", "TEXT DEFAULT ''"),
               ("keys", "when_suspended", "INTEGER DEFAULT 0"), ("keys", "categories", "TEXT DEFAULT ''"),
               ("keys", "own_files", "INTEGER DEFAULT 0"), ("keys", "last_day", "TEXT DEFAULT ''"),
               ("apps", "page_show", "TEXT DEFAULT ''"), ("apps", "page_own", "INTEGER DEFAULT 0"),
               ("apps", "page_who", "INTEGER DEFAULT 0"), ("apps", "default_days", "INTEGER DEFAULT 0"),
               ("users", "signed_out", "REAL DEFAULT 0"), ("app_members", "signed_out", "REAL DEFAULT 0"),
               ("user_codes", "app_id", "INTEGER DEFAULT 0"),
               ("issues", "resolved_at", "REAL DEFAULT 0"), ("issues", "admin_note", "TEXT DEFAULT ''"),
               ("apps", "tv_limit", "INTEGER DEFAULT 0"), ("apps", "signed_read", "TEXT DEFAULT ''"),
               ("apps", "attest", "INTEGER DEFAULT 0"), ("apps", "attest_package", "TEXT DEFAULT ''"),
               ("apps", "attest_cert", "TEXT DEFAULT ''"),
               *[("app_sessions", c, "TEXT DEFAULT ''") for c in ("public_key", "key_hash", "device_name", "challenge",
                                                                 "attest_note")],
               ("app_sessions", "challenge_at", "REAL DEFAULT 0"), ("app_sessions", "attest_ok", "INTEGER DEFAULT 0"),
               ("app_sessions", "attest_at", "REAL DEFAULT 0")]
# What an app starts with when a column is added to a database that has the app already.
NEW_VALUES = {("apps", "tv_limit"): ("diverse-tv", 1), ("apps", "attest_package"): ("diverse-tv", "com.diversetv.tv"),
              ("apps", "attest_cert"): ("diverse-tv", "c421fc04eb56399e9e7df80eb6584a23c9b4dd21c021c7501b50a243d1ed25c9")}


def migrate(con):
    for table, column, kind in NEW_COLUMNS:
        have = [d[0] for d in con.execute(f"SELECT * FROM {table} LIMIT 0")._cur.description]
        if column not in have:
            if USE_POSTGRES:
                kind = kind.replace("REAL", "DOUBLE PRECISION")
            con.execute(f"ALTER TABLE {table} ADD COLUMN {column} {kind}")
            if (table, column) in NEW_VALUES:
                slug, value = NEW_VALUES[table, column]
                con.execute(f"UPDATE apps SET {column}=? WHERE slug=?", (value, slug))
    con.execute("CREATE INDEX IF NOT EXISTS files_owner ON files(app_id, owner)")


_c = connect()
_c.executescript(SCHEMA_PG if USE_POSTGRES else SCHEMA)
migrate(_c)
_c.commit()
_c.close()


def setting(key, default=None):
    r = db().execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
    return r[0] if r else default


def set_setting(key, value):
    db().execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                 (key, value))


def log(app_id, action, details="", actor=None):
    db().execute("INSERT INTO log(app_id,ts,actor,action,details) VALUES(?,?,?,?,?)",
                 (app_id, time.time(), actor or current_actor(), action, details))


def current_actor():
    if getattr(g, "api_key", None):
        return "key:" + g.api_key["name"]
    if getattr(g, "client_email", None):
        return "app user:" + g.client_email
    if getattr(g, "client", False):
        return "app client"
    if session.get("admin"):
        return "admin"
    if session.get("user"):
        return "user:" + session["user"]["email"]
    return "page visitor"


# ---------------------------------------------------------------- first-run setup code
SETUP_FILE = os.path.join(DATA_DIR, "SETUP_CODE.txt")


def ensure_setup_code():
    c = connect()
    has_admin = c.execute("SELECT 1 FROM settings WHERE key='admin_hash'").fetchone()
    c.close()
    if not has_admin and not os.path.exists(SETUP_FILE):
        code = secrets.token_hex(4).upper()
        with open(SETUP_FILE, "w") as f:
            f.write(code + "\n")
        os.chmod(SETUP_FILE, 0o600)
        # logged too, for hosts without a file browser (e.g. Render's dashboard)
        print(f"[apphub] no admin yet - setup code: {code} (also in {SETUP_FILE})", flush=True)


ensure_setup_code()

# ---------------------------------------------------------------- helpers
def now():
    return time.time()


def fmt_ts(ts):
    if not ts:
        return "-"
    return datetime.fromtimestamp(ts, timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def human(n):
    n = float(n or 0)
    for u in ("B", "KB", "MB", "GB"):
        if n < 1024 or u == "GB":
            return f"{n:.0f} {u}" if u == "B" else f"{n:.1f} {u}"
        n /= 1024


app.jinja_env.filters.update(ts=fmt_ts, human=human)


def split_list(s):
    return [x.strip().lower().lstrip(".") for x in (s or "").split(",") if x.strip()]


def categories(a):
    return split_list(a["categories"]) or ["general"]


def app_usage(app_id):
    r = db().execute("SELECT COUNT(*), COALESCE(SUM(size),0) FROM files WHERE app_id=?", (app_id,)).fetchone()
    return int(r[0]), int(r[1])


def total_usage():
    return int(db().execute("SELECT COALESCE(SUM(size),0) FROM files").fetchone()[0])


def get_app(slug):
    a = db().execute("SELECT * FROM apps WHERE slug=?", (slug,)).fetchone()
    if not a:
        abort(404)
    return a


# ---------------------------------------------------------------- file storage
# Local folder by default; S3-compatible object storage (e.g. Backblaze B2) when S3_BUCKET is set.
def object_key(app_id, fid):
    return f"files/{app_id}/{fid}"


def file_path(f):
    return os.path.join(FILES_DIR, str(f["app_id"]), f["id"])


_s3_client = None


def s3():
    global _s3_client
    if _s3_client is None:
        import boto3
        _s3_client = boto3.client("s3", endpoint_url=S3_ENDPOINT or None,
                                  aws_access_key_id=S3_KEY_ID or None,
                                  aws_secret_access_key=S3_SECRET or None)
    return _s3_client


def store_stored(tmp, app_id, fid):
    try:
        if USE_S3:
            s3().upload_file(tmp, S3_BUCKET, object_key(app_id, fid))
        else:
            os.makedirs(os.path.join(FILES_DIR, str(app_id)), exist_ok=True)
            shutil.move(tmp, os.path.join(FILES_DIR, str(app_id), fid))
    except Exception as e:
        # broad on purpose: the boto3/OS error classes differ per backend
        print(f"[apphub] file store error: {e}", flush=True)
        raise RuleError("The file store could not be written. The upload was not saved.")


def remove_stored(f):
    if USE_S3:
        s3().delete_object(Bucket=S3_BUCKET, Key=object_key(f["app_id"], f["id"]))
    else:
        try:
            os.remove(file_path(f))
        except OSError:
            pass


def remove_app_files(app_id):
    if USE_S3:
        while True:  # each call lists and deletes up to 1,000
            keys = [{"Key": o["Key"]} for o in
                    s3().list_objects_v2(Bucket=S3_BUCKET, Prefix=f"files/{app_id}/").get("Contents", [])]
            if not keys:
                break
            failed = (s3().delete_objects(Bucket=S3_BUCKET, Delete={"Objects": keys}) or {}).get("Errors")
            if failed:
                print(f"[apphub] {len(failed)} stored file(s) of app {app_id} could not be deleted", flush=True)
                break
    else:
        shutil.rmtree(os.path.join(FILES_DIR, str(app_id)), ignore_errors=True)


def _stream_body(body):
    try:
        yield from body.iter_chunks(256 * 1024)
    finally:
        body.close()


def remove_file_row(f, reason, keep_issue=False):
    remove_stored(f)
    if not keep_issue:
        db().execute("DELETE FROM issues WHERE file_id=?", (f["id"],))
    db().execute("DELETE FROM shares WHERE file_id=?", (f["id"],))
    db().execute("DELETE FROM files WHERE id=?", (f["id"],))
    log(f["app_id"], "File deleted", f"{f['filename']} ({f['category']}) - {reason}")


def enforce_retention(a):
    """Apply the app's retention rules: max age and versions kept per category."""
    con = db()
    if a["retention_days"] and a["retention_days"] > 0:
        cutoff = now() - a["retention_days"] * 86400
        for f in con.execute("SELECT * FROM files WHERE app_id=? AND created_at<?", (a["id"], cutoff)).fetchall():
            remove_file_row(f, f"older than {a['retention_days']} days")
        con.execute("DELETE FROM issues WHERE app_id=? AND created_at<?", (a["id"], cutoff))
    if a["keep_versions"] and a["keep_versions"] > 0:
        for row in con.execute("SELECT DISTINCT category FROM files WHERE app_id=?", (a["id"],)).fetchall():
            cat = row[0]
            # Users' own files (owner set) are not versions of each other, so they are never counted.
            rows = con.execute("SELECT * FROM files WHERE app_id=? AND category=? AND COALESCE(owner,'')=''"
                               " ORDER BY created_at DESC", (a["id"], cat)).fetchall()
            for f in rows[a["keep_versions"]:]:
                remove_file_row(f, f"only newest {a['keep_versions']} kept", keep_issue=True)
    con.commit()


class RuleError(Exception):
    """A broken rule. [reason] is a short fixed word for programs; the message is for people."""

    def __init__(self, message, reason="rule"):
        super().__init__(message)
        self.reason = reason


def sender_device():
    """The device that sent this request, from headers X-Device-Id and X-Device-Name (both optional)."""
    def clean(v, n):
        return re.sub(r"[^\w .:()+-]", "", v or "").strip()[:n]
    return clean(request.headers.get("X-Device-Id"), 40), clean(request.headers.get("X-Device-Name"), 60)


# ---------------------------------------------------------------- issues reported by users
# An app sends an issue as a small JSON file: {"type","label","message","title", ...anything else}, to
# the category "issues", or as issue-*.json to "reports" (DiverseTV does that while an app has no
# "issues" category). What it says is kept in the issues table too, so the Issues page needs no file
# reads and an issue outlives its file when "keep only newest N" removes that.
ISSUES_KEPT = 5000  # per app; older ones whose file is gone are dropped


def is_issue_file(category, filename):
    name = filename.lower()
    return name.endswith(".json") and (category == "issues" or (category == "reports" and name.startswith("issue-")))


def save_issue(f, raw):
    """Records the issue in file row [f], whose content is [raw]. Anyone may have written it."""
    def clean(v, n):
        if isinstance(v, (dict, list)):
            v = json.dumps(v, ensure_ascii=False)
        v = "" if v is None else str(v)
        # Postgres takes neither NUL nor lone surrogates, and both are valid in JSON.
        return v.encode("utf-8", "ignore").decode().replace("\0", "").strip()[:n]
    try:
        data = json.loads(raw)
        data = {clean(k, 40): clean(v, 2000 if k == "message" else 300)
                for k, v in list(data.items())[:40]} if isinstance(data, dict) else {}
    except (ValueError, RecursionError):
        data = {}
    kind = re.sub(r"[^a-z0-9_-]", "", data.pop("type", "").lower())[:40] or "other"
    label = data.pop("label", "")[:80] or kind.replace("_", " ").capitalize()
    message, title = data.pop("message", ""), data.pop("title", "")
    details = {k: v for k, v in data.items() if k and v}
    con = db()
    con.execute("INSERT INTO issues(file_id,app_id,type,label,message,title,details,version,account,device,"
                "device_name,created_at) VALUES(?,?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT(file_id) DO NOTHING",
                (f["id"], f["app_id"], kind, label, message, title, json.dumps(details, ensure_ascii=False),
                 f["version"] or details.get("version", "")[:50], f["account"] or "",
                 f["device"] or details.get("device", "")[:40], f["device_name"] or details.get("model", "")[:60],
                 f["created_at"]))
    con.execute("DELETE FROM issues WHERE app_id=? AND file_id NOT IN (SELECT id FROM files) AND file_id NOT IN "
                "(SELECT file_id FROM issues WHERE app_id=? ORDER BY created_at DESC LIMIT ?)",
                (f["app_id"], f["app_id"], ISSUES_KEPT))


def import_issues():
    """Records issue files that arrived before the issues table existed."""
    con = db()
    for f in con.execute("SELECT f.* FROM files f LEFT JOIN issues i ON i.file_id=f.id WHERE i.file_id IS NULL "
                         "AND f.size<=? AND LOWER(f.filename) LIKE ? AND (f.category='issues' OR "
                         "(f.category='reports' AND LOWER(f.filename) LIKE ?)) ORDER BY f.created_at DESC LIMIT 100",
                         (CLIENT_JSON_MAX, "%.json", "issue-%")).fetchall():
        try:
            raw = read_stored(f)
        except HTTPException:
            continue  # the file store did not answer: tried again next time
        save_issue(f, raw)
    con.commit()


def store_upload(a, fs, category, note="", version="", owner=""):
    """Validate an uploaded file against the app's rules and store it. Returns the file row."""
    if not fs or not fs.filename:
        raise RuleError("No file was sent (form field name must be 'file').")
    name = secure_filename(fs.filename) or "file"
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    allowed = split_list(a["allowed_ext"])
    if allowed and ext not in allowed:
        raise RuleError(f"File type '.{ext}' is not allowed for {a['name']}. Allowed: {', '.join(allowed)}")
    category = (category or "").strip().lower() or categories(a)[0]
    if category not in categories(a):
        raise RuleError(f"Unknown category '{category}'. Allowed: {', '.join(categories(a))}")
    if not key_may(category):
        raise RuleError(f"This key may not use the category '{category}'.", "key_category")
    note, version = (note or "").replace("\0", ""), (version or "").replace("\0", "")
    tmp = os.path.join(TMP_DIR, secrets.token_hex(8))
    h, size, limit = hashlib.sha256(), 0, int(a["max_file_mb"] * 1024 * 1024)
    try:
        with open(tmp, "wb") as out:
            while True:
                chunk = fs.stream.read(1024 * 256)
                if not chunk:
                    break
                size += len(chunk)
                if size > limit:
                    raise RuleError(f"File is larger than this app's limit of {a['max_file_mb']:g} MB.")
                h.update(chunk)
                out.write(chunk)
        _, used = app_usage(a["id"])
        if used + size > a["quota_mb"] * 1024 * 1024:
            raise RuleError(f"Storage quota for {a['name']} ({a['quota_mb']:g} MB) would be exceeded. "
                            f"Used: {human(used)}.")
        if total_usage() + size > ACCOUNT_QUOTA_MB * 1024 * 1024 * 0.95:
            raise RuleError("The server is almost out of disk space.")
        fid = secrets.token_hex(12)
        issue = None
        if is_issue_file(category, name) and size <= CLIENT_JSON_MAX:
            with open(tmp, "rb") as fh:
                issue = fh.read()
        store_stored(tmp, a["id"], fid)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    mime = mimetypes.guess_type(name)[0] or "application/octet-stream"
    device, device_name = sender_device()
    db().execute("INSERT INTO files(id,app_id,category,filename,size,sha256,mime,note,version,source,created_at,owner,"
                 "account,device,device_name) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                 (fid, a["id"], category, name, size, h.hexdigest(), mime, (note or "")[:500],
                  (version or "")[:50], current_actor(), now(), owner,
                  owner or getattr(g, "client_email", None) or "", device, device_name))
    log(a["id"], "File uploaded", f"{name} ({category}, {human(size)})")
    row = db().execute("SELECT * FROM files WHERE id=?", (fid,)).fetchone()
    if issue is not None:
        save_issue(row, issue)
    db().commit()
    enforce_retention(a)
    return row


def send_stored(f, count=True):
    if USE_S3:
        # boto3 raises for missing keys and unreachable endpoints alike; either
        # way the file cannot be served.
        try:
            body = s3().get_object(Bucket=S3_BUCKET, Key=object_key(f["app_id"], f["id"]))["Body"]
        except Exception:
            abort(410, "The stored file is missing.")
    else:
        body, p = None, file_path(f)
        if not os.path.exists(p):
            abort(410, "The stored file is missing on disk.")
    if count:
        db().execute("UPDATE files SET downloads=downloads+1 WHERE id=?", (f["id"],))
        db().commit()
    if USE_S3:
        resp = Response(_stream_body(body), mimetype=f["mime"] or "application/octet-stream")
        resp.headers.set("Content-Disposition", "attachment", filename=f["filename"])
    else:
        resp = send_file(p, mimetype=f["mime"] or "application/octet-stream", as_attachment=True,
                         download_name=f["filename"], conditional=True, max_age=0)
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["X-File-SHA256"] = f["sha256"]
    return resp


VIEW_MAX = 2 * 1024 * 1024  # larger JSON files are download-only
VIEW_TEXT_MAX = 10 * 1024 * 1024


def can_preview(f):
    return f["filename"].lower().endswith(".json") and f["size"] <= VIEW_MAX


app.jinja_env.globals.update(can_preview=can_preview)


def read_stored(f):
    try:
        if USE_S3:
            body = s3().get_object(Bucket=S3_BUCKET, Key=object_key(f["app_id"], f["id"]))["Body"]
            return b"".join(_stream_body(body))
        with open(file_path(f), "rb") as fh:
            return fh.read()
    except Exception:  # the boto3/OS error classes differ per backend
        abort(410, "The stored file is missing.")


def pretty_json(data):
    """Indented text and True, or the text as stored and False when it cannot be formatted."""
    try:
        parts, size = [], 0
        for part in json.JSONEncoder(indent=2, ensure_ascii=False).iterencode(json.loads(data)):
            parts.append(part)
            size += len(part)
            if size > VIEW_TEXT_MAX:  # deep nesting can make a small file huge once indented
                raise ValueError("too large once indented")
        return "".join(parts), True
    except (ValueError, RecursionError):
        return data.decode("utf-8", "replace"), False


def create_share(f, days, max_dl):
    days, max_dl = min(days or 0, 36500), min(max_dl or 0, 10 ** 9)
    tok = secrets.token_urlsafe(18)
    exp = now() + days * 86400 if days and days > 0 else 0
    db().execute("INSERT INTO shares(token,file_id,created_at,expires_at,max_downloads) VALUES(?,?,?,?,?)",
                 (tok, f["id"], now(), exp, max(0, int(max_dl or 0))))
    log(f["app_id"], "Share link created", f"{f['filename']} (expires: {fmt_ts(exp) if exp else 'never'}, "
                                           f"max downloads: {max_dl or 'unlimited'})")
    db().commit()
    return tok


def share_state(s):
    if s["revoked"]:
        return "revoked"
    if s["expires_at"] and s["expires_at"] < now():
        return "expired"
    if s["max_downloads"] and s["downloads"] >= s["max_downloads"]:
        return "used up"
    return "active"


app.jinja_env.globals.update(share_state=share_state)

# ---------------------------------------------------------------- web auth + CSRF
def csrf_token():
    if "csrf" not in session:
        session["csrf"] = secrets.token_urlsafe(24)
    return session["csrf"]


def csp_nonce():
    """Marks this page's own scripts: the Content-Security-Policy lets no other script run."""
    if "nonce" not in g:
        g.nonce = secrets.token_urlsafe(16)
    return g.nonce


app.jinja_env.globals.update(csrf_token=csrf_token, csp_nonce=csp_nonce)


def stamp(*parts):
    """A keyed fingerprint. Kept in a session, it ends that session once one of the parts changes."""
    text = "\0".join(str(p) for p in parts).encode("utf-8", "replace")
    return hmac.new(app.secret_key.encode(), b"apphub-stamp:" + text, hashlib.sha256).hexdigest()


ADMIN_DAYS = 7  # an admin logs in again after this long


def admin_stamp():
    """Changes with the admin password, "Sign out all browsers" and the two-step login."""
    return stamp("admin", setting("admin_hash"), setting("admin_epoch", ""), setting("totp_secret", ""))


def admin_pass():
    """What a logged-in admin's session holds: when the login was, and what it was based on."""
    return f"{int(now())}.{admin_stamp()}"


def fresh(value, seconds):
    """True for an admin_pass() value that still holds and is not older than [seconds]."""
    t, _, mark = value.partition(".") if isinstance(value, str) else ("", "", "")
    return t.isdigit() and int(t) > now() - seconds and secrets.compare_digest(mark, admin_stamp())


def end_old_sessions():
    """Drops sign-ins from this browser's session that were ended on the server since."""
    if "admin" in session and not (setting("admin_hash") and fresh(session["admin"], ADMIN_DAYS * 86400)):
        session.pop("admin")
    user = session.get("user")
    if user:
        row = db().execute("SELECT signed_out FROM users WHERE email=?", (user["email"],)).fetchone()
        if row and row["signed_out"] and row["signed_out"] >= user.get("at", 0):
            session.pop("user")


@app.before_request
def _guards():
    if (request.scheme == "http" and "pythonanywhere.com" in request.host
            and request.method in ("GET", "HEAD")):
        return redirect(request.url.replace("http://", "https://", 1), 301)
    is_api = request.path.startswith("/api/")
    # Postgres takes no NUL characters. An API body is left alone: reading it here would use it up.
    texts = [request.path, *request.args.values(), *([] if is_api else request.form.values())]
    if any("\0" in t for t in texts):
        abort(400, "That contains a character that is not allowed.")
    if is_api:
        return
    end_old_sessions()
    if request.method == "POST":
        token = session.get("csrf")
        if not token or not secrets.compare_digest(request.form.get("csrf", "").encode(), token.encode()):
            abort(400, "Form expired - go back, reload the page and try again.")


@app.after_request
def _headers(resp):
    resp.headers.setdefault("X-Frame-Options", "DENY")
    resp.headers.setdefault("Referrer-Policy", "no-referrer")
    resp.headers.setdefault("X-Content-Type-Options", "nosniff")
    script = f"'nonce-{g.nonce}'" if "nonce" in g else "'none'"
    resp.headers.setdefault("Content-Security-Policy",
                            f"default-src 'none'; script-src {script}; style-src 'unsafe-inline'; img-src 'self' data:; "
                            "form-action 'self'; base-uri 'none'; frame-ancestors 'none'")
    resp.headers.setdefault("Cache-Control", "no-store")
    if request.is_secure:
        resp.headers.setdefault("Strict-Transport-Security", "max-age=31536000")
    return resp


def admin_only(fn):
    @wraps(fn)
    def w(*a, **k):
        if not setting("admin_hash"):
            return redirect(url_for("setup"))
        if not session.get("admin"):
            return redirect(url_for("login", next=request.path))
        return fn(*a, **k)
    return w


# ---------------------------------------------------------------- limits per network
FREE_GUESSES = 5               # wrong passwords or codes from one network before it has to wait
LONGEST_WAIT = 60 * 60         # the wait starts at a minute and doubles with each further wrong one
FREE_GUESSES_ALL = 50          # the same over all networks together, for the admin login and setup
LONGEST_WAIT_ALL = 15 * 60


def network():
    """Who a limit counts for: an IPv4 address, or an IPv6 home (/64), which can change its own end."""
    addr = request.remote_addr or "?"
    try:
        ip = ipaddress.ip_address(addr)
    except ValueError:
        return addr
    return str(ipaddress.ip_network(f"{ip}/64", strict=False)) if ip.version == 6 else addr


def network_wait(kind, limit, count=True):
    """0, or the seconds to wait when this network made [limit] [kind] calls in the last hour.
    Counts this call, unless [count] is off."""
    who, t, con = network(), now(), db()
    con.execute("DELETE FROM hits WHERE ts<?", (t - 86400,))
    rows = con.execute("SELECT ts FROM hits WHERE kind=? AND who=? AND ts>? ORDER BY ts", (kind, who, t - 3600)).fetchall()
    wait = max(1, math.ceil(rows[0]["ts"] + 3600 - t)) if len(rows) >= limit else 0
    if count and not wait:
        con.execute("INSERT INTO hits(kind,who,ts) VALUES(?,?,?)", (kind, who, t))
    con.commit()
    return wait


def too_many_text(wait):
    return f"Too many tries from this network. Try again in {wait_text(wait)} (minutes:seconds)."


def growing_wait(kind, who, free, longest):
    """0, or the seconds left to wait after too many wrong guesses in the last day."""
    n, last = db().execute("SELECT COUNT(*) AS n, MAX(ts) AS last FROM hits WHERE kind=? AND who=? AND ts>?",
                           (kind, who, now() - 86400)).fetchone().values()
    if n < free:
        return 0
    return max(0, math.ceil(last + min(longest, 60 * 2 ** min(n - free, 10)) - now()))


KNOWN_COOKIE, KNOWN_DAYS = "apphub_known", 180


def known_browser():
    """True for a browser the admin has logged in with. Strangers guessing from many networks slow
    down all others, so they cannot lock the owner out of this one."""
    t, _, mark = request.cookies.get(KNOWN_COOKIE, "").partition(".")
    return t.isdigit() and len(t) < 12 and int(t) > now() - KNOWN_DAYS * 86400 and \
        secrets.compare_digest(mark.encode(), stamp("known", t).encode())


def remember_browser(resp):
    t = str(int(now()))
    resp.set_cookie(KNOWN_COOKIE, f"{t}.{stamp('known', t)}", max_age=KNOWN_DAYS * 86400, httponly=True,
                    samesite="Lax", secure=app.config["SESSION_COOKIE_SECURE"])
    return resp


def guess(kind, right, overall=False):
    """Checks a secret typed into a web page: None when [right]() holds, or the message to show.
    While a network has to wait nothing is checked, so guesses made then learn nothing. With
    [overall], wrong ones from all networks count together too, except from a known browser."""
    counted = [(network(), FREE_GUESSES, LONGEST_WAIT)]
    if overall and not known_browser():
        counted.append(("*", FREE_GUESSES_ALL, LONGEST_WAIT_ALL))
    wait = max(growing_wait(kind, *c) for c in counted)
    if wait:
        return too_many_text(wait)
    if right():
        return None
    for who, *_ in counted:
        db().execute("INSERT INTO hits(kind,who,ts) VALUES(?,?,?)", (kind, who, now()))
    db().commit()
    return ""


def forget_guesses(kind):
    """After a complete login: this network starts from zero."""
    db().execute("DELETE FROM hits WHERE kind=? AND who=?", (kind, network()))
    db().commit()


def member(app_id, email):
    """This app's entry for [email] on its People list, or None."""
    return db().execute("SELECT * FROM app_members WHERE app_id=? AND email=?", (app_id, email)).fetchone()


def blocked(app_id, email):
    return db().execute("SELECT 1 FROM app_blocks WHERE app_id=? AND email=?", (app_id, email)).fetchone() is not None


def today():
    return datetime.fromtimestamp(now(), timezone.utc).date().isoformat()


def day_after(days):
    return (datetime.fromtimestamp(now(), timezone.utc).date() + timedelta(days=days)).isoformat()


def read_day(text):
    """A date written as YYYY-MM-DD, or RuleError."""
    text = (text or "").strip()
    try:
        if not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", text):
            raise ValueError
        datetime.strptime(text, "%Y-%m-%d")
    except ValueError:
        raise RuleError("Nothing was changed: write the date as YYYY-MM-DD.")
    return text


def last_day(app_id, email):
    """The last day (YYYY-MM-DD, UTC, that day included) [email] may use the app, or None for no limit.
    An empty date in the table also means no limit, and that the default period is not for them."""
    r = db().execute("SELECT last_day FROM app_limits WHERE app_id=? AND email=?", (app_id, email)).fetchone()
    return r[0] or None if r else None


def start_period(a, email):
    """Gives a new person the app's default access period, at their first sign-in. Call it once they
    have proved who they are. Anyone with an entry in app_limits already had theirs."""
    if a["default_days"]:
        done = db().execute("INSERT INTO app_limits(app_id,email,last_day) VALUES(?,?,?) ON CONFLICT(app_id,email) "
                            "DO NOTHING", (a["id"], email, day_after(a["default_days"]))).rowcount
        if done:
            log(a["id"], f"New user: access until {day_after(a['default_days'])}", email)
        db().commit()


def keep_without_period(a):
    """Marks everyone who uses the app already as having no limit, when a default period is turned on."""
    sources = ["SELECT email FROM app_sessions WHERE app_id=?", "SELECT email FROM user_tokens WHERE app_id=?",
               "SELECT email FROM app_members WHERE app_id=?", "SELECT account FROM files WHERE app_id=? AND account<>''"]
    emails = {r[0] for q in sources for r in db().execute(q, (a["id"],)).fetchall()}
    if a["page_access"] == "users":  # who opened the page was never written down
        emails |= {r[0] for r in db().execute("SELECT email FROM users").fetchall()}
    for email in emails:
        db().execute("INSERT INTO app_limits(app_id,email,last_day) VALUES(?,?,'') ON CONFLICT(app_id,email) DO NOTHING",
                     (a["id"], email))


def refusal(a, email):
    """Why [email] may not use app [a], or None. A block and a time limit that has passed beat
    everything; a listed person may have any address; everyone else must match the app's allowed
    e-mail domains, when it has any."""
    if blocked(a["id"], email):
        return f"{email} may not use {a['name']}."
    until = last_day(a["id"], email)
    if until and until < today():
        return f"The access of {email} to {a['name']} ended on {until}."
    if a["page_access"] == "listed":
        return None if member(a["id"], email) else f"{email} is not on the list of people for {a['name']}."
    domains = split_list(a["allowed_domains"])
    if domains and email.rsplit("@", 1)[-1] not in domains:
        return f"{a['name']} only accepts e-mail addresses at {', '.join(domains)}."
    return None


def member_stamp(a, m):
    return stamp("member", a["id"], m["email"], m["pw_hash"], m["signed_out"] or 0)


def password_person(a):
    """The listed person this browser signed in as with a password, while that password still stands."""
    entry = session.get("members", {}).get(str(a["id"]))
    if not isinstance(entry, list):
        return None
    m = member(a["id"], entry[0])
    return m["email"] if m and m["pw_hash"] and secrets.compare_digest(entry[1], member_stamp(a, m)) else None


def page_passes():
    """{app id: stamp} of the page passwords this browser has entered."""
    passes = session.get("apps")
    return passes if isinstance(passes, dict) else {}


def has_page_password(a):
    return secrets.compare_digest(page_passes().get(str(a["id"]), ""), stamp("page", a["id"], a["page_pw_hash"]))


def viewer_email(a):
    """The address this browser is signed in with, if it may use the app, or None."""
    email = listed_email(a) or (session.get("user") or {}).get("email")
    return email if email and not refusal(a, email) else None


def visible_sql(a):
    """Which of the app's files this browser may see on its web page, as (condition, arguments).
    The admin sees all; others what the Rules page allows, and never users' own (owner) files."""
    if session.get("admin"):
        return "1=1", []
    ways, args = ["1=0"], []
    shown = split_list(a["page_show"])
    if shown:
        ways, args = ways + [f"category IN ({','.join('?' * len(shown))})"], args + shown
    email = viewer_email(a) if a["page_own"] else None
    if email:
        ways, args = ways + ["account=?"], args + [email]
    return f"COALESCE(owner,'')='' AND ({' OR '.join(ways)})", args


def unlisted(a, email):
    """True when only the People list stands in the way of [email]. A stranger must not learn that from
    the sign-in calls, so there such an address gets the same answers as a listed one (see send_code)."""
    return a["page_access"] == "listed" and not member(a["id"], email) and not blocked(a["id"], email) \
        and (last_day(a["id"], email) or "9999") >= today()


def person(a, email):
    """What the admin set for one person in this app: {tv_limit (None = the app's), attest_free}."""
    r = db().execute("SELECT * FROM app_people WHERE app_id=? AND email=?", (a["id"], email)).fetchone()
    return r or dict(tv_limit=None, attest_free=0)


def tv_limit(a, email):
    """How many TVs [email] may be signed in on at once; 0 = any number."""
    own = person(a, email)["tv_limit"]
    return a["tv_limit"] if own is None else own


def tvs_of(a, email):
    """The sign-ins of [email] in this app, oldest first. Each one is a TV."""
    return db().execute("SELECT * FROM app_sessions WHERE app_id=? AND email=? AND expires_at>? ORDER BY created_at",
                        (a["id"], email, now())).fetchall()


def tv_info(a, email):
    p = person(a, email)
    return dict(tvs=tvs_of(a, email), tv_own=p["tv_limit"], attest_free=p["attest_free"])


def listed_email(a):
    """The address this browser is signed in with as one of the app's listed people, or None."""
    if a["page_access"] != "listed":
        return None
    by_password = password_person(a)
    by_code = (session.get("user") or {}).get("email")
    for email in (by_password, by_code):
        if email and not refusal(a, email):
            return email
    return None


# How far an app is suspended (apps.suspended). Nothing is ever deleted. 1 was first and stays as it is.
SERVICES, FULL, SIGNIN, FULL_KEEP = 1, 2, 3, 4
LEVELS = {
    SIGNIN: ("signin", "No new sign-ins", "Nobody can sign in or register. People already signed in carry on as before."),
    SERVICES: ("services", "Online services off", "No sign-in, sync, updates, page or share links. An app that also works "
               "without App Hub, such as DiverseTV, keeps running on devices already signed in."),
    FULL_KEEP: ("full_keep", "Full stop, keep everyone signed in", "Online services off, and the app is told to lock its "
                "screens. After you resume, people carry on without signing in. Only works in apps that support it: "
                "DiverseTV up to 1.3 does not lock yet and keeps playing."),
    FULL: ("full", "Full stop, everyone signs in again", "Online services off, and everyone is signed out. DiverseTV (1.2 "
           "and later) closes to its sign-in screen within about 10 minutes of use. After you resume, everyone needs a new "
           "e-mail code or their password."),
}
app.jinja_env.globals.update(LEVELS=LEVELS)


def closed(a):
    return a["suspended"] in (SERVICES, FULL, FULL_KEEP)


def page_access(a):
    """What the current browser may do on this app's page."""
    if session.get("admin"):
        return dict(view=True, upload=True, delete=True, share=bool(a["allow_share"]), admin=True)
    if closed(a):
        return dict(view=False, upload=False, delete=False, share=False, admin=False)
    ok = (a["page_access"] == "public"
          or (a["page_access"] == "password" and has_page_password(a))
          or (a["page_access"] == "users" and session.get("user") and not refusal(a, session["user"]["email"]))
          or listed_email(a) is not None)
    return dict(view=ok, upload=ok and bool(a["page_upload"]), delete=ok and bool(a["page_delete"]),
                share=False, admin=False)


def safe_next(n, default):
    """[n] when it is a path on this site, else [default]. Browsers drop tabs and line breaks from an
    address and read a backslash as a slash, so "/<tab>/evil.example" would lead elsewhere."""
    if not n or not n.startswith("/") or n.startswith("//") or re.search(r"[\x00-\x1f\x7f\\]", n):
        return default
    return n

# ---------------------------------------------------------------- API auth
def api_error(msg, code, **extra):
    r = jsonify(ok=False, error=msg, **extra)
    r.status_code = code
    return r


def suspended_text(a):
    return f"{a['name']} is suspended for now. Try again later."


def api_suspended(a):
    """None, or the reply of every API call while the app is closed. The reason says what to do with
    the sign-in: "app_suspended" keeps it, "not_allowed" ends it (apps already lock their user out
    on that one). "suspended" says how far: on "full" an app locks its screens."""
    if not closed(a):
        return None
    status, reason = (403, "not_allowed") if a["suspended"] == FULL else (503, "app_suspended")
    return api_error(suspended_text(a), status, reason=reason,
                     suspended="services" if a["suspended"] == SERVICES else "full")


def json_body():
    """The request's JSON object, or {} for anything else. Text is made safe to store and compare."""
    try:
        body = request.get_json(silent=True)
    except RecursionError:
        return {}
    return {k: v.encode("utf-8", "ignore").decode() if isinstance(v, str) else v
            for k, v in body.items()} if isinstance(body, dict) else {}


def key_may(category, owner=""):
    """Whether the API key of this call, if it has one, may touch files of [category]."""
    key = g.get("api_key")
    if not key:
        return True
    allowed = split_list(key["categories"])
    return (not allowed or category in allowed) and (not owner or bool(key["own_files"]))


def api(perm):
    def deco(fn):
        @wraps(fn)
        def w(*a, **k):
            raw = request.headers.get("X-API-Key") or ""
            auth = request.headers.get("Authorization", "")
            if not raw and auth.lower().startswith("bearer "):
                raw = auth[7:].strip()
            if not raw:
                return api_error("Missing API key (send header 'X-API-Key' or 'Authorization: Bearer ...').", 401)
            key = db().execute("SELECT * FROM keys WHERE hash=? AND revoked=0",
                               (hashlib.sha256(raw.encode()).hexdigest(),)).fetchone()
            if not key:
                return api_error("Invalid or revoked API key.", 401)
            if key["last_day"] and key["last_day"] < today():
                return api_error(f"This API key expired on {key['last_day']}. Ask the admin for a new one.", 401,
                                 reason="key_expired")
            if not key["can_" + perm]:
                return api_error(f"This key does not have '{perm}' permission.", 403)
            g.api_key = key
            g.app_row = db().execute("SELECT * FROM apps WHERE id=?", (key["app_id"],)).fetchone()
            db().execute("UPDATE keys SET last_used=? WHERE id=?", (now(), key["id"]))
            db().commit()
            # The owner's own keys can be set to work on, e.g. to publish an update meanwhile.
            return (None if key["when_suspended"] else api_suspended(g.app_row)) or fn(*a, **k)
        return w
    return deco


def api_email():
    """The e-mail address of a user call: (address, None), or (None, error reply) when it is not an
    address or may not use this app. Checked first, so a refusal sends no mail and uses up no code."""
    email = json_body().get("email")
    email = email.strip().lower()[:254] if isinstance(email, str) else ""
    if not EMAIL_RE.fullmatch(email):
        return None, api_error("That is not a valid e-mail address.", 400, reason="invalid_email")
    g.unlisted = bool(g.get("client")) and unlisted(g.app_row, email)
    bad = (None if g.unlisted else api_refused(email)) or no_sign_ins()
    return (None, bad) if bad else (email, None)


def no_sign_ins():
    """None, or the reply while the app takes no new sign-ins."""
    if g.app_row["suspended"] != SIGNIN or (g.get("api_key") and g.api_key["when_suspended"]):
        return None
    return api_error(f"{g.app_row['name']} takes no sign-ins for now. Try again later.", 503,
                     reason="app_suspended", suspended="signin")


def file_json(f):
    return dict(id=f["id"], filename=f["filename"], category=f["category"], size=f["size"],
                sha256=f["sha256"], mime=f["mime"], note=f["note"], version=f["version"],
                uploaded_at=datetime.fromtimestamp(f["created_at"], timezone.utc).isoformat(),
                downloads=f["downloads"], account=f["account"] or None, device=f["device"] or None,
                device_name=f["device_name"] or None,
                download_url=url_for("api_download", fid=f["id"], _external=True))


def rules_json(a):
    return dict(app=a["slug"], name=a["name"], categories=categories(a),
                sign_in="listed people" if a["page_access"] == "listed" else "any e-mail",
                allowed_domains=split_list(a["allowed_domains"]) or "any",
                allowed_extensions=split_list(a["allowed_ext"]) or "any",
                max_file_mb=a["max_file_mb"], quota_mb=a["quota_mb"],
                retention_days=a["retention_days"] or None, keep_versions=a["keep_versions"] or None)

# ---------------------------------------------------------------- templates
TEMPLATES = {
"base.html": """<!doctype html><html lang=en><head><meta charset=utf-8>
<meta name=viewport content="width=device-width,initial-scale=1"><meta name=robots content="noindex,nofollow">
<title>{% block title %}App Hub{% endblock %}</title>
<style>
:root{--ink:#1d2330;--mute:#667085;--line:#e4e7ec;--bg:#f6f7f9;--acc:{{ acc|default('#2f6690') }}}
*{box-sizing:border-box}body{margin:0;font:15px/1.5 system-ui,-apple-system,Segoe UI,sans-serif;color:var(--ink);background:var(--bg)}
a{color:var(--acc)}header{background:#fff;border-bottom:1px solid var(--line)}
.wrap{max-width:980px;margin:0 auto;padding:16px}
header .wrap{display:flex;gap:14px;align-items:center;flex-wrap:wrap;padding-top:10px;padding-bottom:10px}
header b{font-size:1.1em}header nav{display:flex;gap:12px;margin-left:auto;flex-wrap:wrap}
.card{background:#fff;border:1px solid var(--line);border-radius:12px;padding:16px;margin:14px 0}
h1{margin:6px 0 4px;font-size:1.5em}h2{font-size:1.1em;margin:0 0 10px}
.mute{color:var(--mute);font-size:.88em}.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:14px}
.tile{display:block;text-decoration:none;color:inherit;border-left:6px solid var(--c,#2f6690)}
input,select,textarea,button{font:inherit}input[type=text],input[type=email],input[type=password],input[type=number],input[type=search],input[type=date],select,textarea{width:100%;padding:9px;border:1px solid #cfd4dc;border-radius:8px;margin:4px 0 10px;background:#fff}
button,.btn{display:inline-block;padding:8px 14px;border:0;border-radius:8px;background:var(--acc);color:#fff;text-decoration:none;cursor:pointer}
.btn.sec,button.sec{background:#fff;color:var(--ink);border:1px solid #cfd4dc}.danger{background:#b42318!important;color:#fff!important}
.small{padding:4px 10px;font-size:.85em}table{width:100%;border-collapse:collapse}th,td{text-align:left;padding:8px 6px;border-bottom:1px solid var(--line);vertical-align:top}
th{font-size:.8em;color:var(--mute);text-transform:uppercase;letter-spacing:.04em}
.pill{display:inline-block;padding:1px 9px;border-radius:20px;font-size:.78em;background:#eef2f6;margin:1px}
.ok{background:#e7f6ec;color:#05603a}.bad{background:#fdecec;color:#b42318}
.row{display:flex;gap:10px;flex-wrap:wrap;align-items:end}.row>*{flex:1;min-width:140px}
.flash{padding:10px 14px;border-radius:8px;background:#fff7e0;border:1px solid #f2d37a;margin:10px 0}
.key{font-family:ui-monospace,Menlo,monospace;background:#101828;color:#d1fadf;padding:10px;border-radius:8px;word-break:break-all}
code{font-family:ui-monospace,Menlo,monospace;font-size:.9em;background:#eef2f6;padding:1px 5px;border-radius:4px}
pre{background:#101828;color:#e4e7ec;padding:12px;border-radius:8px;overflow:auto;font-size:.85em}
label.c{display:flex;gap:8px;align-items:center;margin:4px 0}label.c input{width:auto;margin:0}
.bar{height:8px;background:#eef2f6;border-radius:8px;overflow:hidden}.bar i{display:block;height:100%;background:var(--acc)}
form.inline{display:inline}
</style></head><body>
<header><div class=wrap><b>📦 App Hub</b>{% block crumbs %}{% endblock %}
<nav>{% if session.admin %}<a href="{{ url_for('dashboard') }}">Apps</a><a href="{{ url_for('issues_page') }}">Issues</a><a href="{{ url_for('users_page') }}">Users</a><a href="{{ url_for('docs') }}">API docs</a>
<a href="{{ url_for('account') }}">Account</a><form class=inline method=post action="{{ url_for('logout') }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><button class="sec small">Log out</button></form>
{% elif session.user %}<a href="{{ url_for('user_home') }}">Apps</a>
<form class=inline method=post action="{{ url_for('user_logout') }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><button class="sec small">Sign out</button></form>
{% else %}<a href="{{ url_for('user_login') }}">Sign in</a>{% endif %}</nav></div></header>
<main class=wrap>
{% with m = get_flashed_messages() %}{% for x in m %}<div class=flash>{{ x }}</div>{% endfor %}{% endwith %}
{% block body %}{% endblock %}</main>
<script nonce="{{ csp_nonce() }}">
document.addEventListener("submit", function (e) {
  var text = e.target.getAttribute("data-confirm");
  if (text && !confirm(text)) e.preventDefault();
});
document.addEventListener("change", function (e) { if (e.target.hasAttribute("data-submit")) e.target.form.submit(); });
document.addEventListener("focusin", function (e) { if (e.target.hasAttribute("data-select")) e.target.select(); });
</script></body></html>""",

"setup.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:460px;margin:40px auto">
<h1>Set up App Hub</h1><p class=mute>Copy the setup code from <code>{{ setup_file }}</code> (PythonAnywhere <b>Files</b> tab) or from the server log shown in your host's dashboard (Render). Set <code>APPHUB_SETUP_CODE</code> to pin your own.
Then choose the admin password (at least 10 characters).</p>
<form method=post><input type=hidden name=csrf value="{{ csrf_token() }}">
<label>Setup code<input type=text name=code autocomplete=off required></label>
<label>Admin password<input type=password name=pw minlength=10 required></label>
<label>Repeat password<input type=password name=pw2 minlength=10 required></label>
<button>Create admin</button></form></div>{% endblock %}""",

"login.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:400px;margin:40px auto">
<h1>{{ heading }}</h1>{% if sub %}<p class=mute>{{ sub }}</p>{% endif %}
<form method=post><input type=hidden name=csrf value="{{ csrf_token() }}">
{% if admin_form %}<input type=text name=username value=admin autocomplete=username readonly aria-label="User name">{% endif %}
<input type=password name=pw placeholder=Password autocomplete=current-password autofocus required><button>Log in</button></form></div>{% endblock %}""",

"login_code.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:400px;margin:40px auto">
<h1>Second step</h1><p class=mute>Enter the 6-digit code from your authenticator app, or one of your recovery codes.</p>
<form method=post><input type=hidden name=csrf value="{{ csrf_token() }}">
<label>Code<input type=text name=code autocomplete=one-time-code maxlength=40 required autofocus></label>
<button>Log in</button></form></div>{% endblock %}""",

"user_login.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:420px;margin:40px auto">
<h1>Sign in</h1><p class=mute>Enter your e-mail address. A one-time code is sent to it from "App Hub".
New addresses are registered with the same code. Sending can take a few minutes when the mail service is busy.</p>
<form method=post><input type=hidden name=csrf value="{{ csrf_token() }}">
<input type=hidden name=next value="{{ next }}">
<label>E-mail<input type=email name=email maxlength=254 required autofocus></label>
<button>Send code</button></form></div>{% endblock %}""",

"user_verify.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:420px;margin:40px auto">
<h1>Enter your code</h1><p class=mute>A one-time code was sent to <b>{{ email }}</b>. It works once and expires in 10 minutes.</p>
<form method=post><input type=hidden name=csrf value="{{ csrf_token() }}">
<input type=hidden name=email value="{{ email }}"><input type=hidden name=next value="{{ next }}">
<label>Code<input type=text name=code inputmode=numeric pattern="[0-9]{6}" autocomplete=one-time-code required autofocus></label>
<button>Verify</button></form>
<form method=post action="{{ url_for('user_login') }}" style="margin-top:10px"><input type=hidden name=csrf value="{{ csrf_token() }}">
<input type=hidden name=email value="{{ email }}"><input type=hidden name=next value="{{ next }}">
<button class="sec small" id=resend {% if wait %}disabled{% endif %}>Send a new code{% if wait %} in <span id=left>{{ wait_text }}</span>{% endif %}</button></form>
<p class=mute>Not in your inbox? Look in spam: the e-mail comes from "App Hub". A new code can be sent 2 minutes after the last one, and it replaces the old code.
Nobody will ever ask you for this code; enter it only on this page.</p></div>
{% if wait %}<script nonce="{{ csp_nonce() }}">
(function () {
  var left = {{ wait|int }}, button = document.getElementById("resend"), label = document.getElementById("left");
  var timer = setInterval(function () {
    left -= 1;
    if (left <= 0) { clearInterval(timer); button.disabled = false; button.textContent = "Send a new code"; return; }
    label.textContent = Math.floor(left / 60) + ":" + ("0" + left % 60).slice(-2);
  }, 1000);
})();
</script>{% endif %}{% endblock %}""",

"member_login.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:420px;margin:40px auto">
<h1>{{ a.name }}</h1><p class=mute>Only listed people may open this page. Sign in with your e-mail address and the
password you were given, or with a one-time code sent to your e-mail.</p>
<form method=post><input type=hidden name=csrf value="{{ csrf_token() }}">
<label>E-mail<input type=email name=email maxlength=254 required autocomplete=username value="{{ email }}" {% if not email %}autofocus{% endif %}></label>
<label>Password<input type=password name=pw required autocomplete=current-password {% if email %}autofocus{% endif %}></label>
<button>Sign in</button></form>
<p style="margin-top:14px"><a href="{{ code_url }}">Sign in with an e-mail code instead</a></p>
<p class=mute>Are you the admin? <a href="{{ url_for('login', next=url_for('app_page', slug=a.slug)) }}">Log in as admin</a></p></div>{% endblock %}""",

"people.html": """{% extends "base.html" %}{% block crumbs %}<span class=mute>› <a href="{{ url_for('app_page', slug=a.slug) }}">{{ a.name }}</a> › People</span>{% endblock %}
{% block body %}{% from "_tvs.html" import tvs %}<h1>People for {{ a.name }}</h1>
{% if a.page_access != 'listed' %}<div class=flash>This list is only used when the app's page access is <b>Listed people only</b>
(now: {{ a.page_access }}). Change it on the <a href="{{ url_for('app_edit', slug=a.slug) }}">Rules</a> page.</div>{% endif %}
<p class=mute>Listed people can open the app's page and sign in to the app through the API, with a one-time e-mail code or,
if you set one, their password. Everyone else is refused.</p>
<form method=post class=card><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=action value=add>
<h2>Add people</h2><label>E-mail addresses (one per line, or separated by commas)<textarea name=emails rows=3 required></textarea></label>
<label>Password (optional, only when adding one person; at least {{ pw_min }} characters)<input type=password name=pw autocomplete=new-password></label>
<button>Add</button></form>
<div class=card><h2>List ({{ people|length }})</h2>{% if not people %}<p class=mute>Nobody yet.</p>{% else %}
<table><tr><th>E-mail</th><th>Sign-in</th><th>Added</th><th></th></tr>{% for m in people %}<tr><td><a href="{{ url_for('user_page', email=m.email) }}">{{ m.email }}</a>{{ tvs(a, m.email, m) }}</td>
<td>{% if m.pw_hash %}<span class=pill>password</span>{% endif %}<span class=pill>e-mail code</span>
{% if m.locked_until > now %}<span class="pill bad">locked</span>{% endif %}</td><td class=mute>{{ m.created_at|ts }}</td>
<td style="white-space:nowrap"><details style="display:inline-block"><summary class="btn sec small" style="list-style:none">Set password</summary>
<form method=post style="padding:8px;max-width:240px"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=action value=password>
<input type=hidden name=email value="{{ m.email }}"><input type=password name=pw minlength={{ pw_min }} required autocomplete=new-password placeholder="New password">
<button class=small>Save</button></form></details>
{% if m.pw_hash %}<form method=post class=inline><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=action value=nopassword><input type=hidden name=email value="{{ m.email }}"><button class="sec small">No password</button></form>{% endif %}
{% if m.locked_until > now %}<form method=post class=inline><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=action value=unlock><input type=hidden name=email value="{{ m.email }}"><button class="sec small">Unlock</button></form>{% endif %}
<form method=post class=inline data-confirm="Remove {{ m.email }}?"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=action value=remove><input type=hidden name=email value="{{ m.email }}"><button class="small danger">Remove</button></form>
</td></tr>{% endfor %}</table>{% endif %}</div>{% endblock %}""",

"user_home.html": """{% extends "base.html" %}{% block body %}<h1>Apps</h1>
<p class=mute>Signed in as {{ email }}.</p>
{% if not apps %}<div class=card>No apps are open to you yet.</div>{% endif %}
<div class=grid>{% for a in apps %}<a class="card tile" style="--c:{{ a.color }}" href="{{ url_for('app_page', slug=a.slug) }}">
<b>{{ a.name }}</b> <span class=mute>/a/{{ a.slug }}</span><div class=mute>{{ a.description }}</div>
<div style="margin-top:6px">{% for c in a.cats %}<span class=pill>{{ c }}</span>{% endfor %}</div></a>{% endfor %}</div>
{% endblock %}""",

"dashboard.html": """{% extends "base.html" %}{% block body %}
<div class=row style="align-items:center"><div><h1>Your apps</h1>
<div class=mute>{{ apps|length }} app(s) · {{ used|human }} of {{ quota }} MB disk used by files</div></div>
<div style="flex:none;display:flex;gap:6px"><a class="btn sec" href="{{ url_for('all_files') }}">All files</a><a class=btn href="{{ url_for('app_new') }}">+ New app</a></div></div>
<div class=bar style="margin:10px 0"><i style="width:{{ pct }}%"></i></div>
{% if lost %}<div class=card style="border-color:#b42318"><h2>Some saved accounts can't be read</h2>
<p>They were saved with a different <code>SECRET_KEY</code>, so these people can't sign in on a TV.
<b>If you still have the earlier <code>SECRET_KEY</code>, put it back first:</b> that brings them back. A reset can't be undone.</p>
{% for a in lost %}<form method=post action="{{ url_for('reset_unreadable', slug=a.slug) }}" style="border-top:1px solid var(--line);padding-top:10px">
<input type=hidden name=csrf value="{{ csrf_token() }}"><b>{{ a.name }}</b>: {{ a.rows|length }} of {{ a.total }} saved account(s) unreadable
<details><summary class=mute style="cursor:pointer">Who</summary>{% for r in a.rows %}<div><a href="{{ url_for('user_page', email=r.email) }}">{{ r.email }}</a></div>{% endfor %}</details>
<p class=mute>A reset deletes only these people's unreadable tokens and sign-ins in this app, so they can register again. The People list, passwords and files stay.</p>
<div class=row><label>Type <b>{{ a.slug }}</b> to confirm<input type=text name=confirm autocomplete=off required></label>
<button class=danger style="flex:none;margin-bottom:10px">Reset unreadable accounts</button></div></form>{% endfor %}</div>{% endif %}
{% if not apps %}<div class=card>No apps yet. Create one for each of your apps; each gets its own page, rules and API keys.</div>{% endif %}
<div class=grid>{% for a in apps %}<a class="card tile" style="--c:{{ a.color }}" href="{{ url_for('app_page', slug=a.slug) }}">
<b>{{ a.name }}</b> <span class=mute>/a/{{ a.slug }}</span>{% if a.suspended %} <span class="pill bad">suspended: {{ LEVELS[a.suspended][1]|lower }}</span>{% endif %}<div class=mute>{{ a.description }}</div>
<div style="margin-top:6px">{% for c in a.cats %}<span class=pill>{{ c }}</span>{% endfor %}</div>
<div class=mute style="margin-top:6px">{{ a.n }} file(s) · {{ a.used|human }} / {{ a.quota_mb|round(0)|int }} MB · page: {{ a.page_access }} · {{ a.nkeys }} key(s)</div></a>{% endfor %}</div>
{% endblock %}""",

"_files.html": """<div style="overflow:auto"><table>
<tr><th>Uploaded</th><th>App</th><th>File</th><th>Category</th><th>Account</th><th>TV</th><th>Size</th><th></th></tr>
{% for f in files %}<tr><td class=mute style="white-space:nowrap">{{ f.created_at|ts }}</td>
<td><a href="{{ url_for('app_page', slug=f.slug) }}">{{ f.app_name }}</a></td>
<td><b>{{ f.filename }}</b>{% if f.version %} <span class=pill>v{{ f.version }}</span>{% endif %}{% if f.owner %} <span class=pill>private</span>{% endif %}<div class=mute>{{ f.source }}</div></td>
<td><span class=pill>{{ f.category }}</span></td><td>{% if f.account %}<a href="{{ url_for('user_page', email=f.account) }}">{{ f.account }}</a>{% else %}-{% endif %}</td>
<td>{% if f.device or f.device_name %}{{ f.device_name }}{% if f.device %} <span class=mute>({{ f.device }})</span>{% endif %}{% else %}-{% endif %}</td>
<td>{{ f.size|human }}</td><td style="white-space:nowrap">{% if can_preview(f) %}<a class="btn sec small" href="{{ url_for('page_view', slug=f.slug, fid=f.id) }}">View</a> {% endif %}<a class="btn small" href="{{ url_for('page_download', slug=f.slug, fid=f.id) }}">Download</a></td></tr>{% endfor %}
</table></div>""",

"_issues.html": """<div style="overflow:auto"><table>
<tr><th>Reported</th><th>Category</th><th>Issue</th><th>From</th><th></th></tr>
{% for i in issues %}<tr><td class=mute style="white-space:nowrap">{{ i.created_at|ts }}<br><a href="{{ url_for('app_page', slug=i.slug) }}">{{ i.app_name }}</a>{% if i.version %} {{ i.version }}{% endif %}</td>
<td><a class=pill href="{{ url_for('issues_page', type=i.type) }}">{{ i.label }}</a>{% if i.resolved_at %}<br><span class="pill ok" title="{{ i.resolved_at|ts }}">resolved</span>{% endif %}</td>
<td style="min-width:260px;overflow-wrap:anywhere">{% if i.title %}<b>{{ i.title }}</b>{% endif %}{% if i.about %} <span class=mute>{{ i.about }}</span>{% endif %}
{% if i.message %}<div style="white-space:pre-wrap">{{ i.message }}</div>{% endif %}
{% if i.facts %}<details><summary class=mute style="cursor:pointer">Details</summary>{% for k, v in i.facts.items() %}<div class=mute><b>{{ k.replace('_', ' ') }}:</b> {{ v }}</div>{% endfor %}</details>{% endif %}
{% if i.admin_note %}<div class=mute style="white-space:pre-wrap"><b>Your note:</b> {{ i.admin_note }}</div>{% endif %}
<details><summary class=mute style="cursor:pointer">{{ 'Change note' if i.admin_note else 'Add a note' }}</summary>
<form method=post action="{{ url_for('issue_update', fid=i.file_id) }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=next value="{{ request.full_path }}">
<textarea name=note rows=2 maxlength=2000 aria-label="Note">{{ i.admin_note }}</textarea><button class="sec small" name=action value=note>Save note</button></form></details></td>
<td>{% if i.account %}<a href="{{ url_for('user_page', email=i.account) }}">{{ i.account }}</a>{% else %}<span class=mute>No account</span>{% endif %}
{% if i.device or i.device_name %}<div class=mute>{{ i.device_name }}{% if i.device %} (<a href="{{ url_for('issues_page', device=i.device) }}">{{ i.device }}</a>){% endif %}</div>{% endif %}</td>
<td style="white-space:nowrap">{% if i.has_file %}<a class="btn sec small" href="{{ url_for('page_view', slug=i.slug, fid=i.file_id) }}">View</a>{% endif %}
<form method=post class=inline action="{{ url_for('issue_update', fid=i.file_id) }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=next value="{{ request.full_path }}"><button class="sec small" name=action value="{{ 'reopen' if i.resolved_at else 'resolve' }}">{{ 'Reopen' if i.resolved_at else 'Resolve' }}</button></form>
<form method=post class=inline action="{{ url_for('issue_delete', fid=i.file_id) }}" data-confirm="Delete this issue permanently?"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=next value="{{ request.full_path }}"><button class="small danger">Delete</button></form></td></tr>{% endfor %}
</table></div>""",

"issues.html": """{% extends "base.html" %}{% block title %}Issues - App Hub{% endblock %}
{% block crumbs %}<span class=mute>› Issues</span>{% endblock %}{% block body %}<h1>Issues</h1>
<div class=mute>{{ total }} issue(s) reported by users{% if total > issues|length %} · showing the newest {{ issues|length }}{% endif %}</div>
<div class=card>{% for v, l in [('open', 'Open'), ('resolved', 'Resolved'), ('all', 'All')] %}<a class="pill {{ 'ok' if flt.state==v else '' }}" href="{{ url_for('issues_page', **dict(flt, state=v)) }}">{{ l }}</a> {% endfor %}
<h2 style="margin-top:10px">Categories</h2><a class="pill {{ '' if flt.type else 'ok' }}" href="{{ url_for('issues_page', **dict(flt, type=None)) }}">All · {{ all_types }}</a>
{% for t in types %}<a class="pill {{ 'ok' if flt.type==t.type else '' }}" href="{{ url_for('issues_page', **dict(flt, type=t.type)) }}">{{ t.label }} · {{ t.n }}</a>{% endfor %}</div>
<form method=get class=card><input type=hidden name=state value="{{ flt.state }}">{% if flt.type %}<input type=hidden name=type value="{{ flt.type }}">{% endif %}<div class=row>
<label>App<select name=app><option value="">All apps</option>{% for x in apps %}<option value="{{ x.slug }}" {% if x.slug==flt.app %}selected{% endif %}>{{ x.name }}</option>{% endfor %}</select></label>
<label>User<select name=account><option value="">Any</option><option value="-" {% if flt.account=='-' %}selected{% endif %}>No account</option>{% for x in accounts %}<option {% if x==flt.account %}selected{% endif %}>{{ x }}</option>{% endfor %}</select></label>
<label>TV id<input type=text name=device value="{{ flt.device or '' }}" placeholder="any"></label>
<label>Search<input type=search name=q value="{{ flt.q or '' }}" placeholder="Message, title, details"></label></div>
<button>Show</button> <a class="btn sec" href="{{ url_for('issues_page') }}">Clear</a></form>
<div class=card>{% if not issues %}<p class=mute>No issues match.</p>{% else %}{% include "_issues.html" %}{% endif %}</div>{% endblock %}""",

"users.html": """{% extends "base.html" %}{% block title %}Users - App Hub{% endblock %}
{% block crumbs %}<span class=mute>› Users</span>{% endblock %}{% block body %}<h1>Users</h1>
<div class=mute>{{ users|length }} user(s): everyone who signed in, is on an app's People list, or sent something with an account</div>
<form method=get class=card><label>Open or block an address, also one that never signed in<input type=email name=email maxlength=254 required placeholder="name@example.com"></label><button>Open</button></form>
<div class=card>{% if not users %}<p class=mute>Nobody yet.</p>{% else %}<div style="overflow:auto"><table>
<tr><th>E-mail</th><th>Files</th><th>Issues</th><th>Last seen</th></tr>
{% for u in users %}<tr><td><a href="{{ url_for('user_page', email=u.email) }}">{{ u.email }}</a>{% if u.blocked %} <span class="pill bad">blocked in {{ u.blocked }} app(s)</span>{% endif %}
{% for l in limits.get(u.email, []) %}<span class="pill {{ 'bad' if l.last_day < today else '' }}">{{ l.name }}: {{ 'ended' if l.last_day < today else 'until' }} {{ l.last_day }}</span>{% endfor %}</td><td>{{ u.files }}</td><td>{{ u.issues }}</td>
<td class=mute>{% if u.seen %}{{ u.seen|ts }}{% else %}-{% endif %}</td></tr>{% endfor %}</table></div>{% endif %}</div>{% endblock %}""",

"user.html": """{% extends "base.html" %}{% block title %}{{ u.email }} - App Hub{% endblock %}
{% block crumbs %}<span class=mute>› <a href="{{ url_for('users_page') }}">Users</a> › {{ u.email }}</span>{% endblock %}
{% block body %}{% from "_tvs.html" import tvs %}<h1 style="word-break:break-all">{{ u.email }}</h1>
<div class=mute>{{ u.files }} file(s), {{ size|human }} · {{ u.issues }} issue(s){% if u.seen %} · last seen {{ u.seen|ts }}{% endif %}{% if u.created %} · registered on the web page {{ u.created|ts }}{% endif %}</div>
<div class=card><h2>Apps and TVs</h2>
{% if not known %}<p class=mute>This address has not signed in to any app yet.</p>{% endif %}
{% for a in apps %}<div style="padding:8px 0;border-bottom:1px solid var(--line)"><a href="{{ url_for('app_page', slug=a.slug) }}">{{ a.name }}</a>
{% if a.suspended %}<span class="pill bad">app suspended: {{ LEVELS[a.suspended][1]|lower }}</span>{% endif %}
{% if a.until %}<span class="pill {{ 'bad' if a.until < today else 'ok' }}">{{ 'access ended' if a.until < today else 'access until' }} {{ a.until }}</span>{% else %}<span class=pill>no time limit</span>{% endif %}
{% if a.blocked %}<span class="pill bad">blocked</span>{% elif a.refused and not (a.until and a.until < today) %}<span class="pill bad" title="{{ a.refused }}">not allowed by the app's rules</span>{% endif %}
{% if a.member %}<span class=pill>on the People list</span>{% endif %}{% if a.token %}<span class=pill>saved token</span>{% endif %}{% if a.sessions %}<span class=pill>{{ a.sessions }} active sign-in(s)</span>{% endif %}
<form method=post class=inline action="{{ url_for('user_access', slug=a.slug) }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=email value="{{ u.email }}">
{% if a.blocked %}<button class="sec small" name=action value=unblock>Unblock</button>{% else %}<button class="small danger" name=action value=block>Block</button>{% endif %}
{% if a.sessions or a.member or u.created %}<button class="sec small" name=action value=signout>Sign out everywhere</button>{% endif %}</form>
<form method=post action="{{ url_for('user_access', slug=a.slug) }}" style="margin-top:6px"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=email value="{{ u.email }}">
<label class=mute>Access until <input type=date name=until value="{{ a.until or '' }}" required style="width:auto"></label> <button class="sec small" name=action value=limit>{{ 'Change date' if a.until else 'Set date' }}</button>
{% if a.until %}<button class="sec small" name=action value=nolimit formnovalidate>No limit</button>{% endif %}</form>{% if a.public_signin %}{{ tvs(a, u.email, a) }}{% endif %}</div>{% else %}<p class=mute>No apps yet.</p>{% endfor %}
<p class=mute>Access until: they can use the app through that day (UTC) and are then suspended, not deleted. Pick a later date to renew, or No limit. Block: no sign-in and no sync in that app, until you unblock. Their data is kept. Sign out everywhere: ends their sign-ins in that app, and on App Hub's web pages; they can sign in again.</p>
{% for d in devices %}<div class=mute>TV: {{ d.name or 'unnamed' }} ({{ d.device }}), last sent something {{ d.seen|ts }}</div>{% endfor %}</div>
<div class=card><h2>Issues ({{ u.issues }})</h2>{% if not issues %}<p class=mute>No issues reported.</p>{% else %}{% include "_issues.html" %}{% endif %}
{% if u.issues > issues|length %}<p class=mute>Showing the newest {{ issues|length }}.</p>{% endif %}</div>
<div class=card><h2>Files ({{ u.files }})</h2>{% if not files %}<p class=mute>No files.</p>{% else %}{% include "_files.html" %}{% endif %}
{% if u.files > files|length %}<p class=mute>Showing the newest {{ files|length }}.</p>{% endif %}</div>
<div class=card><h2>Activity</h2>{% if not activity %}<p class=mute>Nothing yet.</p>{% else %}<div style="overflow:auto"><table><tr><th>When</th><th>App</th><th>What</th></tr>
{% for r in activity %}<tr><td class=mute style="white-space:nowrap">{{ r.ts|ts }}</td><td>{{ r.app_name or '-' }}</td><td><b>{{ r.action }}</b><div class=mute>{{ r.details }}</div></td></tr>{% endfor %}</table></div>{% endif %}</div>
{% endblock %}""",

"_tvs.html": """{% macro tvs(a, email, t) %}{% macro open() %}<form method=post class=inline action="{{ url_for('user_access', slug=a.slug) }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><input type=hidden name=email value="{{ email }}"><input type=hidden name=next value="{{ request.path }}">{% endmacro %}
{% for s in t.tvs %}<div class=mute style="margin:3px 0">📺 <b>{{ s.device_name or 'Unknown TV' }}</b>, last used {{ s.last_used|ts }}
{% if a.attest %}{% if attest_passed(s) %}<span class="pill ok" title="{{ s.attest_at|ts }}">genuine app: {{ s.attest_note }}</span>{% elif s.attest_ok == 2 %}<span class="pill bad" title="{{ s.attest_at|ts }}">check failed: {{ s.attest_note }}</span>{% else %}<span class=pill>not checked</span>{% endif %}{% endif %}
{{ open() }}<input type=hidden name=tv value="{{ s.token_hash }}"><button class="sec small" name=action value=tvout>Sign out</button></form></div>{% endfor %}
<details><summary class=mute style="cursor:pointer">TVs allowed: {{ (t.tv_own if t.tv_own is not none else a.tv_limit) or 'no limit' }}{% if t.tv_own is none %} (the app's rule){% endif %}{% if a.attest and t.attest_free %}, no app check{% endif %}</summary>
{{ open() }}<label class=mute>TVs at once (0 = no limit, empty = the app's rule: {{ a.tv_limit or 'no limit' }}) <input type=number name=tvs min=0 max=999 value="{{ t.tv_own if t.tv_own is not none else '' }}" style="width:90px"></label> <button class="sec small" name=action value=tvlimit>Save</button></form>
{% if a.attest %}{{ open() }}<button class="sec small" name=action value="{{ 'attestneeded' if t.attest_free else 'attestfree' }}">{{ 'Ask for the app check again' if t.attest_free else 'Exception: no app check for this person' }}</button></form>{% endif %}</details>{% endmacro %}""",

"phone.html": """{% extends "base.html" %}{% block title %}Sign in a TV - {{ a.name }}{% endblock %}{% block body %}<div class=card style="max-width:420px;margin:24px auto">
<h1>Sign in to {{ a.name }} on a TV</h1>
<p>TV: <b>{{ p.device_name or 'unknown' }}</b></p><p>It must show this number now:</p>
<div style="font-size:52px;font-weight:bold;text-align:center;letter-spacing:6px">{{ p.number }}</div>
<div class=flash><b>Only continue if you started this on your own TV.</b> If someone sent you this link, or the number is different, refuse: they would get into your account.</div>
<form method=post><input type=hidden name=csrf value="{{ csrf_token() }}">
<label>E-mail<input type=email name=email maxlength=254 required autocomplete=username value="{{ email }}"></label>
<p><button class=sec name=action value=code formnovalidate>{{ 'Send a new code' if sent else 'E-mail me a code' }}</button></p>
<label>Code from the e-mail<input type=text name=code inputmode=numeric autocomplete=one-time-code maxlength=10 {% if sent %}autofocus{% endif %}></label>
{% if a.page_access == 'listed' %}<label>Or the password you were given<input type=password name=pw autocomplete=current-password></label>{% endif %}
<label class=c><input type=checkbox name=sure value=1 required> This is my own TV, and it shows {{ p.number }}</label>
<p><button name=action value=approve>Sign in the TV</button> <button class="danger" name=action value=deny formnovalidate>Refuse</button></p></form></div>{% endblock %}""",

"phone_done.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:420px;margin:40px auto;text-align:center"><h1>{{ title }}</h1><p>{{ text }}</p></div>{% endblock %}""",

"all_files.html": """{% extends "base.html" %}{% block title %}All files - App Hub{% endblock %}
{% block crumbs %}<span class=mute>› All files</span>{% endblock %}{% block body %}<h1>All files</h1>
<div class=mute>{{ total }} file(s), {{ size|human }}{% if total > files|length %} · showing the newest {{ files|length }}{% endif %}</div>
<form method=get class=card><div class=row>
<label>App<select name=app><option value="">All apps</option>{% for x in apps %}<option value="{{ x.slug }}" {% if x.slug==f_app %}selected{% endif %}>{{ x.name }}</option>{% endfor %}</select></label>
<label>Category<input type=text name=cat value="{{ f_cat }}" placeholder="any"></label>
<label>Account<select name=account><option value="">Any</option><option value="-" {% if f_account=='-' %}selected{% endif %}>No account</option>{% for x in accounts %}<option {% if x==f_account %}selected{% endif %}>{{ x }}</option>{% endfor %}</select></label>
<label>TV<select name=device><option value="">Any</option>{% for d, n in devices %}<option value="{{ d }}" {% if d==f_device %}selected{% endif %}>{{ n ~ ' (' ~ d ~ ')' if n else d }}</option>{% endfor %}</select></label>
<label>Search<input type=search name=q value="{{ q }}" placeholder="Name, note, version"></label></div>
<button>Show</button> <a class="btn sec" href="{{ url_for('all_files') }}">Clear</a></form>
<div class=card>{% if not files %}<p class=mute>No files match.</p>{% else %}{% include "_files.html" %}{% endif %}</div>{% endblock %}""",

"app_form.html": """{% extends "base.html" %}{% block crumbs %}{% if a %}<span class=mute>› <a href="{{ url_for('app_page', slug=a.slug) }}">{{ a.name }}</a></span>{% endif %}{% endblock %}
{% block body %}<h1>{{ 'Rules for ' ~ a.name if a else 'New app' }}</h1>
<form method=post class=card><input type=hidden name=csrf value="{{ csrf_token() }}">
<h2>Identity</h2><div class=row>
<label>Name<input type=text name=name required value="{{ a.name if a else '' }}"></label>
<label>Short id (used in URLs){% if a %}<input type=text value="{{ a.slug }}" disabled>{% else %}<input type=text name=slug pattern="[a-z0-9][a-z0-9\\-]{1,39}" placeholder="my-app" required>{% endif %}</label>
<label style="flex:none;min-width:90px">Colour<input type=color name=color value="{{ a.color if a else '#2f6690' }}" style="width:100%;height:40px;margin:4px 0 10px"></label></div>
<label>Description<input type=text name=description value="{{ a.description if a else '' }}"></label>
<h2 style="margin-top:10px">File rules</h2><div class=row>
<label>Categories (comma separated)<input type=text name=categories value="{{ a.categories if a else default_cats }}"></label>
<label>Allowed file types (empty = any)<input type=text name=allowed_ext placeholder="json, txt, log, zip, apk" value="{{ a.allowed_ext if a else '' }}"></label></div>
<div class=row>
<label>Max size per file (MB, up to {{ gmax|int }})<input type=number step=0.1 min=0.1 max="{{ gmax }}" name=max_file_mb value="{{ a.max_file_mb if a else 25 }}"></label>
<label>Storage quota for this app (MB)<input type=number step=1 min=1 name=quota_mb value="{{ a.quota_mb if a else 100 }}"></label>
<label>Delete files older than (days, 0 = never)<input type=number min=0 name=retention_days value="{{ a.retention_days if a else 0 }}"></label>
<label>Keep only newest N per category (0 = all)<input type=number min=0 name=keep_versions value="{{ a.keep_versions if a else 0 }}"></label></div>
<h2 style="margin-top:10px">Web page access</h2>
<select name=page_access>{% for v,l in [('admin','Only me (admin)'),('password','Anyone with this app\\'s page password'),('users','Registered users: anyone who signed in with their e-mail'),('listed','Listed people only: the e-mails on the People page, with an e-mail code or the password you set for them'),('public','Public: anyone with the link')] %}
<option value="{{ v }}" {% if a and a.page_access==v %}selected{% endif %}>{{ l }}</option>{% endfor %}</select>
<label>Allowed e-mail domains (comma separated, empty = any)<input type=text name=allowed_domains placeholder="example.com, example.org" value="{{ a.allowed_domains if a else '' }}"></label>
<p class=mute>Only these addresses may sign in to the app or open its page as a registered user, including people who already have an account.
Subdomains count separately. With <b>Listed people only</b>, the People list decides instead.</p>
<label>New people get access for this many days from their first sign-in (0 = no limit)<input type=number min=0 max=36500 name=default_days value="{{ a.default_days if a else 0 }}"></label>
<p class=mute>People who use the app already keep their access when you turn this on. You can change anyone's date on their page under Users.</p>
<label>Page password {% if a and a.page_pw_hash %}(leave empty to keep the current one){% endif %}<input type=password name=page_pw minlength=6 autocomplete=new-password></label>
<h2 style="margin-top:10px">What visitors see on the web page</h2>
<p class=mute>You always see everything. Everyone else who can open the page sees only what you allow here: nothing, as long as this is empty.
Users' private files are never shown to others.</p>
<label>Visitors see all files in these categories (comma separated)<input type=text name=page_show placeholder="updates" value="{{ a.page_show if a else '' }}"></label>
<label class=c><input type=checkbox name=page_own value=1 {% if a and a.page_own %}checked{% endif %}> Visitors see files sent from their own account, in any category</label>
<label class=c><input type=checkbox name=page_who value=1 {% if a and a.page_who %}checked{% endif %}> Visitors see who sent a file: e-mail address and TV</label>
<label class=c><input type=checkbox name=page_upload value=1 {% if a and a.page_upload %}checked{% endif %}> Page visitors may upload</label>
<label class=c><input type=checkbox name=page_delete value=1 {% if a and a.page_delete %}checked{% endif %}> Page visitors may delete the files they can see</label>
<label class=c><input type=checkbox name=allow_share value=1 {% if not a or a.allow_share %}checked{% endif %}> Allow public share links for this app's files</label>
<h2 style="margin-top:10px">Keyless access (for apps you hand out)</h2>
<p class=mute>Lets the app's users reach App Hub at <code>/api/v1/apps/{{ a.slug if a else '<short id>' }}/…</code> with no API key.
Leave everything empty to require a key. Only categories listed here are reachable without one.</p>
<div class=row>
<label>Anyone may read (comma separated)<input type=text name=public_read placeholder="updates, settings" value="{{ a.public_read if a else '' }}"></label>
<label>Anyone may send JSON to (rate-limited)<input type=text name=public_write placeholder="status, reports" value="{{ a.public_write if a else '' }}"></label></div>
<label class=c><input type=checkbox name=public_signin value=1 {% if a and a.public_signin %}checked{% endif %}> Keyless e-mail sign-in (users get a session)</label>
<label>Users' own files: one private file per signed-in user, in this category (empty = off)<input type=text name=user_category placeholder="sync" value="{{ a.user_category if a else '' }}"></label>
<label>TVs one person may be signed in on at once (0 = no limit; can be changed per person)<input type=number min=0 max=1000 name=tv_limit value="{{ a.tv_limit if a else 0 }}"></label>
<label>For signed-in accounts only (comma separated): needs a session, and files arrive encrypted for that one TV<input type=text name=signed_read placeholder="content" value="{{ a.signed_read if a else '' }}"></label>
<h2 style="margin-top:10px">Is the app genuine? (Android)</h2>
<p class=mute>The TV's secure hardware confirms which app is asking, how it was signed, and that the device is locked and unmodified. This protects the categories for signed-in accounts only.
Start with <b>Report only</b> and look at each TV's result on the People or user page before you require it: some TVs can't do this, and need an exception there.</p>
<select name=attest>{% for v, l in [('off', 'Off'), ('report', 'Report only: show the result, refuse nobody'), ('required', 'Required: no content without a passed check in the last 7 days')] %}
<option value="{{ v }}" {% if a and ['off', 'report', 'required'][a.attest]==v %}selected{% endif %}>{{ l }}</option>{% endfor %}</select>
<div class=row><label>Package name<input type=text name=attest_package placeholder="com.example.app" value="{{ a.attest_package if a else '' }}"></label>
<label>Signing certificate (SHA-256)<input type=text name=attest_cert placeholder="64 hexadecimal digits" value="{{ a.attest_cert if a else '' }}"></label></div>
<p style="margin-top:14px"><button>{{ 'Save rules' if a else 'Create app' }}</button></p></form>
{% if a %}<form method=post action="{{ url_for('app_delete', slug=a.slug) }}" class=card><input type=hidden name=csrf value="{{ csrf_token() }}">
<h2>Delete this app</h2><p class=mute>Removes the app, all its files, keys and share links. Type <b>{{ a.slug }}</b> to confirm.</p>
<div class=row><input type=text name=confirm placeholder="{{ a.slug }}"><button class=danger style="flex:none">Delete app</button></div></form>{% endif %}
{% endblock %}""",

"app_page.html": """{% extends "base.html" %}{% block title %}{{ a.name }} - App Hub{% endblock %}
{% block crumbs %}<span class=mute>› {{ a.name }}</span>{% endblock %}{% block body %}
{% if a.suspended %}<div class=flash><b>{{ a.name }} is suspended: {{ LEVELS[a.suspended][1]|lower }}.</b> {{ LEVELS[a.suspended][2] }} Nothing is deleted.</div>{% endif %}
<div class=row style="align-items:center"><div><h1>{{ a.name }}</h1><div class=mute>{{ a.description }}</div></div>
{% if acc_.admin %}<div style="flex:none;display:flex;gap:6px;flex-wrap:wrap">{% if a.suspended %}<form method=post action="{{ url_for('app_suspend', slug=a.slug) }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><button name=level value=none>Resume app</button></form>{% endif %}
<a class="btn sec" href="{{ url_for('app_edit', slug=a.slug) }}">Rules</a>
<a class="btn sec" href="{{ url_for('issues_page', app=a.slug) }}">Issues</a>
<a class="btn sec" href="{{ url_for('app_people', slug=a.slug) }}">People</a>
<a class="btn sec" href="{{ url_for('app_keys', slug=a.slug) }}">API keys ({{ nkeys }})</a><a class="btn sec" href="{{ url_for('app_log', slug=a.slug) }}">Activity</a></div>
{% elif acc_.leave %}<form method=post action="{{ url_for('app_page_logout', slug=a.slug) }}" style="flex:none"><input type=hidden name=csrf value="{{ csrf_token() }}"><button class=sec>Leave page</button></form>{% endif %}</div>
{% if acc_.admin %}<details class=card><summary style="cursor:pointer"><b>{{ 'Change the suspension' if a.suspended else 'Suspend this app' }}</b></summary>
<form method=post action="{{ url_for('app_suspend', slug=a.slug) }}" data-confirm="Suspend this app at the chosen level until you resume it?" style="margin-top:10px"><input type=hidden name=csrf value="{{ csrf_token() }}">
{% for n, l in LEVELS.items() %}<label class=c style="align-items:flex-start"><input type=radio name=level value="{{ l[0] }}" required {% if a.suspended==n %}checked{% endif %} style="margin-top:5px"><span><b>{{ l[1] }}</b><br><span class=mute>{{ l[2] }}</span></span></label>{% endfor %}
<p class=mute>It lasts until you press Resume app. You can always open this page. Nothing is deleted.</p><button class=danger>Suspend</button></form></details>{% endif %}
{% if acc_.admin %}<div class=card><h2>Rules</h2>
<span class=pill>Categories: {{ cats|join(', ') }}</span>
<span class=pill>Types: {{ exts|join(', ') if exts else 'any' }}</span>
<span class=pill>Max {{ a.max_file_mb|round(1) }} MB per file</span>
<span class=pill>{{ used|human }} of {{ a.quota_mb|round(0)|int }} MB used</span>
{% if a.public_read %}<span class=pill>Anyone reads: {{ a.public_read.replace(',', ', ') }}</span>{% endif %}
{% if a.public_write %}<span class=pill>Anyone sends: {{ a.public_write.replace(',', ', ') }}</span>{% endif %}
{% if a.signed_read %}<span class=pill>Signed-in accounts read: {{ a.signed_read.replace(',', ', ') }}</span>{% endif %}
{% if a.tv_limit %}<span class=pill>{{ a.tv_limit }} TV(s) per person</span>{% endif %}{% if a.attest %}<span class=pill>App check: {{ 'required' if a.attest == 2 else 'report only' }}</span>{% endif %}
{% if a.public_signin %}<span class=pill>Keyless sign-in{% if a.user_category %}, own files in {{ a.user_category }}{% endif %}</span>{% endif %}
{% if a.retention_days %}<span class=pill>Auto-delete after {{ a.retention_days }} days</span>{% endif %}
{% if a.keep_versions %}<span class=pill>Keeps newest {{ a.keep_versions }} per category</span>{% endif %}
{% if a.default_days %}<span class=pill>New people: {{ a.default_days }} days</span>{% endif %}
{% if a.page_access != 'admin' %}<span class=pill>Visitors see: {{ ((a.page_show.split(',') if a.page_show else []) + (['their own files'] if a.page_own else []))|join(', ') or 'nothing' }}</span>{% endif %}
<span class=pill>Page: {{ a.page_access }}{% if a.page_upload %}, visitors upload{% endif %}{% if a.page_delete %}, visitors delete{% endif %}</span>
<div class=bar style="margin-top:10px"><i style="width:{{ pct }}%;background:{{ a.color }}"></i></div></div>{% endif %}
{% if acc_.upload %}<form class=card method=post enctype=multipart/form-data action="{{ url_for('page_upload', slug=a.slug) }}">
<input type=hidden name=csrf value="{{ csrf_token() }}"><h2>Upload</h2>
<div class=row><label>File<input type=file name=file required style="margin:4px 0 10px"></label>
<label>Category<select name=category>{% for c in cats %}<option {% if c==cat %}selected{% endif %}>{{ c }}</option>{% endfor %}</select></label>
<label>Version (optional)<input type=text name=version placeholder="1.4.2"></label></div>
<label>Note (optional)<input type=text name=note maxlength=500></label><button>Upload</button></form>{% endif %}
<div class=card><div class=row style="align-items:center"><h2 style="margin:0">Files</h2>
<form method=get style="display:flex;gap:6px;flex:2"><select name=cat data-submit><option value="">All categories</option>
{% for c in shown %}<option {% if c==cat %}selected{% endif %}>{{ c }}</option>{% endfor %}</select>
<input type=search name=q value="{{ q }}" placeholder="Search name, note, version"><button class=sec style="flex:none;margin:4px 0 10px">Go</button></form></div>
{% if not files %}<p class=mute>No files{% if cat or q %} match{% endif %}.</p>{% else %}<div style="overflow:auto"><table>
<tr><th>File</th><th>Category</th><th>Size</th><th>Uploaded</th><th></th></tr>
{% for f in files %}<tr><td><b>{{ f.filename }}</b>{% if f.version %} <span class=pill>v{{ f.version }}</span>{% endif %}
{% if f.note %}<div class=mute>{{ f.note }}</div>{% endif %}<div class=mute title="SHA-256">{{ f.sha256[:16] }}… · {{ f.downloads }} download(s)</div>
{% for s in shares.get(f.id, []) %}{% set st = share_state(s) %}<div class=mute>🔗 <span class="pill {{ 'ok' if st=='active' else 'bad' }}">{{ st }}</span>
{% if st=='active' %}<input type=text readonly value="{{ url_for('share_page', token=s.token, _external=True) }}" data-select style="width:auto;min-width:240px;padding:3px 6px;margin:2px 0">{% endif %}
{{ s.downloads }}{% if s.max_downloads %}/{{ s.max_downloads }}{% endif %} dl{% if s.expires_at %} · until {{ s.expires_at|ts }}{% endif %}
{% if acc_.admin and st=='active' %}<form method=post class=inline action="{{ url_for('share_revoke', slug=a.slug, token=s.token) }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><button class="sec small">Revoke</button></form>{% endif %}</div>{% endfor %}
</td><td><span class=pill>{{ f.category }}</span></td><td>{{ f.size|human }}</td><td class=mute>{{ f.created_at|ts }}{% if acc_.who %}<br>{{ f.source }}
{% if f.account %}<br>Account: {% if acc_.admin %}<a href="{{ url_for('user_page', email=f.account) }}">{{ f.account }}</a>{% else %}{{ f.account }}{% endif %}{% endif %}{% if f.device or f.device_name %}<br>TV: {{ f.device_name }}{% if f.device %} ({{ f.device }}){% endif %}{% endif %}{% endif %}</td>
<td style="white-space:nowrap">{% if can_preview(f) %}<a class="btn sec small" href="{{ url_for('page_view', slug=a.slug, fid=f.id) }}">View</a> {% endif %}<a class="btn small" href="{{ url_for('page_download', slug=a.slug, fid=f.id) }}">Download</a>
{% if acc_.share %}<details style="display:inline-block"><summary class="btn sec small" style="list-style:none">Share</summary>
<form method=post action="{{ url_for('share_create', slug=a.slug, fid=f.id) }}" style="padding:8px;max-width:220px"><input type=hidden name=csrf value="{{ csrf_token() }}">
<label class=mute>Expires after (days, 0 = never)<input type=number name=days value=7 min=0></label>
<label class=mute>Max downloads (0 = unlimited)<input type=number name=max value=0 min=0></label><button class=small>Create link</button></form></details>{% endif %}
{% if acc_.delete %}<form method=post class=inline action="{{ url_for('page_delete', slug=a.slug, fid=f.id) }}" data-confirm="Delete {{ f.filename }} permanently?"><input type=hidden name=csrf value="{{ csrf_token() }}"><button class="small danger">Delete</button></form>{% endif %}
</td></tr>{% endfor %}</table></div>{% endif %}</div>
{% if acc_.admin %}<div class=card><h2>Use from your app</h2><p class=mute>Create a key on the <a href="{{ url_for('app_keys', slug=a.slug) }}">API keys</a> page, then:</p>
<pre>curl -H "X-API-Key: YOUR_KEY" -F file=@report.json -F category={{ cats[0] }} {{ base }}/api/v1/files
curl -H "X-API-Key: YOUR_KEY" "{{ base }}/api/v1/files?category={{ cats[0] }}"
curl -H "X-API-Key: YOUR_KEY" "{{ base }}/api/v1/latest?category={{ cats[0] }}"</pre>
<p class=mute>Page link: <code>{{ url_for('app_page', slug=a.slug, _external=True) }}</code></p></div>{% endif %}
{% endblock %}""",

"keys.html": """{% extends "base.html" %}{% block crumbs %}<span class=mute>› <a href="{{ url_for('app_page', slug=a.slug) }}">{{ a.name }}</a> › API keys</span>{% endblock %}
{% block body %}<h1>API keys for {{ a.name }}</h1>
{% if new_key %}<div class=card style="border-color:#12b76a"><h2>New key created - copy it now</h2>
<p class=mute>It is shown only once. Only a fingerprint is stored on the server.</p><div class=key>{{ new_key }}</div></div>{% endif %}
<form method=post class=card><input type=hidden name=csrf value="{{ csrf_token() }}"><h2>Create a key</h2>
<div class=row><label>Name (which app / device uses it)<input type=text name=name required placeholder="Android build 1.x"></label></div>
<label class=c><input type=checkbox name=can_read value=1 checked> Read: list and download files</label>
<label class=c><input type=checkbox name=can_write value=1> Write: upload files, create share links</label>
<label class=c><input type=checkbox name=can_delete value=1> Delete: remove files</label>
<div class=row><label>Only these categories (comma separated, empty = all)<input type=text name=categories placeholder="updates, settings" value=""></label>
<label>Last day it works (empty = never ends)<input type=date name=last_day value=""></label></div>
<label class=c><input type=checkbox name=own_files value=1 > May reach users' own private files</label>
<label class=c><input type=checkbox name=when_suspended value=1> Works while the app is suspended: only for your own computer, never for a key on users' devices</label><button>Create key</button></form>
<div class=card><h2>Keys</h2>{% if not keys %}<p class=mute>No keys yet.</p>{% else %}<table><tr><th>Name</th><th>Key</th><th>Permissions</th><th>Last used</th><th></th></tr>
{% for k in keys %}<tr><td>{{ k.name }}</td><td><code>{{ k.prefix }}…</code></td>
<td>{% for p in ['read','write','delete'] %}{% if k['can_'+p] %}<span class=pill>{{ p }}</span>{% endif %}{% endfor %}{% if k.when_suspended %}<span class="pill ok">works while suspended</span>{% endif %}
{% if k.categories %}<span class=pill>only {{ k.categories.replace(',', ', ') }}</span>{% endif %}{% if k.own_files %}<span class=pill>users' own files</span>{% endif %}
{% if k.last_day and not k.revoked %}<span class="pill {{ 'bad' if k.last_day < soon else '' }}">{{ 'expired' if k.last_day < today else 'ends' }} {{ k.last_day }}</span>{% endif %}</td>
<td class=mute>{{ k.last_used|ts }}</td><td>{% if k.revoked %}<span class="pill bad">revoked</span>{% else %}
<form method=post class=inline action="{{ url_for('key_when_suspended', slug=a.slug, kid=k.id) }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><button class="sec small" name=on value="{{ 0 if k.when_suspended else 1 }}">{{ 'Stop while suspended' if k.when_suspended else 'Allow while suspended' }}</button></form>
<details style="display:inline-block"><summary class="btn sec small" style="list-style:none">Limits</summary>
<form method=post action="{{ url_for('key_edit', slug=a.slug, kid=k.id) }}" style="padding:8px;max-width:340px"><input type=hidden name=csrf value="{{ csrf_token() }}">
<div class=row><label>Only these categories (comma separated, empty = all)<input type=text name=categories placeholder="updates, settings" value="{{ k.categories }}"></label>
<label>Last day it works (empty = never ends)<input type=date name=last_day value="{{ k.last_day }}"></label></div>
<label class=c><input type=checkbox name=own_files value=1 {% if k.own_files %}checked{% endif %}> May reach users' own private files</label><button class=small>Save</button></form></details>
<details style="display:inline-block"><summary class="btn sec small" style="list-style:none">Replace</summary>
<form method=post action="{{ url_for('key_replace', slug=a.slug, kid=k.id) }}" style="padding:8px;max-width:340px"><input type=hidden name=csrf value="{{ csrf_token() }}">
<p class=mute>Makes a new key with the same permissions. The old key:</p>
<button class=small name=old value=week>works 7 more days</button> <button class="small danger" name=old value=now>stops now</button></form></details>
<form method=post class=inline action="{{ url_for('key_revoke', slug=a.slug, kid=k.id) }}" data-confirm="Revoke this key? Apps using it stop working."><input type=hidden name=csrf value="{{ csrf_token() }}"><button class="small danger">Revoke</button></form>{% endif %}</td></tr>{% endfor %}</table>{% endif %}</div>
{% endblock %}""",

"log.html": """{% extends "base.html" %}{% block crumbs %}<span class=mute>› <a href="{{ url_for('app_page', slug=a.slug) }}">{{ a.name }}</a> › Activity</span>{% endblock %}
{% block body %}<h1>Activity - {{ a.name }}</h1><div class=card><table><tr><th>When</th><th>Who</th><th>What</th></tr>
{% for r in rows %}<tr><td class=mute style="white-space:nowrap">{{ r.ts|ts }}</td><td>{{ r.actor }}</td><td><b>{{ r.action }}</b><div class=mute>{{ r.details }}</div></td></tr>{% endfor %}</table>
{% if not rows %}<p class=mute>Nothing yet.</p>{% endif %}</div>{% endblock %}""",

"view.html": """{% extends "base.html" %}{% block title %}{{ f.filename }} - App Hub{% endblock %}
{% block crumbs %}<span class=mute>› <a href="{{ url_for('app_page', slug=a.slug) }}">{{ a.name }}</a> › View</span>{% endblock %}
{% block body %}<h1 style="word-break:break-all">{{ f.filename }}</h1>
<p class=mute><span class=pill>{{ f.category }}</span> {{ f.size|human }}{% if f.version %} · v{{ f.version }}{% endif %} · {{ f.created_at|ts }}</p>
<p><a class="btn small" href="{{ url_for('page_download', slug=a.slug, fid=f.id) }}">Download</a></p>
{% if not formatted %}<div class=flash>This file could not be formatted as JSON. It is shown as stored.</div>{% endif %}
<pre>{{ text }}</pre>{% endblock %}""",

"share.html": """{% extends "base.html" %}{% block body %}<div class=card style="max-width:480px;margin:40px auto;text-align:center">
{% if f %}<div style="font-size:40px">📄</div><h1 style="word-break:break-all">{{ f.filename }}</h1>
<p class=mute>{{ f.size|human }}{% if f.version %} · v{{ f.version }}{% endif %} · shared from {{ appname }}</p>
<p><a class=btn href="{{ url_for('share_download', token=s.token) }}">Download</a></p>
<p class=mute style="word-break:break-all">SHA-256: {{ f.sha256 }}</p>{% else %}<h1>Link not available</h1><p class=mute>This share link is {{ state }}.</p>{% endif %}
</div>{% endblock %}""",

"account.html": """{% extends "base.html" %}{% block body %}<h1>Account</h1>
{% if recovery %}<div class=card style="border-color:#12b76a"><h2>Two-step login is on. Save these recovery codes now</h2>
<p>If you lose your phone, each of these works once instead of a code. They are shown only this one time, so write them down or print them.</p>
<div class=key>{% for c in recovery %}{{ c }}<br>{% endfor %}</div></div>{% endif %}
<form method=post class=card style="max-width:460px"><input type=hidden name=csrf value="{{ csrf_token() }}"><h2>Change admin password</h2>
<label>Current password<input type=password name=old required autocomplete=current-password></label>
<label>New password (10+ characters)<input type=password name=pw minlength=10 required autocomplete=new-password></label>
<label>Repeat<input type=password name=pw2 minlength=10 required autocomplete=new-password></label><button>Change password</button>
<p class=mute>This logs out every other browser.</p></form>
<div class=card style="max-width:460px"><h2>Two-step login</h2>
{% if qr %}<p>1. In Google Authenticator (or another authenticator app), tap <b>+</b> and <b>Scan a QR code</b>.</p>
<div style="background:#fff;display:inline-block">{{ qr }}</div>
<p class=mute>Can't scan? Choose <b>Enter a setup key</b>, time based, and type: <code id=totp-key>{{ key }}</code></p>
<form method=post action="{{ url_for('account_2fa') }}"><input type=hidden name=csrf value="{{ csrf_token() }}">
<label>2. Enter the 6-digit code the app shows<input type=text name=code inputmode=numeric autocomplete=one-time-code required autofocus></label>
<button name=action value=on>Turn on</button> <a class="btn sec" href="{{ url_for('account') }}">Cancel</a></form>
{% elif two_step %}<p><span class="pill ok">on</span> Logging in needs your password and a code from your authenticator app. {{ left }} recovery code(s) left.</p>
{% if two_step_off %}<div class=flash><code>APPHUB_DISABLE_2FA</code> is set on the server, so no code is asked for now. Remove it once you are done.</div>{% endif %}
<form method=post action="{{ url_for('account_2fa') }}"><input type=hidden name=csrf value="{{ csrf_token() }}">
<label>Password<input type=password name=pw required autocomplete=current-password></label>
<label>Code, or a recovery code<input type=text name=code autocomplete=one-time-code {% if not two_step_off %}required{% endif %}></label>
<button class=danger name=action value=off>Turn off</button></form>
<p class=mute>To get new recovery codes, turn it off and on again.</p>
{% else %}<p><span class=pill>off</span> Adds a 6-digit code from Google Authenticator on your phone, so your password alone is not enough to log in.</p>
<form method=post action="{{ url_for('account_2fa') }}"><input type=hidden name=csrf value="{{ csrf_token() }}">
<label>Password<input type=password name=pw required autocomplete=current-password></label>
<button name=action value=start>Set up</button></form>{% endif %}</div>
<div class=card><h2>Logins</h2>
<form method=post action="{{ url_for('account_sign_out') }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><button class=sec>Sign out all other browsers</button></form>
<p class=mute>You log in again every {{ admin_days }} days. After {{ guesses }} wrong passwords or codes a network has to wait: a minute at first, then twice as long after each further one, up to an hour. Wrong ones from many networks together slow down every browser you have not logged in with before.</p>
{% if logins %}<table><tr><th>When</th><th>What</th><th>From address</th></tr>
{% for l in logins %}<tr><td class=mute>{{ l.ts|ts }}</td><td>{% if l.action.startswith('Failed') %}<span class="pill bad">{{ l.action }}</span>{% else %}{{ l.action }}{% endif %}</td><td>{{ l.details }}</td></tr>{% endfor %}</table>{% endif %}</div>
<form method=post class=card action="{{ url_for('account_log') }}"><input type=hidden name=csrf value="{{ csrf_token() }}"><h2>Activity log</h2>
<label>Keep activity for this many days (0 = forever)<input type=number name=days min=0 max=36500 required value="{{ log_days }}" style="max-width:160px;display:block"></label>
<button>Save</button><p class=mute>Older entries are deleted for good, once a day when you open App Hub. Files, issues and people are not affected.</p></form>
<div class=card><h2>Server</h2><p class=mute>Data folder: <code>{{ datadir }}</code><br>Files use {{ used|human }} of {{ quota }} MB.
Biggest single upload: {{ gmax|int }} MB.</p></div>{% endblock %}""",

"docs.html": """{% extends "base.html" %}{% block body %}<h1>API docs</h1>
<div class=card><p>Every request needs an app's key in the header <code>X-API-Key: ah_…</code> (or <code>Authorization: Bearer ah_…</code>).
The key decides which app the request belongs to and what it may do (read / write / delete), and can be limited to some categories. All responses are JSON with <code>ok</code>.</p>
<table><tr><th>Method</th><th>Path</th><th>Permission</th><th>What it does</th></tr>
<tr><td>GET</td><td><code>/api/v1/ping</code></td><td>read</td><td>Checks the key; returns the app's rules</td></tr>
<tr><td>GET</td><td><code>/api/v1/files?category=&amp;q=&amp;limit=50</code></td><td>read</td><td>Lists files, newest first</td></tr>
<tr><td>GET</td><td><code>/api/v1/latest?category=updates</code></td><td>read</td><td>Newest file in a category (handy for app updates)</td></tr>
<tr><td>GET</td><td><code>/api/v1/files/&lt;id&gt;</code></td><td>read</td><td>File details incl. sha256</td></tr>
<tr><td>GET</td><td><code>/api/v1/files/&lt;id&gt;/download</code></td><td>read</td><td>Downloads the file (header <code>X-File-SHA256</code>)</td></tr>
<tr><td>POST</td><td><code>/api/v1/files</code></td><td>write</td><td>Upload: multipart fields <code>file</code>, <code>category</code>, <code>version</code>, <code>note</code></td></tr>
<tr><td>POST</td><td><code>/api/v1/json?category=json&amp;name=x.json</code></td><td>write</td><td>Upload a raw JSON body as a file</td></tr>
<tr><td>POST</td><td><code>/api/v1/files/&lt;id&gt;/share</code></td><td>write</td><td>JSON <code>{"days":7,"max_downloads":0}</code> → public link</td></tr>
<tr><td>DELETE</td><td><code>/api/v1/files/&lt;id&gt;</code></td><td>delete</td><td>Deletes a file</td></tr>
<tr><td>POST</td><td><code>/api/v1/user/token</code></td><td>write</td><td>JSON <code>{"email":"a@b.c","token":"…","code":"123456"}</code> saves the token for this address; <code>"token":null</code> removes it. Needs the code sent to the address</td></tr>
<tr><td>POST</td><td><code>/api/v1/user/code</code></td><td>read</td><td>JSON <code>{"email":"a@b.c"}</code> e-mails a one-time 6-digit code to the address</td></tr>
<tr><td>POST</td><td><code>/api/v1/user/check</code></td><td>read</td><td>JSON <code>{"email":"a@b.c","code":"123456"}</code> answers whether the code is right (sign-in for an app's own server)</td></tr>
<tr><td>POST</td><td><code>/api/v1/user/verify</code></td><td>read</td><td>JSON <code>{"email":"a@b.c","code":"123456","public_key":"(base64 of the TV key)"}</code> returns that address's saved token, sealed for that TV; with <code>"new_token"</code> and none saved yet, saves it first (<code>"registered":true</code>)</td></tr></table>
<p class=mute>Errors: 400 rule broken (wrong type, too big, unknown category, quota) · 401 bad key · 403 missing permission · 404 not found · 413 over the server's {{ gmax|int }} MB limit. Errors of the <code>/user/*</code> calls also carry <code>"reason"</code> (e.g. <code>wrong_code</code>, <code>too_soon</code>, <code>no_token</code>) for programs to branch on.</p></div>
<div class=card><h2>Examples</h2><pre>
# upload a diagnostics file
curl -H "X-API-Key: $KEY" -F file=@diag.zip -F category=diagnostics -F note="crash on start" {{ base }}/api/v1/files

# send JSON directly
curl -H "X-API-Key: $KEY" -H "Content-Type: application/json" -d '{"battery":81}' "{{ base }}/api/v1/json?name=status.json"

# check for an update and download it
curl -H "X-API-Key: $KEY" "{{ base }}/api/v1/latest?category=updates"
curl -H "X-API-Key: $KEY" -OJ {{ base }}/api/v1/files/FILE_ID/download</pre>
<pre>
# Python
import requests
H = {"X-API-Key": KEY}
r = requests.post("{{ base }}/api/v1/files", headers=H,
                  files={"file": open("debug.log", "rb")}, data={"category": "debug"})
print(r.json())
latest = requests.get("{{ base }}/api/v1/latest", headers=H, params={"category": "updates"}).json()</pre></div>
{% endblock %}""",
}
app.jinja_loader = DictLoader(TEMPLATES)


def base_url():
    return request.url_root.rstrip("/").replace("http://", "https://") if "pythonanywhere.com" in request.host \
        else request.url_root.rstrip("/")


# ---------------------------------------------------------------- admin auth routes
@app.route("/setup", methods=["GET", "POST"])
def setup():
    if setting("admin_hash"):
        return redirect(url_for("login"))
    if request.method == "POST":
        code = os.environ.get("APPHUB_SETUP_CODE", "").strip().upper() or \
               (open(SETUP_FILE).read().strip() if os.path.exists(SETUP_FILE) else None)
        f = request.form
        bad = guess("setup", lambda: code and secrets.compare_digest(
            f.get("code", "").strip().upper().encode(), code.encode()), overall=True)
        if bad is not None:
            flash(bad or "Wrong setup code.")
        elif len(f.get("pw", "")) < 10 or f["pw"] != f.get("pw2"):
            flash("Passwords must match and be at least 10 characters.")
        else:
            set_setting("admin_hash", generate_password_hash(f["pw"]))
            db().commit()
            if os.path.exists(SETUP_FILE):
                os.remove(SETUP_FILE)
            session.clear()
            session["admin"] = admin_pass()
            return remember_browser(redirect(url_for("dashboard")))
    return render_template("setup.html", setup_file=SETUP_FILE)


def admin_guess(right):
    """As guess(), for the admin password and codes. Wrong ones are written to the activity log."""
    bad = guess("admin", right, overall=True)
    if bad == "":
        log(None, "Failed admin login", request.remote_addr or "", actor="page visitor")
        db().commit()
    return bad


def admin_password_ok(pw):
    return check_password_hash(setting("admin_hash"), pw)


@app.route("/login", methods=["GET", "POST"])
def login():
    if not setting("admin_hash"):
        return redirect(url_for("setup"))
    if request.method == "POST":
        bad = admin_guess(lambda: admin_password_ok(request.form.get("pw", "")))
        if bad is None:
            nxt = safe_next(request.args.get("next"), url_for("dashboard"))
            if two_step_on():
                session["half"] = [admin_pass(), nxt]
                return redirect(url_for("login_code"))
            return let_admin_in(nxt)
        flash(bad or "Wrong password.")
    return render_template("login.html", heading="Admin login", admin_form=True)


def let_admin_in(nxt):
    keep = page_passes()
    session.clear()
    session["admin"], session["apps"] = admin_pass(), keep
    log(None, "Admin logged in", request.remote_addr or "", actor="admin")
    forget_guesses("admin")  # not before: the password alone must not buy new guesses at the code
    return remember_browser(redirect(nxt))


HALF_LOGIN = 5 * 60  # seconds between the password and the code


@app.route("/login/code", methods=["GET", "POST"])
def login_code():
    """The second step: a code from the admin's authenticator app."""
    half = session.get("half")
    if not half or not two_step_on() or not fresh(half[0], HALF_LOGIN):
        session.pop("half", None)
        return redirect(url_for("login"))
    if request.method == "POST":
        bad = admin_guess(lambda: second_step(request.form.get("code", "")))
        if bad is None:
            return let_admin_in(half[1])
        flash(bad or "Wrong code. Each code works once: wait for the next one.")
    return render_template("login_code.html")


@app.route("/logout", methods=["GET", "POST"])
def logout():
    if request.method == "POST":  # a link on another site cannot log the admin out
        session.clear()
    return redirect(url_for("login"))


# The two-step login is the usual time-based code (TOTP, RFC 6238) of Google Authenticator and others.
def totp(secret, step):
    """The 6-digit code for the base32 [secret] in half-minute number [step]."""
    mac = hmac.new(base64.b32decode(secret), struct.pack(">Q", step), hashlib.sha1).digest()
    at = mac[-1] & 15
    return f"{(int.from_bytes(mac[at:at + 4], 'big') & 0x7fffffff) % 1000000:06d}"


def totp_step(secret, code):
    """The half-minute [code] belongs to, allowing a clock one step off, or None."""
    t = int(now() // 30)
    for step in (t, t - 1, t + 1):
        if secrets.compare_digest(totp(secret, step).encode(), code.encode()):
            return step
    return None


def two_step_off():
    """The way back in for an admin who lost both the phone and the recovery codes."""
    return os.environ.get("APPHUB_DISABLE_2FA", "").strip() == "1"


def two_step_on():
    return bool(setting("totp_secret")) and not two_step_off()


def recovery_hash(code):
    return hashlib.sha256(("apphub-recovery:" + code).encode()).hexdigest()


def second_step(code):
    """Uses up a code from the authenticator app, or a recovery code. Each works once."""
    code, con = re.sub(r"[\s-]", "", code).lower(), db()
    if re.fullmatch(r"[0-9]{6}", code):
        try:
            step = totp_step(unprotect(setting("totp_secret")), code)
        except (InvalidTag, ValueError):
            return False  # SECRET_KEY changed: only the recovery codes are left
        last = setting("totp_last", "0")
        done = step is not None and step > int(last) and con.execute(
            "UPDATE settings SET value=? WHERE key='totp_last' AND value=?", (str(step), last)).rowcount
    else:
        saved = setting("totp_recovery", "[]")
        left = [h for h in json.loads(saved) if h != recovery_hash(code)]
        done = len(left) < len(json.loads(saved)) and con.execute(
            "UPDATE settings SET value=? WHERE key='totp_recovery' AND value=?", (json.dumps(left), saved)).rowcount
    con.commit()
    return bool(done)


def account_page(**extra):
    logins = db().execute("SELECT * FROM log WHERE action IN ('Failed admin login','Admin logged in') "
                          "ORDER BY ts DESC LIMIT 20").fetchall()
    return render_template("account.html", datadir=DATA_DIR, used=total_usage(), quota=int(ACCOUNT_QUOTA_MB),
                           gmax=GLOBAL_MAX_MB, logins=logins, admin_days=ADMIN_DAYS, guesses=FREE_GUESSES,
                           log_days=log_days(), two_step=bool(setting("totp_secret")), two_step_off=two_step_off(),
                           left=len(json.loads(setting("totp_recovery", "[]"))), **extra)


@app.route("/account", methods=["GET", "POST"])
@admin_only
def account():
    if request.method == "POST":
        f = request.form
        bad = admin_guess(lambda: admin_password_ok(f.get("old", "")))
        if bad is not None:
            flash(bad or "Current password is wrong.")
        elif len(f.get("pw", "")) < 10 or f["pw"] != f.get("pw2"):
            flash("New passwords must match and be at least 10 characters.")
        else:
            set_setting("admin_hash", generate_password_hash(f["pw"]))
            log(None, "Admin password changed")
            db().commit()
            session["admin"] = admin_pass()
            flash("Password changed. Every other browser is logged out.")
    return account_page()


@app.route("/account/sign-out", methods=["POST"])
@admin_only
def account_sign_out():
    set_setting("admin_epoch", secrets.token_hex(8))
    log(None, "All other admin browsers signed out")
    db().commit()
    session["admin"] = admin_pass()
    flash("Every other browser is logged out.")
    return redirect(url_for("account"))


@app.route("/account/2fa", methods=["POST"])
@admin_only
def account_2fa():
    """Turns the two-step login on (start, then on with a first code) or off."""
    f, action = request.form, request.form.get("action")
    if action in ("start", "off"):
        bad = admin_guess(lambda: admin_password_ok(f.get("pw", "")))
        if bad is not None:
            flash(bad or "Wrong password.")
            return redirect(url_for("account"))
    if action == "start" and not setting("totp_secret"):
        # Not a setting yet: the two-step login only starts once the phone has shown a right code.
        session["totp_new"] = protect(base64.b32encode(secrets.token_bytes(20)).decode())
        return two_step_setup()
    if action == "on" and not setting("totp_secret") and session.get("totp_new"):
        secret = unprotect(session["totp_new"])
        step = totp_step(secret, re.sub(r"\s", "", f.get("code", "")))
        if step is None:
            flash("That code is not right. Check that the phone's clock is set automatically, and try the next code.")
            return two_step_setup()
        codes = ["-".join(re.findall("....", secrets.token_hex(8))) for _ in range(10)]
        set_setting("totp_secret", protect(secret))
        set_setting("totp_last", str(step))
        set_setting("totp_recovery", json.dumps([recovery_hash(c.replace("-", "")) for c in codes]))
        log(None, "Two-step login turned on")
        db().commit()
        session.pop("totp_new")
        session["admin"] = admin_pass()
        return account_page(recovery=codes)
    if action == "off" and setting("totp_secret"):
        bad = None if two_step_off() else admin_guess(lambda: second_step(f.get("code", "")))
        if bad is not None:
            flash(bad or "Wrong code. Each code works once: wait for the next one.")
            return redirect(url_for("account"))
        db().execute("DELETE FROM settings WHERE key IN ('totp_secret','totp_last','totp_recovery')")
        log(None, "Two-step login turned off")
        db().commit()
        session["admin"] = admin_pass()
        flash("Two-step login is off.")
    return redirect(url_for("account"))


def two_step_setup():
    """The page with the QR code. It is drawn here, so the secret goes to nobody else."""
    secret = unprotect(session["totp_new"])
    link = f"otpauth://totp/App%20Hub:admin?secret={secret}&issuer=App%20Hub"
    qr = segno.make(link, error="m").svg_inline(scale=5, dark="#000", light="#fff")
    return account_page(qr=Markup(qr), key=" ".join(re.findall("....", secret)))


# ---------------------------------------------------------------- cleaning up the activity log
LOG_DAYS = 365


def log_days():
    return int(setting("log_days", LOG_DAYS))


def clean_log():
    """Deletes old activity, at most once a day, while the admin opens the start page."""
    if log_days() and setting("log_cleaned") != today():
        db().execute("DELETE FROM log WHERE ts<?", (now() - log_days() * 86400,))
        set_setting("log_cleaned", today())
        db().commit()


@app.route("/account/log", methods=["POST"])
@admin_only
def account_log():
    days = request.form.get("days", "").strip()
    if not re.fullmatch(r"[0-9]{1,5}", days):
        flash("Nothing was changed: enter a number of days.")
    else:
        set_setting("log_days", str(int(days)))
        set_setting("log_cleaned", "")
        log(None, "Activity log kept for", f"{int(days)} days" if int(days) else "ever")
        db().commit()
        flash("Saved.")
    return redirect(url_for("account"))


@app.route("/docs")
@admin_only
def docs():
    return render_template("docs.html", base=base_url(), gmax=GLOBAL_MAX_MB)


# ------------------------------------------------- user accounts: e-mail + one-time code
# Mail is sent through the anonymous mail API of proxynova.com, adapted from
# Anonymous_Mailer/example_sample_v2.py: a browser-like session (cookies between the
# sending page and the API call) and a bounded retry of rate limits / server errors.
MAIL_API_URL = "https://api.proxynova.com/v1/send_email"
MAIL_PAGE_URL = "https://www.proxynova.com/tools/send-anonymous-email/"
MAIL_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "application/json, text/plain, */*",
    "Origin": "https://www.proxynova.com",
    "Referer": MAIL_PAGE_URL,
}
# Shown to the recipient as the sender's name; the service hides the real address.
MAIL_FROM = os.environ.get("APPHUB_MAIL_FROM", "App Hub")
# Optional HTTP proxy for the mail calls only (e.g. a Windscribe proxy URL), so the
# code e-mail leaves the server from a chosen exit. Database and file storage stay direct.
MAIL_PROXY = os.environ.get("APPHUB_MAIL_PROXY", "").strip()
# "html" sends the code e-mail as an HTML page. The mail API documents plain text only, so the
# default stays "text" until an HTML message has been seen to arrive well in a real inbox.
MAIL_FORMAT = os.environ.get("APPHUB_MAIL_FORMAT", "text").strip().lower()
MAIL_MAX_ATTEMPTS = 6  # per message, as in example_sample_v2.py
MAIL_RETRY_WAIT = 10   # seconds between attempts (a longer server Retry-After wins)
MAIL_MESSAGE_MIN = 20  # the API requires messages of at least 20 characters
CODE_TTL = 10 * 60     # a code expires 10 minutes after it is sent
CODE_RESEND = 120      # seconds between two codes for the same address
CODE_ATTEMPTS = 5      # wrong entries before a code is cancelled
MAIL_PER_DAY = 50      # cap on codes per day, to respect the service's rate limits
MAIL_PER_APP = 30      # of those for one app, so that it cannot use up the codes of the others
MAIL_PER_ADDRESS = 8   # codes per day for one address, over all apps
EMAIL_RE = re.compile(r"[^@\s\x00-\x1f\x7f]+@[^@\s\x00-\x1f\x7f]+\.[^@\s\x00-\x1f\x7f]+")


class MailError(Exception):
    pass


def make_ssl_context():
    """Verify TLS against certifi's CA bundle, also on Pythons that ship none."""
    return ssl.create_default_context(cafile=certifi.where())


def mail_opener():
    """A browser-like session: cookies flow from the page visit to the API call.

    An explicit proxy map (empty when MAIL_PROXY is unset) keeps the calls direct
    even when the process environment defines HTTP(S) proxies.
    """
    proxies = {"http": MAIL_PROXY, "https": MAIL_PROXY} if MAIL_PROXY else {}
    return urllib.request.build_opener(
        urllib.request.HTTPSHandler(context=make_ssl_context()),
        urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()),
        urllib.request.ProxyHandler(proxies),
    )


_mail_session = None  # one session per process, like the script's module-level opener


def warm_session():
    """Visit the sending page once so the API sees browser-like cookies."""
    try:
        req = urllib.request.Request(MAIL_PAGE_URL, headers=MAIL_HEADERS)
        with _mail_session.open(req, timeout=30):
            pass
    except Exception:
        pass  # the API call may still work without the warm-up


def send_once(to, subject, message):
    """One POST to the API: (status, body, Retry-After), or (None, error, None)."""
    payload = {"to": to, "from": MAIL_FROM, "subject": subject, "message": message}
    h = dict(MAIL_HEADERS)
    h["Content-Type"] = "application/json;charset=utf-8"
    req = urllib.request.Request(MAIL_API_URL, data=json.dumps(payload).encode(), headers=h, method="POST")
    try:
        with _mail_session.open(req, timeout=30) as r:
            return r.status, r.read().decode(), r.headers.get("Retry-After")
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode(), e.headers.get("Retry-After")
    except Exception as e:
        return None, str(e), None


def is_limit(status, body):
    b = body.lower()
    return status == 429 or "api limit" in b or "backend service error" in b or "too many" in b or "too quickly" in b or "try again later" in b


def send_mail(to, subject, message):
    if len(message) < MAIL_MESSAGE_MIN:
        raise MailError(f"The mail service needs a message of at least {MAIL_MESSAGE_MIN} characters.")
    global _mail_session
    if _mail_session is None:
        _mail_session = mail_opener()
        warm_session()
    for attempt in range(1, MAIL_MAX_ATTEMPTS + 1):
        status, body, retry_after = send_once(to, subject, message)
        if status and 200 <= status < 300:
            return
        if attempt < MAIL_MAX_ATTEMPTS and (is_limit(status, body) or (status or 0) >= 500):
            wait = max(MAIL_RETRY_WAIT, int(retry_after)) if retry_after and retry_after.isdigit() else MAIL_RETRY_WAIT
            time.sleep(wait)
            continue
        print(f"[apphub] mail error: {status} {body.strip()[:200]}", flush=True)
        if status is None:
            raise MailError("The mail service could not be reached. The code may or may not have been sent.")
        raise MailError("The mail service did not accept the message. No code was sent. Try again later.")


def resend_wait(email):
    """Seconds until another code may be sent to [email]; 0 means now."""
    last = db().execute("SELECT created_at FROM user_codes WHERE email=? ORDER BY created_at DESC",
                        (email,)).fetchone()
    return max(0, math.ceil(last["created_at"] + CODE_RESEND - now())) if last else 0


def wait_text(seconds):
    return f"{seconds // 60}:{seconds % 60:02d}"


CODE_NOTES = ("It works once and expires in 10 minutes. A new code replaces this one.",
              "Enter it only in the app or page where you asked for it. Nobody from App Hub will ever "
              "ask you for this code, so never give it to anyone.",
              "If you did not ask for it, ignore this message.")


def code_mail(code):
    """The body of the code e-mail, as plain text or (APPHUB_MAIL_FORMAT=html) as an HTML page."""
    if MAIL_FORMAT != "html":
        return f"Your one-time code is: {code}\n\n" + "\n\n".join(CODE_NOTES)
    notes = "".join(f'<p style="margin:0 0 12px">{html.escape(n)}</p>' for n in CODE_NOTES[:2])
    return (
        '<!doctype html><html><body style="margin:0;padding:24px;background:#f6f7f9;'
        'font-family:Segoe UI,Arial,sans-serif;color:#1d2330">'
        '<div style="max-width:480px;margin:0 auto;background:#ffffff;border:1px solid #e4e7ec;'
        'border-radius:12px;padding:24px">'
        f'<h1 style="font-size:20px;margin:0 0 16px">{html.escape(MAIL_FROM)}</h1>'
        '<p style="margin:0 0 8px">Your one-time code is:</p>'
        '<p style="font-size:34px;letter-spacing:8px;font-weight:bold;font-family:Consolas,Menlo,monospace;'
        f'margin:0 0 20px;color:#2f6690">{code}</p>{notes}'
        f'<p style="margin:16px 0 0;color:#667085;font-size:13px">{html.escape(CODE_NOTES[2])}</p>'
        '</div></body></html>')


def code_hash_of(email, code):
    """Codes are stored keyed with SECRET_KEY: six digits behind a plain hash could simply be tried out."""
    return stamp("code", email, code)


_mail_seconds = 2.0  # how long the last code e-mail took to send


def send_code(email, purpose, app_id=0, pretend=False):
    """E-mails a one-time code. It only works in app [app_id], or (0) on App Hub's own sign-in page.
    With [pretend] (see unlisted) everything looks the same, but there is no e-mail and no right code."""
    global _mail_seconds
    con = db()
    con.execute("DELETE FROM user_codes WHERE created_at<?", (now() - 24 * 3600,))
    wait = resend_wait(email)
    if wait:
        e = RuleError(f"A code was already sent to {email}. You can ask for a new one in {wait_text(wait)} "
                      f"(minutes:seconds).", "too_soon")
        e.wait = wait
        raise e
    def today_s(where, *args):
        return con.execute(f"SELECT COUNT(*) FROM user_codes WHERE created_at>? AND {where}",
                           (now() - 24 * 3600, *args)).fetchone()[0]
    if today_s("email=?", email) >= MAIL_PER_ADDRESS:
        raise RuleError(f"Too many codes were sent to {email} today. Try again tomorrow.", "daily_limit")
    if today_s("app_id=? AND purpose<>'pretend'", app_id) >= MAIL_PER_APP:
        raise RuleError("This app has reached its daily code limit. Try again tomorrow.", "daily_limit")
    if today_s("purpose<>'pretend'") >= MAIL_PER_DAY:
        raise RuleError("This hub has reached its daily code limit. Try again tomorrow.", "daily_limit")
    # Never the same code twice in a row (or as any code of the last day) for one address.
    recent = {r["code_hash"] for r in con.execute("SELECT code_hash FROM user_codes WHERE email=?", (email,)).fetchall()}
    while True:
        code = f"{secrets.randbelow(1000000):06d}"
        code_hash = code_hash_of(email, code)
        if code_hash not in recent:
            break
    t = now()
    # A new code replaces the earlier ones: they stop working.
    con.execute("UPDATE user_codes SET used=1 WHERE email=? AND app_id=? AND used=0", (email, app_id))
    con.execute("INSERT INTO user_codes(email,code_hash,purpose,created_at,expires_at,app_id) VALUES(?,?,?,?,?,?)",
                (email, stamp(secrets.token_hex(16)) if pretend else code_hash, "pretend" if pretend else purpose,
                 t, t + CODE_TTL, app_id))
    con.commit()
    if pretend:
        time.sleep(min(_mail_seconds, 5) * (0.8 + secrets.randbelow(40) / 100))
        return
    try:
        started = time.monotonic()
        send_mail(email, "Your App Hub code", code_mail(code))
        _mail_seconds = time.monotonic() - started
    except MailError:
        con.execute("DELETE FROM user_codes WHERE email=? AND created_at=?", (email, t))
        con.commit()
        raise


def use_code(code_id):
    """Uses up a right code, once: False when another call was first."""
    done = db().execute("UPDATE user_codes SET used=1 WHERE id=? AND used=0", (code_id,)).rowcount
    db().commit()
    return bool(done)


def verify_code(email, code, app_id=0, keep=False):
    """Consume a one-time code asked for in the same place, or raise RuleError. Each try is counted before
    the code is looked at, in one step, so tries sent at the same moment gain nothing. With [keep] a right
    code is not used up yet: its id is returned, for use_code."""
    con = db()
    row = con.execute("SELECT * FROM user_codes WHERE email=? AND app_id=? AND used=0 AND expires_at>?"
                      " ORDER BY created_at DESC", (email, app_id, now())).fetchone()
    counted = row and con.execute("UPDATE user_codes SET attempts=attempts+1 WHERE id=? AND used=0 AND attempts<?",
                                  (row["id"], CODE_ATTEMPTS)).rowcount
    con.commit()
    if not counted:
        raise RuleError("That code is not valid. Ask for a new one.", "invalid_code")
    if secrets.compare_digest(row["code_hash"], code_hash_of(email, code.strip())):
        if keep:
            con.execute("UPDATE user_codes SET attempts=attempts-1 WHERE id=?", (row["id"],))
            con.commit()
            return row["id"]
        if not use_code(row["id"]):
            raise RuleError("That code is not valid. Ask for a new one.", "invalid_code")
        return row["id"]
    over = con.execute("UPDATE user_codes SET used=1 WHERE id=? AND attempts>=?", (row["id"], CODE_ATTEMPTS)).rowcount
    con.commit()
    raise RuleError("Wrong code." + (" Too many wrong tries - ask for a new code." if over else ""),
                    "too_many_tries" if over else "wrong_code")


# ------------------------------------------ saved tokens: one per e-mail, claimed with a code
# A token (for example a sider.ai access token) is stored per e-mail address, encrypted at rest.
# It only ever leaves the server sealed for one TV's key, after that address proves it can read
# its mail. The sealing is the same format as token_vault.py, reversed by TokenKey.kt on the TV.
def token_secret_key():
    """Protects saved tokens at rest. Derived from SECRET_KEY, which must not change."""
    return hashlib.sha256(("apphub-user-token:v1:" + app.secret_key).encode()).digest()


def protect(text):
    nonce = secrets.token_bytes(12)
    return base64.b64encode(nonce + AESGCM(token_secret_key()).encrypt(nonce, text.encode(), None)).decode("ascii")


def unprotect(value):
    raw = base64.b64decode(value)
    return AESGCM(token_secret_key()).decrypt(raw[:12], raw[12:], None).decode("utf-8")


def lost_accounts(app_id=None):
    """Saved tokens the current SECRET_KEY cannot read: one {id, slug, name, total, rows} per app."""
    apps = {}
    for r in db().execute("SELECT t.email, t.token, a.id, a.slug, a.name FROM user_tokens t "
                          "JOIN apps a ON a.id=t.app_id ORDER BY LOWER(a.name), a.id, t.email").fetchall():
        if app_id not in (None, r["id"]):
            continue
        a = apps.setdefault(r["id"], dict(id=r["id"], slug=r["slug"], name=r["name"], total=0, rows=[]))
        a["total"] += 1
        try:
            unprotect(r["token"])
        except (InvalidTag, ValueError):  # ValueError: damaged, not even in the right form
            a["rows"].append(r)
    return [a for a in apps.values() if a["rows"]]


def token_key_name(public_key):
    """The token lock ID: a short name for a TV key, shown by both ends for comparison."""
    name = hashlib.sha256(public_key).hexdigest()[:20].upper()
    return "-".join(name[i:i + 4] for i in range(0, 20, 4))


def tv_key(public_key):
    """The RSA-2048 public key of one TV (DER, X.509), or ValueError."""
    key = serialization.load_der_public_key(public_key)
    if not isinstance(key, rsa.RSAPublicKey) or key.key_size != 2048:
        raise ValueError("that is not a TV key")
    return key


def token_key_check():
    """A fingerprint of the token key, kept in settings to notice a changed SECRET_KEY."""
    return hashlib.sha256(b"apphub-token-key-check:" + token_secret_key()).hexdigest()[:16]


def remember_token_key():
    if setting("token_key_check") is None:
        set_setting("token_key_check", token_key_check())
        db().commit()


def check_secret_key():
    """Warns in the server log when saved tokens are (or would become) unreadable."""
    c = connect()
    try:
        stored = c.execute("SELECT value FROM settings WHERE key='token_key_check'").fetchone()
        if stored is None:
            sample = c.execute("SELECT token FROM user_tokens").fetchone()
            if sample is None:
                return
            try:
                unprotect(sample["token"])
            except InvalidTag:
                print("[apphub] ERROR: saved e-mail tokens cannot be read with this SECRET_KEY. "
                      "Restore the previous SECRET_KEY, or save the tokens again.", flush=True)
                return
            c.execute("INSERT INTO settings(key,value) VALUES('token_key_check',?)", (token_key_check(),))
            c.commit()
        elif stored["value"] != token_key_check():
            print("[apphub] ERROR: SECRET_KEY is not the one the saved e-mail tokens were made with. "
                  "Restore the previous SECRET_KEY, or save the tokens again.", flush=True)
    finally:
        c.close()


def seal_bytes(data, public_key):
    """Encrypts for the key in one TV's Android Keystore: the wrapped AES key (256 bytes), the nonce
    (12), then the data with its GCM tag."""
    key = tv_key(public_key)
    secret, nonce = AESGCM.generate_key(256), secrets.token_bytes(12)
    # Android Keystore uses SHA-1 inside MGF1 even when the main digest is SHA-256.
    wrapped = key.encrypt(secret, rsa_padding.OAEP(rsa_padding.MGF1(hashes.SHA1()), hashes.SHA256(), None))
    return wrapped + nonce + AESGCM(secret).encrypt(nonce, data, None)


def seal_for_tv(token, public_key):
    """A token sealed for one TV, as text. TokenKey.kt reverses this."""
    return base64.b64encode(seal_bytes(token.encode(), public_key)).decode("ascii")


MEMBER_PW_MIN = 8       # characters in a password the admin sets for one person
MEMBER_PW_TRIES = 5     # wrong passwords in a row before the person is locked out
MEMBER_LOCK = 15 * 60   # seconds a locked-out person waits


MEMBER_GUESSES = 30     # wrong passwords per hour from one network, over everyone in all apps
NO_HASH = generate_password_hash(secrets.token_hex(16))  # checked for unknown people, to take as long


def check_member_password(a, email, password):
    """Signs one listed person in with the password the admin set, or raises RuleError. Each try is
    counted before the password is looked at, in one step, as in verify_code."""
    def refuse(wait, text):
        e = RuleError(text, "locked")
        e.wait = wait
        raise e
    con, per_network = db(), not g.get("api_key")  # an app's own server calls for many people
    if per_network:
        wait = network_wait("member", MEMBER_GUESSES, count=False)
        if wait:
            refuse(wait, too_many_text(wait))
    counted = con.execute("UPDATE app_members SET locked_until=CASE WHEN failed+1>=? THEN ? ELSE 0 END, "
                          "failed=CASE WHEN failed+1>=? THEN 0 ELSE failed+1 END "
                          "WHERE app_id=? AND email=? AND locked_until<=?",
                          (MEMBER_PW_TRIES, now() + MEMBER_LOCK, MEMBER_PW_TRIES, a["id"], email, now())).rowcount
    con.commit()
    m = member(a["id"], email)
    if not m:  # nobody to lock out, but a stranger must not see the difference
        kind = f"nobody:{a['id']}"
        tries = [t["ts"] for t in con.execute("SELECT ts FROM hits WHERE kind=? AND who=? ORDER BY ts", (kind, email)).fetchall()]
        if len(tries) >= MEMBER_PW_TRIES and tries[-1] + MEMBER_LOCK > now():
            wait = max(1, math.ceil(tries[-1] + MEMBER_LOCK - now()))
            refuse(wait, f"Too many wrong passwords. Try again in {wait_text(wait)} (minutes:seconds).")
        if len(tries) >= MEMBER_PW_TRIES:
            con.execute("DELETE FROM hits WHERE kind=? AND who=?", (kind, email))
        con.execute("INSERT INTO hits(kind,who,ts) VALUES(?,?,?)", (kind, email, now()))
        con.commit()
    if m and not counted:
        wait = max(1, math.ceil(m["locked_until"] - now()))
        refuse(wait, f"Too many wrong passwords. Try again in {wait_text(wait)} (minutes:seconds).")
    known = bool(m and m["pw_hash"])
    if check_password_hash(m["pw_hash"] if known else NO_HASH, password or "") and known:
        con.execute("UPDATE app_members SET failed=0, locked_until=0 WHERE app_id=? AND email=?", (a["id"], email))
        con.commit()
        return
    if per_network:
        network_wait("member", MEMBER_GUESSES)
    raise RuleError("Wrong e-mail address or password.", "wrong_password")


def user_only(fn):
    @wraps(fn)
    def w(*a, **k):
        if not session.get("user"):
            return redirect(url_for("user_login", next=request.path))
        return fn(*a, **k)
    return w


@app.route("/user/login", methods=["GET", "POST"])
def user_login():
    if session.get("user"):
        return redirect(url_for("user_home"))
    nxt = safe_next(request.form.get("next") or request.args.get("next"), "")
    if request.method == "POST":
        email = request.form.get("email", "").strip().lower()[:254]
        if not EMAIL_RE.fullmatch(email):
            flash("That is not a valid e-mail address.")
        else:
            known = db().execute("SELECT 1 FROM users WHERE email=?", (email,)).fetchone()
            try:
                wait = 0 if resend_wait(email) else network_wait("code", CLIENT_CODES_PER_HOUR)
                if wait:
                    raise RuleError(too_many_text(wait))
                send_code(email, "login" if known else "register")
            except (RuleError, MailError) as e:
                flash(str(e))
            else:
                return redirect(url_for("user_verify", email=email, **({"next": nxt} if nxt else {})))
    return render_template("user_login.html", next=nxt)


@app.route("/user/verify", methods=["GET", "POST"])
def user_verify():
    if session.get("user"):
        return redirect(url_for("user_home"))
    email = (request.form.get("email") or request.args.get("email") or "").strip().lower()[:254]
    nxt = safe_next(request.form.get("next") or request.args.get("next"), url_for("user_home"))
    if request.method == "POST":
        if not EMAIL_RE.fullmatch(email):
            flash("That is not a valid e-mail address.")
        else:
            try:
                verify_code(email, request.form.get("code", ""))
            except RuleError as e:
                flash(str(e))
            else:
                if not db().execute("SELECT 1 FROM users WHERE email=?", (email,)).fetchone():
                    db().execute("INSERT INTO users(email,created_at) VALUES(?,?)", (email, now()))
                    log(None, "User registered", email, actor="user:" + email)
                db().execute("UPDATE users SET last_login=? WHERE email=?", (now(), email))
                db().commit()
                keep = page_passes()
                session.clear()
                session["user"], session["apps"] = {"email": email, "at": now()}, keep
                return redirect(nxt)
    wait = resend_wait(email) if EMAIL_RE.fullmatch(email) else 0
    return render_template("user_verify.html", email=email, next=nxt, wait=wait, wait_text=wait_text(wait))


@app.route("/user")
@user_only
def user_home():
    email = session["user"]["email"]
    apps = [dict(a, cats=split_list(a["page_show"])) for a in
            db().execute("SELECT * FROM apps ORDER BY LOWER(name)").fetchall()
            if not closed(a) and (a["page_access"] == "public" or (
                a["page_access"] in ("users", "listed") and not refusal(a, email)))]
    return render_template("user_home.html", apps=apps, email=session["user"]["email"])


@app.route("/user/logout", methods=["POST"])
def user_logout():
    session.pop("user", None)
    return redirect(url_for("user_login"))


# ---------------------------------------------------------------- apps (admin)
@app.route("/")
@admin_only
def dashboard():
    clean_log()
    apps = []
    for a in db().execute("SELECT * FROM apps ORDER BY LOWER(name)").fetchall():
        n, used = app_usage(a["id"])
        nkeys = db().execute("SELECT COUNT(*) FROM keys WHERE app_id=? AND revoked=0", (a["id"],)).fetchone()[0]
        apps.append(dict(a, n=n, used=used, nkeys=nkeys, cats=categories(a)))
    used = total_usage()
    return render_template("dashboard.html", apps=apps, lost=lost_accounts(), used=used, quota=int(ACCOUNT_QUOTA_MB),
                           pct=min(100, used / (ACCOUNT_QUOTA_MB * 1024 * 1024) * 100))


@app.route("/a/<slug>/reset-unreadable", methods=["POST"])
@admin_only
def reset_unreadable(slug):
    """Deletes the app's saved tokens that the current SECRET_KEY cannot read, and those people's
    sessions, so they can register again. Only ever by hand: after a wrong SECRET_KEY was set by
    mistake, the right one still brings these accounts back."""
    a = get_app(slug)
    if request.form.get("confirm", "").strip() != slug:
        flash("Nothing was reset: type the app's short id to confirm.")
        return redirect(url_for("dashboard"))
    con = db()
    lost = [r for x in lost_accounts(a["id"]) for r in x["rows"]]
    for r in lost:
        # A token saved again since it was read above is a good one: it and its session stay.
        con.execute("DELETE FROM user_tokens WHERE app_id=? AND email=? AND token=?", (a["id"], r["email"], r["token"]))
        con.execute("DELETE FROM app_sessions WHERE app_id=? AND email=? AND NOT EXISTS "
                    "(SELECT 1 FROM user_tokens t WHERE t.app_id=? AND t.email=?)",
                    (a["id"], r["email"], a["id"], r["email"]))
        log(a["id"], "Unreadable account reset", r["email"])
    if lost and not lost_accounts():
        set_setting("token_key_check", token_key_check())  # nothing needs the earlier key any more
    con.commit()
    flash(f"{len(lost)} unreadable account(s) reset in {a['name']}.")
    return redirect(url_for("dashboard"))


@app.route("/files")
@admin_only
def all_files():
    """Every file of every app, newest first, filtered by app, category, account and TV."""
    f_app, f_cat = request.args.get("app", ""), request.args.get("cat", "").strip().lower()
    f_account, f_device = request.args.get("account", ""), request.args.get("device", "")
    q = request.args.get("q", "").strip()
    where, args = ["1=1"], []
    if f_app:
        where, args = where + ["a.slug=?"], args + [f_app]
    if f_cat:
        where, args = where + ["f.category=?"], args + [f_cat]
    if f_account == "-":
        where.append("COALESCE(f.account,'')=''")
    elif f_account:
        where, args = where + ["f.account=?"], args + [f_account]
    if f_device:
        where, args = where + ["f.device=?"], args + [f_device]
    if q:
        where.append("(f.filename LIKE ? OR f.note LIKE ? OR f.version LIKE ?)")
        args += [f"%{q}%"] * 3
    sql = " FROM files f JOIN apps a ON a.id=f.app_id WHERE " + " AND ".join(where)
    con = db()
    total, size = con.execute("SELECT COUNT(*), COALESCE(SUM(f.size),0)" + sql, args).fetchone().values()
    files = con.execute("SELECT f.*, a.slug, a.name AS app_name" + sql + " ORDER BY f.created_at DESC LIMIT 500",
                        args).fetchall()
    accounts = [r[0] for r in con.execute("SELECT DISTINCT account FROM files WHERE account<>'' ORDER BY account")]
    devices = [(r[0], r[1]) for r in con.execute(
        "SELECT device, MAX(device_name) FROM files WHERE device<>'' GROUP BY device ORDER BY device")]
    return render_template("all_files.html", files=files, total=int(total), size=int(size),
                           apps=con.execute("SELECT slug, name FROM apps ORDER BY LOWER(name)").fetchall(),
                           accounts=accounts, devices=devices, f_app=f_app, f_cat=f_cat,
                           f_account=f_account, f_device=f_device, q=q)


def issue_rows(where, args, limit=500):
    """Issues matching [where], newest first, ready for _issues.html."""
    rows = []
    for i in db().execute("SELECT i.*, a.slug, a.name AS app_name, f.id AS has_file FROM issues i "
                          "JOIN apps a ON a.id=i.app_id LEFT JOIN files f ON f.id=i.file_id WHERE " + where +
                          " ORDER BY i.created_at DESC LIMIT ?", args + [limit]).fetchall():
        facts = json.loads(i["details"] or "{}")
        about = [facts.get(k) for k in ("episode_label", "provider", "server", "query")]
        rows.append(dict(i, facts=facts, about=" · ".join(dict.fromkeys(x for x in about if x))))
    return rows


@app.route("/issues")
@admin_only
def issues_page():
    """Every issue users reported, newest first, with a count per category (the issue's type)."""
    import_issues()
    flt = {k: request.args.get(k, "").strip() or None for k in ("state", "type", "app", "account", "device", "q")}
    if flt["state"] not in ("resolved", "all"):
        flt["state"] = "open"
    where, args = [{"open": "i.resolved_at=0", "resolved": "i.resolved_at>0", "all": "1=1"}[flt["state"]]], []
    if flt["app"]:
        where, args = where + ["a.slug=?"], args + [flt["app"]]
    if flt["account"] == "-":
        where.append("i.account=''")
    elif flt["account"]:
        where, args = where + ["i.account=?"], args + [flt["account"]]
    if flt["device"]:
        where, args = where + ["i.device=?"], args + [flt["device"]]
    if flt["q"]:
        where.append("(LOWER(i.message) LIKE ? OR LOWER(i.title) LIKE ? OR LOWER(i.details) LIKE ?)")
        args += [f"%{flt['q'].lower()}%"] * 3
    con = db()
    types = con.execute("SELECT i.type, MAX(i.label) AS label, COUNT(*) AS n FROM issues i "
                        "JOIN apps a ON a.id=i.app_id WHERE " + " AND ".join(where) +
                        " GROUP BY i.type ORDER BY n DESC, i.type", args).fetchall()
    all_types = sum(t["n"] for t in types)
    total = all_types
    if flt["type"]:
        where, args = where + ["i.type=?"], args + [flt["type"]]
        total = sum(t["n"] for t in types if t["type"] == flt["type"])
    return render_template("issues.html", issues=issue_rows(" AND ".join(where), args), flt=flt, types=types,
                           total=total, all_types=all_types,
                           apps=con.execute("SELECT slug, name FROM apps ORDER BY LOWER(name)").fetchall(),
                           accounts=[r[0] for r in con.execute(
                               "SELECT DISTINCT account FROM issues WHERE account<>'' ORDER BY account")])


@app.route("/issues/<fid>/delete", methods=["POST"])
@admin_only
def issue_delete(fid):
    """Deletes an issue, and its file when that still exists."""
    f = db().execute("SELECT * FROM files WHERE id=?", (fid,)).fetchone()
    if f and is_issue_file(f["category"], f["filename"]):
        remove_file_row(f, "issue deleted")
    db().execute("DELETE FROM issues WHERE file_id=?", (fid,))
    db().commit()
    flash("Issue deleted.")
    return redirect(safe_next(request.form.get("next"), url_for("issues_page")))


@app.route("/issues/<fid>/update", methods=["POST"])
@admin_only
def issue_update(fid):
    """Marks an issue as resolved or open again, or saves the admin's note on it."""
    i = db().execute("SELECT * FROM issues WHERE file_id=?", (fid,)).fetchone()
    if not i:
        abort(404)
    action = request.form.get("action")
    if action in ("resolve", "reopen"):
        db().execute("UPDATE issues SET resolved_at=? WHERE file_id=?", (now() if action == "resolve" else 0, fid))
        log(i["app_id"], "Issue resolved" if action == "resolve" else "Issue reopened", i["title"] or i["label"])
    elif action == "note":
        db().execute("UPDATE issues SET admin_note=? WHERE file_id=?", (request.form.get("note", "").strip()[:2000], fid))
        log(i["app_id"], "Issue note saved", i["title"] or i["label"])
    else:
        abort(400, "Unknown action.")
    db().commit()
    return redirect(safe_next(request.form.get("next"), url_for("issues_page")))


def known_users():
    """Everyone App Hub knows by e-mail: {email: {email, files, issues, seen, created, blocked}}."""
    users = {}

    def add(sql, **fields):
        for r in db().execute(sql).fetchall():
            u = users.setdefault(r["email"], dict(email=r["email"], files=0, issues=0, seen=0, created=0, blocked=0))
            for name, column in fields.items():
                u[name] = max(u[name], r[column] or 0)
    add("SELECT email, created_at, last_login FROM users", created="created_at", seen="last_login")
    add("SELECT email FROM app_members")
    add("SELECT email FROM user_tokens")
    add("SELECT email, COUNT(*) AS n FROM app_blocks GROUP BY email", blocked="n")
    add("SELECT email FROM app_limits")
    add("SELECT email, MAX(last_used) AS t FROM app_sessions GROUP BY email", seen="t")
    for table in ("files", "issues"):
        add(f"SELECT account AS email, COUNT(*) AS n, MAX(created_at) AS t FROM {table} WHERE account<>'' "
            "GROUP BY account", seen="t", **{table: "n"})
    return users


@app.route("/users")
@admin_only
def users_page():
    email = request.args.get("email", "").strip().lower()[:254]
    if EMAIL_RE.fullmatch(email):
        return redirect(url_for("user_page", email=email))
    if email:
        flash("That is not a valid e-mail address.")
    import_issues()
    limits = {}
    for r in db().execute("SELECT l.email, l.last_day, a.name FROM app_limits l JOIN apps a ON a.id=l.app_id WHERE l.last_day<>'' "
                          "ORDER BY l.last_day").fetchall():
        limits.setdefault(r["email"], []).append(r)
    return render_template("users.html", limits=limits, today=today(),
                           users=sorted(known_users().values(), key=lambda u: (-u["seen"], u["email"])))


@app.route("/users/<path:email>")
@admin_only
def user_page(email):
    """Everything App Hub holds about one user. Any address opens, so it can be blocked in advance."""
    email = email.strip().lower()
    if not EMAIL_RE.fullmatch(email):
        abort(404)
    import_issues()
    u = known_users().get(email)
    known = u is not None
    u = u or dict(email=email, files=0, issues=0, seen=0, created=0, blocked=0)
    con = db()
    files = con.execute("SELECT f.*, a.slug, a.name AS app_name FROM files f JOIN apps a ON a.id=f.app_id "
                        "WHERE f.account=? ORDER BY f.created_at DESC LIMIT 500", (email,)).fetchall()
    size = con.execute("SELECT COALESCE(SUM(size),0) FROM files WHERE account=?", (email,)).fetchone()[0]
    apps = []
    for a in con.execute("SELECT * FROM apps ORDER BY LOWER(name)").fetchall():
        token = con.execute("SELECT 1 FROM user_tokens WHERE app_id=? AND email=?", (a["id"], email)).fetchone()
        sessions = con.execute("SELECT COUNT(*) FROM app_sessions WHERE app_id=? AND email=? AND expires_at>?",
                               (a["id"], email, now())).fetchone()[0]
        apps.append(dict(a, **tv_info(a, email), token=bool(token), sessions=sessions, member=bool(member(a["id"], email)),
                         blocked=blocked(a["id"], email), refused=refusal(a, email), until=last_day(a["id"], email)))
    devices = con.execute("SELECT device, MAX(device_name) AS name, MAX(created_at) AS seen FROM ("
                          "SELECT device, device_name, created_at FROM files WHERE account=? AND device<>'' UNION ALL "
                          "SELECT device, device_name, created_at FROM issues WHERE account=? AND device<>'') d "
                          "GROUP BY device ORDER BY seen DESC", (email, email)).fetchall()
    activity = con.execute("SELECT l.*, a.name AS app_name FROM log l LEFT JOIN apps a ON a.id=l.app_id "
                           "WHERE l.actor IN (?,?) OR l.details=? ORDER BY l.ts DESC LIMIT 50",
                           ("user:" + email, "app user:" + email, email)).fetchall()
    return render_template("user.html", u=u, known=known, today=today(), files=files, size=int(size), apps=apps, devices=devices,
                           issues=issue_rows("i.account=?", [email]), activity=activity)


@app.route("/a/<slug>/suspend", methods=["POST"])
@admin_only
def app_suspend(slug):
    """Suspends the app at one of the LEVELS, or ("none") starts it again. Nothing is deleted."""
    a = get_app(slug)
    levels = {"none": 0, **{l[0]: n for n, l in LEVELS.items()}}
    if request.form.get("level") not in levels:
        abort(400, "Choose how far to suspend the app.")
    level = levels[request.form["level"]]
    db().execute("UPDATE apps SET suspended=? WHERE id=?", (level, a["id"]))
    if level == FULL:
        db().execute("DELETE FROM app_sessions WHERE app_id=?", (a["id"],))
    log(a["id"], "App suspended" if level else "App resumed", LEVELS[level][1] if level else "")
    db().commit()
    if not level:
        flash(f"{a['name']} is running again.")
    return redirect(url_for("app_page", slug=slug))


@app.route("/a/<slug>/user", methods=["POST"])
@admin_only
def user_access(slug):
    """Blocks or unblocks one address in one app, sets or lifts its time limit, ends its sign-ins, or sets
    how many TVs it may use and whether they must prove that the app is genuine."""
    a = get_app(slug)
    email, action = request.form.get("email", "").strip().lower(), request.form.get("action")
    if len(email) > 254 or not EMAIL_RE.fullmatch(email):
        abort(400, "That is not a valid e-mail address.")
    con, args = db(), (a["id"], email)
    if action == "limit":
        try:
            until = read_day(request.form.get("until"))
        except RuleError as e:
            flash(str(e))
            return redirect(url_for("user_page", email=email))
        con.execute("INSERT INTO app_limits(app_id,email,last_day) VALUES(?,?,?) "
                    "ON CONFLICT(app_id,email) DO UPDATE SET last_day=excluded.last_day", args + (until,))
        done, message = f"User access set until {until}", (
            f"{email} can use {a['name']} until {until}." if until >= today() else
            f"{email} has no access to {a['name']} now: {until} has passed.")
    elif action == "nolimit":
        # Kept as an entry without a date: a deleted one would start the default period again.
        con.execute("INSERT INTO app_limits(app_id,email,last_day) VALUES(?,?,'') "
                    "ON CONFLICT(app_id,email) DO UPDATE SET last_day=''", args)
        done, message = "User access has no time limit", f"{email} has no time limit in {a['name']}."
    elif action == "block":
        # Sessions stay: the app must hear "not_allowed", not "signed_out", and unblocking restores them.
        con.execute("INSERT INTO app_blocks(app_id,email,created_at) VALUES(?,?,?) ON CONFLICT(app_id,email) DO NOTHING",
                    args + (now(),))
        done, message = "User blocked", f"{email} is blocked in {a['name']}."
    elif action == "unblock":
        con.execute("DELETE FROM app_blocks WHERE app_id=? AND email=?", args)
        done, message = "User unblocked", f"{email} is no longer blocked in {a['name']}."
    elif action == "signout":
        con.execute("DELETE FROM app_sessions WHERE app_id=? AND email=?", args)
        con.execute("UPDATE app_members SET signed_out=? WHERE app_id=? AND email=?", (now(),) + args)
        con.execute("UPDATE users SET signed_out=? WHERE email=?", (now(), email))  # App Hub's web pages
        done, message = "User signed out everywhere", f"{email} is signed out of {a['name']} everywhere."
    elif action == "tvout":
        tv = con.execute("SELECT * FROM app_sessions WHERE app_id=? AND email=? AND token_hash=?",
                         args + (request.form.get("tv", ""),)).fetchone()
        if not tv:
            abort(404)
        con.execute("DELETE FROM app_sessions WHERE token_hash=?", (tv["token_hash"],))
        done, message = f"TV signed out: {tv['device_name'] or 'unknown'}", f"{tv['device_name'] or 'The TV'} is signed out."
    elif action == "tvlimit":
        text = request.form.get("tvs", "").strip()
        if text and not re.fullmatch(r"[0-9]{1,3}", text):
            abort(400, "Enter a number of TVs, or nothing for the app's own limit.")
        con.execute("INSERT INTO app_people(app_id,email,tv_limit) VALUES(?,?,?) ON CONFLICT(app_id,email) "
                    "DO UPDATE SET tv_limit=excluded.tv_limit", args + (int(text) if text else None,))
        said = "the app's limit" if not text else "no limit" if int(text) == 0 else text
        done, message = f"TVs allowed: {said}", f"TVs allowed for {email}: {said}. It counts from the next sign-in."
    elif action in ("attestfree", "attestneeded"):
        free = int(action == "attestfree")
        con.execute("INSERT INTO app_people(app_id,email,attest_free) VALUES(?,?,?) ON CONFLICT(app_id,email) "
                    "DO UPDATE SET attest_free=excluded.attest_free", args + (free,))
        done = message = "No app check needed" if free else "App check needed again"
    else:
        abort(400, "Unknown action.")
    log(a["id"], done, email)
    con.commit()
    flash(message)
    return redirect(safe_next(request.form.get("next"), url_for("user_page", email=email)))


def read_rules(form, existing=None):
    def num(k, lo, hi, cast=float):
        try:
            return max(lo, min(hi, cast(form.get(k, lo))))
        except ValueError:
            return lo
    access = form.get("page_access", "admin")
    if access not in ("admin", "password", "public", "users", "listed"):
        access = "admin"
    color = form.get("color", "#2f6690")
    if not re.fullmatch(r"#[0-9a-fA-F]{6}", color):
        color = "#2f6690"
    cats = ",".join(dict.fromkeys(re.sub(r"[^a-z0-9_-]", "", c) for c in split_list(form.get("categories"))
                                  if re.sub(r"[^a-z0-9_-]", "", c))) or DEFAULT_CATEGORIES
    exts = ",".join(dict.fromkeys(re.sub(r"[^a-z0-9]", "", e) for e in split_list(form.get("allowed_ext"))
                                  if re.sub(r"[^a-z0-9]", "", e)))
    r = dict(name=form.get("name", "").strip()[:80] or "Untitled", description=form.get("description", "").strip()[:300],
             color=color, categories=cats, allowed_ext=exts,
             max_file_mb=num("max_file_mb", 0.1, GLOBAL_MAX_MB), quota_mb=num("quota_mb", 1, ACCOUNT_QUOTA_MB),
             retention_days=num("retention_days", 0, 36500, int), keep_versions=num("keep_versions", 0, 100000, int),
             page_access=access, page_upload=1 if form.get("page_upload") else 0,
             page_delete=1 if form.get("page_delete") else 0, allow_share=1 if form.get("allow_share") else 0)
    r.update(keyless_rules(form, cats.split(",")))
    r.update(page_show=",".join(pick_categories(form.get("page_show"), cats.split(","))),
             page_own=1 if form.get("page_own") else 0, page_who=1 if form.get("page_who") else 0,
             default_days=num("default_days", 0, 36500, int), tv_limit=num("tv_limit", 0, 1000, int))
    domains = list(dict.fromkeys(d.lstrip("@") for d in split_list(form.get("allowed_domains"))))
    bad = [d for d in domains if not re.fullmatch(r"([a-z0-9-]+\.)+[a-z0-9-]{2,}", d)]
    if bad:
        raise RuleError(f"Not an e-mail domain: {', '.join(bad)}. Write it like example.com.")
    r["allowed_domains"] = ",".join(domains)
    pw = form.get("page_pw", "")
    if pw:
        if len(pw) < 6:
            raise RuleError("Page password must be at least 6 characters.")
        r["page_pw_hash"] = generate_password_hash(pw)
    elif access == "password" and not (existing and existing["page_pw_hash"]):
        raise RuleError("Set a page password, or choose a different page access.")
    return r


def pick_categories(text, cats):
    """The categories named in [text], which must all be among [cats]."""
    names = list(dict.fromkeys(split_list(text)))
    unknown = [c for c in names if c not in cats]
    if unknown:
        raise RuleError(f"These are categories this app does not have: {', '.join(unknown)}.")
    return names


def keyless_rules(form, cats):
    """The keyless rules: what an app's users may do without an API key."""
    def pick(field):
        return pick_categories(form.get(field), cats)
    read, write = pick("public_read"), pick("public_write")
    user = pick("user_category")
    if len(user) > 1:
        raise RuleError("Choose one category for users' own files.")
    user = user[0] if user else ""
    both = [c for c in read if c in write]
    if both:
        raise RuleError(f"Anyone could both send and read '{both[0]}', so a stranger could publish a fake file to all "
                        "your users. Choose one of the two for each category.")
    signin = 1 if form.get("public_signin") else 0
    if user and not signin:
        raise RuleError("Users' own files need keyless sign-in: turn it on, or clear the category.")
    if user and user in read + write:
        raise RuleError(f"'{user}' holds users' own files, so it cannot also be readable or writable by anyone.")
    signed = pick("signed_read")
    clash = [c for c in signed if c in read + write + [user]]
    if clash:
        raise RuleError(f"'{clash[0]}' is for signed-in accounts only, so it cannot also be readable or writable by anyone "
                        "or hold users' own files.")
    if signed and not signin:
        raise RuleError("Categories for signed-in accounts need keyless sign-in: turn it on, or clear them.")
    return dict(public_read=",".join(read), public_write=",".join(write), public_signin=signin, user_category=user,
                signed_read=",".join(signed), **attest_rules(form))


def attest_rules(form):
    """Whether the app must prove that it is genuine, and what genuine means."""
    mode = ATTEST_MODES.index(form["attest"]) if form.get("attest") in ATTEST_MODES else ATTEST_OFF
    package = form.get("attest_package", "").strip()
    cert = re.sub(r"[\s:]", "", form.get("attest_cert", "")).lower()
    if package and not re.fullmatch(r"[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)+", package):
        raise RuleError("The package name looks like com.example.app.")
    if cert and not re.fullmatch(r"[0-9a-f]{64}", cert):
        raise RuleError("The signing certificate is its SHA-256 fingerprint: 64 hexadecimal digits.")
    if mode and not (package and cert):
        raise RuleError("Checking the app needs its package name and signing certificate.")
    return dict(attest=mode, attest_package=package, attest_cert=cert)


@app.route("/apps/new", methods=["GET", "POST"])
@admin_only
def app_new():
    if request.method == "POST":
        slug = request.form.get("slug", "").strip().lower()
        try:
            if not re.fullmatch(r"[a-z0-9][a-z0-9-]{1,39}", slug):
                raise RuleError("Short id: 2-40 lowercase letters, digits or dashes.")
            if db().execute("SELECT 1 FROM apps WHERE slug=?", (slug,)).fetchone():
                raise RuleError("That short id is already used.")
            r = read_rules(request.form)
        except RuleError as e:
            flash(str(e))
            return render_template("app_form.html", a=None, default_cats=DEFAULT_CATEGORIES, gmax=GLOBAL_MAX_MB)
        r.update(slug=slug, created_at=now())
        db().execute(f"INSERT INTO apps({','.join(r)}) VALUES({','.join('?' * len(r))})", list(r.values()))
        aid = db().execute("SELECT id FROM apps WHERE slug=?", (slug,)).fetchone()[0]
        log(aid, "App created", r["name"])
        db().commit()
        return redirect(url_for("app_page", slug=slug))
    return render_template("app_form.html", a=None, default_cats=DEFAULT_CATEGORIES, gmax=GLOBAL_MAX_MB)


@app.route("/a/<slug>/rules", methods=["GET", "POST"])
@admin_only
def app_edit(slug):
    a = get_app(slug)
    if request.method == "POST":
        try:
            r = read_rules(request.form, a)
        except RuleError as e:
            flash(str(e))
            return redirect(url_for("app_edit", slug=slug))
        changes = [k for k, v in r.items() if k != "page_pw_hash" and str(a[k]) != str(v)]
        if "page_pw_hash" in r:
            changes.append("page password")
        db().execute(f"UPDATE apps SET {','.join(k + '=?' for k in r)} WHERE id=?", list(r.values()) + [a["id"]])
        if r["default_days"] and not a["default_days"]:
            keep_without_period(a)
        log(a["id"], "Rules changed", ", ".join(changes) or "no changes")
        db().commit()
        enforce_retention(db().execute("SELECT * FROM apps WHERE id=?", (a["id"],)).fetchone())
        flash("Rules saved.")
        return redirect(url_for("app_page", slug=slug))
    return render_template("app_form.html", a=a, acc=a["color"], gmax=GLOBAL_MAX_MB)


@app.route("/a/<slug>/delete", methods=["POST"])
@admin_only
def app_delete(slug):
    a = get_app(slug)
    if request.form.get("confirm", "").strip() != slug:
        flash("Type the app's short id to confirm deleting it.")
        return redirect(url_for("app_edit", slug=slug))
    ids = [r[0] for r in db().execute("SELECT id FROM files WHERE app_id=?", (a["id"],)).fetchall()]
    for fid in ids:
        db().execute("DELETE FROM shares WHERE file_id=?", (fid,))
    for t in ("files", "keys", "log", "app_members", "app_blocks", "app_limits", "issues", "user_tokens", "app_sessions",
              "user_codes", "app_people", "phone_signins"):
        db().execute(f"DELETE FROM {t} WHERE app_id=?", (a["id"],))
    db().execute("DELETE FROM apps WHERE id=?", (a["id"],))
    db().commit()
    remove_app_files(a["id"])
    flash(f"App '{a['name']}' deleted.")
    return redirect(url_for("dashboard"))


def keys_page(a, new_key=None):
    keys = db().execute("SELECT * FROM keys WHERE app_id=? ORDER BY revoked, created_at DESC", (a["id"],)).fetchall()
    return render_template("keys.html", a=a, keys=keys, new_key=new_key, acc=a["color"], today=today(), soon=day_after(14))


def key_limits(form, a):
    """What a key is limited to, from its form: categories, users' own files, and a last day."""
    return dict(categories=",".join(pick_categories(form.get("categories"), categories(a))),
                own_files=1 if form.get("own_files") else 0,
                last_day=read_day(form["last_day"]) if form.get("last_day", "").strip() else "")


def add_key(a, **columns):
    """Creates a key and returns it. Only its hash is kept."""
    raw = "ah_" + secrets.token_urlsafe(32)
    columns.update(app_id=a["id"], prefix=raw[:10], hash=hashlib.sha256(raw.encode()).hexdigest(), created_at=now())
    db().execute(f"INSERT INTO keys({','.join(columns)}) VALUES({','.join('?' * len(columns))})", list(columns.values()))
    return raw


def key_limits_text(k):
    return (f", only {k['categories']}" if k["categories"] else "") + (", users' own files" if k["own_files"] else "") \
        + (f", until {k['last_day']}" if k["last_day"] else "")


def live_key(a, kid):
    k = db().execute("SELECT * FROM keys WHERE id=? AND app_id=? AND revoked=0", (kid, a["id"])).fetchone()
    return k or abort(404)


@app.route("/a/<slug>/keys", methods=["GET", "POST"])
@admin_only
def app_keys(slug):
    a = get_app(slug)
    new_key = None
    if request.method == "POST":
        f = request.form
        perms = {p: 1 if f.get("can_" + p) else 0 for p in ("read", "write", "delete")}
        try:
            if not any(perms.values()):
                raise RuleError("Give the key at least one permission.")
            limits = key_limits(f, a)
        except RuleError as e:
            flash(str(e))
        else:
            name = f.get("name", "").strip()[:80] or "key"
            new_key = add_key(a, name=name, when_suspended=1 if f.get("when_suspended") else 0, **limits,
                              **{"can_" + p: v for p, v in perms.items()})
            log(a["id"], "API key created", f"{name}: " + ", ".join(p for p, v in perms.items() if v)
                + (", works while suspended" if f.get("when_suspended") else "") + key_limits_text(limits))
            db().commit()
    return keys_page(a, new_key)


@app.route("/a/<slug>/keys/<int:kid>/edit", methods=["POST"])
@admin_only
def key_edit(slug, kid):
    """Changes what a key is limited to, and its last day."""
    a = get_app(slug)
    k = live_key(a, kid)
    try:
        limits = key_limits(request.form, a)
    except RuleError as e:
        flash(str(e))
    else:
        db().execute("UPDATE keys SET categories=?, own_files=?, last_day=? WHERE id=?", list(limits.values()) + [kid])
        log(a["id"], "API key limits changed", k["name"] + (key_limits_text(limits) or ", no limits"))
        db().commit()
        flash(f"Saved the limits of {k['name']}.")
    return redirect(url_for("app_keys", slug=slug))


@app.route("/a/<slug>/keys/<int:kid>/replace", methods=["POST"])
@admin_only
def key_replace(slug, kid):
    """A new key with the same permissions. The old one stops now, or works for 7 more days."""
    a = get_app(slug)
    k = live_key(a, kid)
    if request.form.get("old") not in ("now", "week"):
        abort(400, "Choose when the old key stops.")
    new_key = add_key(a, **{c: k[c] for c in ("name", "can_read", "can_write", "can_delete", "when_suspended",
                                             "categories", "own_files")})
    if request.form["old"] == "now":
        db().execute("UPDATE keys SET revoked=1 WHERE id=?", (kid,))
    else:
        db().execute("UPDATE keys SET last_day=? WHERE id=?", (min(k["last_day"] or "9999", day_after(7)), kid))
    log(a["id"], "API key replaced", k["name"] + (", old one stopped" if request.form["old"] == "now" else
                                                  ", old one works 7 more days"))
    db().commit()
    return keys_page(a, new_key)


@app.route("/a/<slug>/keys/<int:kid>/when-suspended", methods=["POST"])
@admin_only
def key_when_suspended(slug, kid):
    """Lets one key work while the app is suspended, or not."""
    a = get_app(slug)
    on = 1 if request.form.get("on") == "1" else 0
    k = db().execute("SELECT * FROM keys WHERE id=? AND app_id=? AND revoked=0", (kid, a["id"])).fetchone()
    if k:
        db().execute("UPDATE keys SET when_suspended=? WHERE id=?", (on, kid))
        log(a["id"], "API key works while suspended" if on else "API key stops while suspended", k["name"])
        db().commit()
    return redirect(url_for("app_keys", slug=slug))


@app.route("/a/<slug>/keys/<int:kid>/revoke", methods=["POST"])
@admin_only
def key_revoke(slug, kid):
    a = get_app(slug)
    k = db().execute("SELECT * FROM keys WHERE id=? AND app_id=?", (kid, a["id"])).fetchone()
    if k:
        db().execute("UPDATE keys SET revoked=1 WHERE id=?", (kid,))
        log(a["id"], "API key revoked", k["name"])
        db().commit()
    return redirect(url_for("app_keys", slug=slug))


@app.route("/a/<slug>/activity")
@admin_only
def app_log(slug):
    a = get_app(slug)
    rows = db().execute("SELECT * FROM log WHERE app_id=? ORDER BY ts DESC LIMIT 300", (a["id"],)).fetchall()
    return render_template("log.html", a=a, rows=rows, acc=a["color"])


# ---------------------------------------------------------------- app page (admin + per-app access)
def not_suspended(a):
    """Stops a web request of anyone but the admin while the app is suspended."""
    if closed(a) and not session.get("admin"):
        abort(503, suspended_text(a))


def need_view(a):
    not_suspended(a)
    acc = page_access(a)
    if acc["view"]:
        if not acc["admin"] and a["page_access"] in ("users", "listed"):
            start_period(a, viewer_email(a))
        return acc
    if not setting("admin_hash"):
        abort(redirect(url_for("setup")))
    if a["page_access"] == "password":
        abort(redirect(url_for("app_page_login", slug=a["slug"])))
    if a["page_access"] == "users":
        if session.get("user"):
            abort(403, refusal(a, session["user"]["email"]))
        abort(redirect(url_for("user_login", next=request.path)))
    if a["page_access"] == "listed":
        if session.get("user"):
            abort(403, refusal(a, session["user"]["email"]))
        abort(redirect(url_for("app_page_login", slug=a["slug"])))
    abort(redirect(url_for("login", next=request.path)))


@app.route("/a/<slug>")
def app_page(slug):
    a = get_app(slug)
    acc = need_view(a)
    enforce_retention(a)
    cat, q = request.args.get("cat", ""), request.args.get("q", "").strip()
    seen, seen_args = visible_sql(a)
    sql, args = f"SELECT * FROM files WHERE app_id=? AND {seen}", [a["id"]] + seen_args
    acc.update(who=acc["admin"] or bool(a["page_who"]),
               leave=has_page_password(a) if a["page_access"] == "password" else bool(password_person(a)))
    if cat:
        sql, args = sql + " AND category=?", args + [cat]
    if q:
        sql += " AND (filename LIKE ? OR note LIKE ? OR version LIKE ? OR id=?)"
        args += [f"%{q}%"] * 3 + [q]
    files = db().execute(sql + " ORDER BY created_at DESC LIMIT 500", args).fetchall()
    shares = {}
    if acc["admin"]:
        for s in db().execute("SELECT s.* FROM shares s JOIN files f ON f.id=s.file_id WHERE f.app_id=? "
                              "ORDER BY s.created_at DESC", (a["id"],)):
            shares.setdefault(s["file_id"], []).append(s)
    _, used = app_usage(a["id"])
    nkeys = db().execute("SELECT COUNT(*) FROM keys WHERE app_id=? AND revoked=0", (a["id"],)).fetchone()[0]
    return render_template("app_page.html", a=a, acc_=acc, acc=a["color"], files=files, shares=shares, cats=categories(a),
                           shown=categories(a) if acc["admin"] or a["page_own"] else split_list(a["page_show"]),
                           exts=split_list(a["allowed_ext"]), cat=cat, q=q, used=used, nkeys=nkeys, base=base_url(),
                           pct=min(100, used / (a["quota_mb"] * 1024 * 1024) * 100))


@app.route("/a/<slug>/login", methods=["GET", "POST"])
def app_page_login(slug):
    a = get_app(slug)
    not_suspended(a)
    if a["page_access"] == "listed":
        return listed_login(a)
    if a["page_access"] != "password":
        return redirect(url_for("app_page", slug=slug))
    if request.method == "POST":
        bad = guess(f"page:{a['id']}", lambda: a["page_pw_hash"] and
                    check_password_hash(a["page_pw_hash"], request.form.get("pw", "")))
        if bad is None:
            forget_guesses(f"page:{a['id']}")
            session["apps"] = {**page_passes(), str(a["id"]): stamp("page", a["id"], a["page_pw_hash"])}
            return redirect(url_for("app_page", slug=slug))
        flash(bad or "Wrong password.")
    return render_template("login.html", heading=a["name"], sub="Enter this app's page password.", acc=a["color"])


def listed_login(a):
    """Sign-in page of an app open to listed people: e-mail + the password the admin set."""
    email = request.form.get("email", "").strip().lower()[:254]
    if request.method == "POST":
        try:
            check_member_password(a, email, request.form.get("pw", ""))
            if refusal(a, email):
                raise RuleError(refusal(a, email), "not_allowed")
        except RuleError as e:
            flash(str(e))
        else:
            members = dict(session.get("members", {}))
            members[str(a["id"])] = [email, member_stamp(a, member(a["id"], email))]
            session["members"] = members
            log(a["id"], "Signed in with a password", email, actor="member:" + email)
            db().commit()
            return redirect(url_for("app_page", slug=a["slug"]))
    return render_template("member_login.html", a=a, email=email, acc=a["color"],
                           code_url=url_for("user_login", next=url_for("app_page", slug=a["slug"])))


@app.route("/a/<slug>/leave", methods=["POST"])
def app_page_logout(slug):
    a = get_app(slug)
    session["apps"] = {k: v for k, v in page_passes().items() if k != str(a["id"])}
    session["members"] = {k: v for k, v in session.get("members", {}).items() if k != str(a["id"])}
    return redirect(url_for("app_page_login", slug=slug))


@app.route("/a/<slug>/people", methods=["GET", "POST"])
@admin_only
def app_people(slug):
    """The People list: who may open a 'listed people' app, and their passwords."""
    a = get_app(slug)
    if request.method == "POST":
        f, action = request.form, request.form.get("action", "")
        email = f.get("email", "").strip().lower()[:254]
        pw = f.get("pw", "")
        try:
            if action == "add":
                emails = [e.strip().lower()[:254] for e in re.split(r"[\s,;]+", f.get("emails", "")) if e.strip()]
                bad = [e for e in emails if not EMAIL_RE.fullmatch(e)]
                if not emails or bad:
                    raise RuleError("Not e-mail addresses: " + ", ".join(bad) if bad else "Enter at least one e-mail address.")
                if pw and len(emails) != 1:
                    raise RuleError("A password can only be set when adding one person.")
                if pw and len(pw) < MEMBER_PW_MIN:
                    raise RuleError(f"Passwords need at least {MEMBER_PW_MIN} characters.")
                for e in emails:
                    db().execute("INSERT INTO app_members(app_id,email,pw_hash,created_at) VALUES(?,?,?,?) "
                                 "ON CONFLICT(app_id,email) DO NOTHING",
                                 (a["id"], e, generate_password_hash(pw) if pw else "", now()))
                log(a["id"], "People added", ", ".join(emails) + (" (with a password)" if pw else ""))
                flash(f"Added {len(emails)} {'person' if len(emails) == 1 else 'people'}.")
            elif not member(a["id"], email):
                raise RuleError(f"{email} is not on the list.")
            elif action == "password":
                if len(pw) < MEMBER_PW_MIN:
                    raise RuleError(f"Passwords need at least {MEMBER_PW_MIN} characters.")
                db().execute("UPDATE app_members SET pw_hash=?, failed=0, locked_until=0 WHERE app_id=? AND email=?",
                             (generate_password_hash(pw), a["id"], email))
                log(a["id"], "Password set", email)
                flash(f"Password set for {email}.")
            elif action == "nopassword":
                db().execute("UPDATE app_members SET pw_hash='' WHERE app_id=? AND email=?", (a["id"], email))
                log(a["id"], "Password removed", email)
                flash(f"{email} now signs in with an e-mail code only.")
            elif action == "unlock":
                db().execute("UPDATE app_members SET failed=0, locked_until=0 WHERE app_id=? AND email=?",
                             (a["id"], email))
                log(a["id"], "Person unlocked", email)
                flash(f"{email} can try a password again.")
            elif action == "remove":
                db().execute("DELETE FROM app_members WHERE app_id=? AND email=?", (a["id"], email))
                log(a["id"], "Person removed", email)
                flash(f"{email} was removed.")
            db().commit()
        except RuleError as e:
            flash(str(e))
        return redirect(url_for("app_people", slug=slug))
    people = [dict(m, **tv_info(a, m["email"])) for m in
              db().execute("SELECT * FROM app_members WHERE app_id=? ORDER BY email", (a["id"],)).fetchall()]
    return render_template("people.html", a=a, people=people, acc=a["color"], now=now(), pw_min=MEMBER_PW_MIN)


def page_file(a, fid):
    seen, args = visible_sql(a)
    f = db().execute(f"SELECT * FROM files WHERE id=? AND app_id=? AND {seen}", [fid, a["id"]] + args).fetchone()
    return f or abort(404)


@app.route("/a/<slug>/upload", methods=["POST"])
def page_upload(slug):
    a = get_app(slug)
    if not need_view(a)["upload"]:
        abort(403)
    try:
        f = store_upload(a, request.files.get("file"), request.form.get("category"),
                         request.form.get("note", ""), request.form.get("version", ""))
        flash(f"Uploaded {f['filename']}.")
    except RuleError as e:
        flash(str(e))
    return redirect(url_for("app_page", slug=slug))


@app.route("/a/<slug>/f/<fid>")
def page_download(slug, fid):
    a = get_app(slug)
    need_view(a)
    return send_stored(page_file(a, fid))


@app.route("/a/<slug>/f/<fid>/view")
def page_view(slug, fid):
    a = get_app(slug)
    need_view(a)
    f = page_file(a, fid)
    if not can_preview(f):
        abort(415, f"Only JSON files up to {human(VIEW_MAX)} can be viewed here. Download the file instead.")
    text, formatted = pretty_json(read_stored(f))
    return render_template("view.html", a=a, f=f, acc=a["color"], text=text, formatted=formatted)


@app.route("/a/<slug>/f/<fid>/delete", methods=["POST"])
def page_delete(slug, fid):
    a = get_app(slug)
    if not need_view(a)["delete"]:
        abort(403)
    remove_file_row(page_file(a, fid), "deleted from page")
    db().commit()
    flash("File deleted.")
    return redirect(url_for("app_page", slug=slug))


@app.route("/a/<slug>/f/<fid>/share", methods=["POST"])
@admin_only
def share_create(slug, fid):
    a = get_app(slug)
    if not a["allow_share"]:
        abort(403, "Share links are turned off for this app.")
    f = page_file(a, fid)
    try:
        days, mx = int(request.form.get("days", 7)), int(request.form.get("max", 0))
    except ValueError:
        days, mx = 7, 0
    create_share(f, days, mx)
    flash("Share link created - copy it from the file's row.")
    return redirect(url_for("app_page", slug=slug))


@app.route("/a/<slug>/share/<token>/revoke", methods=["POST"])
@admin_only
def share_revoke(slug, token):
    a = get_app(slug)
    s = db().execute("SELECT s.*, f.filename FROM shares s JOIN files f ON f.id=s.file_id "
                     "WHERE s.token=? AND f.app_id=?", (token, a["id"])).fetchone()
    if s:
        db().execute("UPDATE shares SET revoked=1 WHERE token=?", (token,))
        log(a["id"], "Share link revoked", s["filename"])
        db().commit()
    return redirect(url_for("app_page", slug=slug))


# ---------------------------------------------------------------- public share links
def load_share(token):
    s = db().execute("SELECT * FROM shares WHERE token=?", (token,)).fetchone()
    if not s:
        abort(404)
    f = db().execute("SELECT * FROM files WHERE id=?", (s["file_id"],)).fetchone()
    a = db().execute("SELECT * FROM apps WHERE id=?", (f["app_id"],)).fetchone() if f else None
    state = share_state(s) if f and a and a["allow_share"] and not closed(a) else "turned off"
    return s, f, a, state


@app.route("/s/<token>")
def share_page(token):
    s, f, a, state = load_share(token)
    if state != "active":
        return render_template("share.html", f=None, state=state), 410
    return render_template("share.html", s=s, f=f, appname=a["name"], acc=a["color"])


@app.route("/s/<token>/download")
def share_download(token):
    s, f, a, state = load_share(token)
    if state != "active":
        abort(410, f"This share link is {state}.")
    db().execute("UPDATE shares SET downloads=downloads+1 WHERE token=?", (token,))
    log(a["id"], "Downloaded via share link", f["filename"], actor="share link")
    return send_stored(f)


# ---------------------------------------------------------------- JSON API
@app.route("/api/v1/ping")
@api("read")
def api_ping():
    k = g.api_key
    return jsonify(ok=True, key=k["name"], permissions=[p for p in ("read", "write", "delete") if k["can_" + p]],
                   categories=[c for c in categories(g.app_row) if key_may(c)], expires=k["last_day"] or None,
                   rules=rules_json(g.app_row))


def api_query(category=None, q=None, limit=50, shared_only=False):
    sql, args = "SELECT * FROM files WHERE app_id=?", [g.app_row["id"]]
    key = g.get("api_key")
    if shared_only or (key and not key["own_files"]):
        sql += " AND COALESCE(owner,'')=''"
    allowed = split_list(key["categories"]) if key else []
    if allowed:
        sql, args = sql + f" AND category IN ({','.join('?' * len(allowed))})", args + allowed
    if category:
        sql, args = sql + " AND category=?", args + [category.lower()]
    if q:
        sql += " AND (filename LIKE ? OR note LIKE ? OR version LIKE ?)"
        args += [f"%{q}%"] * 3
    return db().execute(sql + " ORDER BY created_at DESC LIMIT ?", args + [limit]).fetchall()


@app.route("/api/v1/files", methods=["GET"])
@api("read")
def api_list():
    enforce_retention(g.app_row)
    try:
        limit = max(1, min(500, int(request.args.get("limit", 50))))
    except ValueError:
        limit = 50
    rows = api_query(request.args.get("category"), request.args.get("q"), limit)
    return jsonify(ok=True, count=len(rows), files=[file_json(f) for f in rows])


@app.route("/api/v1/latest")
@api("read")
def api_latest():
    rows = api_query(request.args.get("category"), None, 1)
    if not rows:
        return api_error("No files found.", 404)
    return jsonify(ok=True, file=file_json(rows[0]))


def api_file(fid):
    f = db().execute("SELECT * FROM files WHERE id=? AND app_id=?", (fid, g.app_row["id"])).fetchone()
    if not f or not key_may(f["category"], f["owner"]):
        abort(api_error("File not found.", 404))
    return f


@app.route("/api/v1/files/<fid>", methods=["GET"])
@api("read")
def api_get(fid):
    return jsonify(ok=True, file=file_json(api_file(fid)))


@app.route("/api/v1/files/<fid>/download")
@api("read")
def api_download(fid):
    f = api_file(fid)
    log(f["app_id"], "Downloaded via API", f["filename"])
    return send_stored(f)


@app.route("/api/v1/files", methods=["POST"])
@api("write")
def api_upload():
    try:
        f = store_upload(g.app_row, request.files.get("file"), request.form.get("category"),
                         request.form.get("note", ""), request.form.get("version", ""))
    except RuleError as e:
        return api_error(str(e), 403 if e.reason == "key_category" else 400)
    return jsonify(ok=True, file=file_json(f)), 201


@app.route("/api/v1/json", methods=["POST"])
@api("write")
def api_upload_json():
    raw = request.get_data(cache=False)
    try:
        json.loads(raw or b"null")
    except (ValueError, RecursionError):
        return api_error("Body is not valid JSON.", 400)
    from werkzeug.datastructures import FileStorage
    name = request.args.get("name") or f"data-{datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')}.json"
    if not name.lower().endswith(".json"):
        name += ".json"
    fs = FileStorage(stream=io.BytesIO(raw), filename=name, content_type="application/json")
    cat = request.args.get("category") or ("json" if "json" in categories(g.app_row) else None)
    try:
        f = store_upload(g.app_row, fs, cat, request.args.get("note", ""), request.args.get("version", ""))
    except RuleError as e:
        return api_error(str(e), 403 if e.reason == "key_category" else 400)
    return jsonify(ok=True, file=file_json(f)), 201


@app.route("/api/v1/files/<fid>/share", methods=["POST"])
@api("write")
def api_share(fid):
    if not g.app_row["allow_share"]:
        return api_error("Share links are turned off for this app.", 403)
    f = api_file(fid)
    body = json_body()
    try:
        days, mx = int(body.get("days", 7)), int(body.get("max_downloads", 0))
    except (TypeError, ValueError, OverflowError):
        return api_error("days and max_downloads must be numbers.", 400)
    tok = create_share(f, days, mx)
    return jsonify(ok=True, url=url_for("share_page", token=tok, _external=True),
                   download_url=url_for("share_download", token=tok, _external=True)), 201


@app.route("/api/v1/files/<fid>", methods=["DELETE"])
@api("delete")
def api_delete(fid):
    remove_file_row(api_file(fid), "deleted via API")
    db().commit()
    return jsonify(ok=True)


@app.route("/api/v1/user/code", methods=["POST"])
@api("read")
def api_user_code():
    return user_code_reply()


def user_code_reply():
    """Sends a one-time code to an e-mail address. The code proves the address in the calls below."""
    email, bad = api_email()
    if bad:
        return bad
    try:
        send_code(email, "token", g.app_row["id"], pretend=g.unlisted)
    except RuleError as e:
        wait = getattr(e, "wait", 0)
        r = api_error(str(e), 429, reason=e.reason, **({"retry_after": wait} if wait else {}))
        if wait:
            r.headers["Retry-After"] = str(wait)
        return r
    except MailError as e:
        return api_error(str(e), 502, reason="mail_failed")
    return jsonify(ok=True, resend_seconds=CODE_RESEND)


def api_refused(email):
    """None, or the reply for an address that may not use this app (see refusal)."""
    why = refusal(g.app_row, email)
    return api_error(why, 403, reason="not_allowed") if why else None


def api_code(email, body, keep=False):
    """Checks the proof in [body] for [email]: the e-mailed "code" (used up, unless [keep]: then g.code_id
    is for use_code), or, for an app open to listed people, the "password" the admin set. None, or the
    error reply."""
    g.code_id = None
    if body.get("password"):
        if g.app_row["page_access"] != "listed":
            return api_error("Passwords only work for apps open to listed people. Use an e-mail code.", 400,
                             reason="passwords_off")
        try:
            check_member_password(g.app_row, email, str(body["password"]))
        except RuleError as e:
            wait = getattr(e, "wait", 0)
            r = api_error(str(e), 429 if wait else 400, reason=e.reason, **({"retry_after": wait} if wait else {}))
            if wait:
                r.headers["Retry-After"] = str(wait)
            return r
        return None
    try:
        code_id = verify_code(email, str(body.get("code") or ""), g.app_row["id"], keep)
        if g.unlisted:  # a code from before the person was taken off the list
            raise RuleError("Wrong code.", "wrong_code")
        if keep:
            g.code_id = code_id
    except RuleError as e:
        return api_error(str(e), 400, reason=e.reason)
    return None


def saved_token(email):
    return db().execute("SELECT * FROM user_tokens WHERE app_id=? AND email=?",
                        (g.app_row["id"], email)).fetchone()


def unreadable_tokens():
    return api_error("The saved tokens cannot be read any more (SECRET_KEY changed). Save them again.", 500,
                     reason="tokens_unreadable")


@app.route("/api/v1/user/check", methods=["POST"])
@api("read")
def api_user_check():
    """Checks a one-time code and nothing else: the plain sign-in check for an app's own server."""
    email, bad = api_email()
    if bad:
        return bad
    body = json_body()
    bad = api_code(email, body)
    if bad:
        return bad
    start_period(g.app_row, email)
    log(g.app_row["id"], "Checked a password" if body.get("password") else "Checked an e-mail code", email)
    return jsonify(ok=True, email=email, token_saved=saved_token(email) is not None)


@app.route("/api/v1/user/verify", methods=["POST"])
@api("read")
def api_user_verify():
    return user_verify_reply()


def read_public_key(value):
    """The TV key sent as base64 text, as bytes, or None."""
    try:
        key = base64.b64decode(value or "", validate=True)
        tv_key(key)
        return key
    except (ValueError, TypeError, UnsupportedAlgorithm):
        return None


def bad_public_key():
    return api_error("public_key must be the TV's public key, base64 in its X.509 form.", 400, reason="bad_public_key")


def bad_new_token(new_token):
    if new_token is not None and (not isinstance(new_token, str) or not new_token.strip()):
        return api_error("new_token must be the token text.", 400, reason="bad_token")
    return None


def user_verify_reply(with_session=False):
    """Checks a one-time code and returns that address's token, sealed for one TV's key.

    With "new_token" and no token saved yet, the token is saved first (registration), so the code
    that proves the address also creates its token. Two TVs registering at once get the same token.
    """
    email, bad = api_email()
    if bad:
        return bad
    body = json_body()
    new_token, public_key = body.get("new_token"), read_public_key(body.get("public_key"))
    bad = bad_new_token(new_token)
    if bad:
        return bad
    if public_key is None and (new_token is not None or body.get("public_key")):
        return bad_public_key()  # checked before the code, so a bad key does not use the code up
    bad = api_code(email, body, keep=True)
    if bad:
        return bad
    code_id = g.code_id
    return sign_in(email, public_key, new_token, lambda: code_id is None or use_code(code_id),
                   with_session=with_session, replace=body.get("replace") is True)


SIGN_IN_LOCK = threading.Lock()  # two TVs at once must not both take the last place; there is one web worker


def sign_in(email, public_key, new_token, use_up, with_session=False, replace=False):
    """The reply to someone who has proved to be [email]: their token, sealed for [public_key], and a
    session [with_session]. [use_up] spends the proof, once: False when it was spent already."""
    with SIGN_IN_LOCK:
        ending = []
        if with_session and public_key:
            limit, key_hash = tv_limit(g.app_row, email), hashlib.sha256(public_key).hexdigest()
            others = [t for t in tvs_of(g.app_row, email) if t["key_hash"] != key_hash]
            ending = others[:max(0, len(others) + 1 - limit)] if limit else []
            if ending and not replace:
                names = [t["device_name"] or "Unknown TV" for t in others]
                return api_error(f"This account is already signed in on {', '.join(names)}. Sign out there first.", 409,
                                 reason="tv_limit", tvs=names, limit=limit)
        if not use_up():
            return api_error("That code is not valid. Ask for a new one.", 400, reason="invalid_code")
        return release_token(email, public_key, new_token, with_session, ending)


def release_token(email, public_key, new_token, with_session, ending):
    row = saved_token(email)
    registered = False
    if not row and new_token is not None:
        db().execute("INSERT INTO user_tokens(app_id,email,token,updated_at) VALUES(?,?,?,?) "
                     "ON CONFLICT(app_id,email) DO NOTHING",
                     (g.app_row["id"], email, protect(new_token.strip()), now()))
        db().commit()
        row = saved_token(email)
        try:
            # False when another device registered this address first: its token is the one kept.
            registered = unprotect(row["token"]) == new_token.strip()
        except InvalidTag:
            return unreadable_tokens()
        if registered:
            remember_token_key()
            log(g.app_row["id"], "Registered an e-mail with a new token", email)
    if not row:
        return api_error(f"No token is saved for {email} yet. Save it with tools/hub.py token --email {email}.", 404,
                         reason="no_token", verified=True)
    if public_key is None:
        return bad_public_key()
    try:
        sealed = seal_for_tv(unprotect(row["token"]), public_key)
    except InvalidTag:
        return unreadable_tokens()
    start_period(g.app_row, email)
    log(g.app_row["id"], "Released a saved token", email, actor="app user" if g.get("client") else "api key")
    return jsonify(ok=True, sealed=sealed, key_name=token_key_name(public_key), registered=registered,
                   updated_at=datetime.fromtimestamp(row["updated_at"], timezone.utc).isoformat(),
                   **(new_session(email, public_key, ending) if with_session else {}))


@app.route("/api/v1/user/token", methods=["POST"])
@api("write")
def api_user_token():
    return user_token_reply()


def user_token_reply():
    """Saves (or, with a null token, removes) the token for an address. Needs a code sent to it."""
    email, bad = api_email()
    if bad:
        return bad
    body = json_body()
    value = body.get("token")
    if value is not None and (not isinstance(value, str) or not value.strip()):
        return api_error("token must be the token text, or null to remove it.", 400, reason="bad_token")
    if not str(body.get("code") or "").strip() and not body.get("password"):
        return api_error(f"Send the one-time code e-mailed to {email} (POST /api/v1/user/code) as \"code\".", 400,
                         reason="code_required")
    bad = api_code(email, body)
    if bad:
        return bad
    con = db()
    con.execute("DELETE FROM user_tokens WHERE app_id=? AND email=?", (g.app_row["id"], email))
    if value is None:
        for f in con.execute("SELECT * FROM files WHERE app_id=? AND owner=?", (g.app_row["id"], email)).fetchall():
            remove_file_row(f, "account removed")
        con.execute("UPDATE issues SET account='' WHERE app_id=? AND account=?", (g.app_row["id"], email))
        con.execute("DELETE FROM app_sessions WHERE app_id=? AND email=?", (g.app_row["id"], email))
        log(g.app_row["id"], "Removed a saved token", email)
        con.commit()
        return jsonify(ok=True, stored=False)
    t = now()
    con.execute("INSERT INTO user_tokens(app_id,email,token,updated_at) VALUES(?,?,?,?)",
                (g.app_row["id"], email, protect(value.strip()), t))
    log(g.app_row["id"], "Saved a token for e-mail", email)
    con.commit()
    remember_token_key()
    return jsonify(ok=True, stored=True, updated_at=datetime.fromtimestamp(t, timezone.utc).isoformat())


# ---------------------------------------------------------------- keyless app API
# For apps handed out to people (e.g. a TV app): no API key on the device or in the APK. What each
# app allows is set on its Rules page: categories anyone may read, categories anyone may send JSON
# to, e-mail sign-in that returns a session, and one private file per signed-in user.
SESSION_DAYS = 180          # a session lasts this long after it was last used
CLIENT_CODES_PER_HOUR = 5   # code e-mails asked for from one network, across all apps
CLIENT_SENDS_PER_HOUR = 60  # JSON files sent to one app from one network
CLIENT_JSON_MAX = 256 * 1024


def client(fn):
    """A keyless call to /api/v1/apps/<slug>/...: the app comes from the address."""
    @wraps(fn)
    def w(slug, *a, **k):
        row = db().execute("SELECT * FROM apps WHERE slug=?", (slug,)).fetchone()
        if not row:
            return api_error("No such app.", 404, reason="no_app")
        if closed(row):
            return api_suspended(row)
        if not (row["public_read"] or row["public_write"] or row["public_signin"]):
            return api_error(f"{row['name']} needs an API key: keyless access is off.", 403, reason="keyless_off")
        g.app_row, g.client = row, True
        return fn(*a, **k)
    return w


def limited(kind, limit):
    """None, or a 429 reply when this network has made [limit] [kind] calls in the last hour."""
    wait = network_wait(kind, limit)
    if not wait:
        return None
    r = api_error(f"Too many requests from this network. Try again in {wait_text(wait)} (minutes:seconds).",
                  429, reason="rate_limited", retry_after=wait)
    r.headers["Retry-After"] = str(wait)
    return r


def session_hash(raw):
    return hashlib.sha256(("apphub-session:" + raw).encode()).hexdigest()


def new_session(email, public_key, ending=()):
    """A session for the TV with [public_key], in place of that TV's earlier one and of those [ending]."""
    raw, t, key_hash = "as_" + secrets.token_urlsafe(32), now(), hashlib.sha256(public_key).hexdigest()
    con = db()
    con.execute("DELETE FROM app_sessions WHERE expires_at<?", (t,))
    con.execute("DELETE FROM app_sessions WHERE app_id=? AND key_hash=?", (g.app_row["id"], key_hash))
    for old in ending:
        con.execute("DELETE FROM app_sessions WHERE token_hash=?", (old["token_hash"],))
        log(g.app_row["id"], f"TV signed out to make room: {old['device_name'] or 'unknown'}", email)
    con.execute("INSERT INTO app_sessions(token_hash,app_id,email,created_at,last_used,expires_at,public_key,key_hash,"
                "device_name) VALUES(?,?,?,?,?,?,?,?,?)",
                (session_hash(raw), g.app_row["id"], email, t, t, t + SESSION_DAYS * 86400,
                 base64.b64encode(public_key).decode(), key_hash, sender_device()[1]))
    log(g.app_row["id"], "Signed in without a key", email)
    con.commit()
    return dict(session=raw, session_expires_at=datetime.fromtimestamp(t + SESSION_DAYS * 86400, timezone.utc).isoformat())


def session_row():
    """The app session sent in X-User-Session (or Authorization: Bearer), or None."""
    raw = request.headers.get("X-User-Session") or ""
    auth = request.headers.get("Authorization", "")
    if not raw and auth.lower().startswith("bearer "):
        raw = auth[7:].strip()
    return raw and db().execute("SELECT * FROM app_sessions WHERE token_hash=? AND app_id=? AND expires_at>?",
                                (session_hash(raw), g.app_row["id"], now())).fetchone() or None


def signed_in(fn):
    """Needs header X-User-Session (or Authorization: Bearer) with a session of this app."""
    @wraps(fn)
    def w(*a, **k):
        row = session_row()
        if not row:
            return api_error("Sign in again: the session is missing, expired or signed out.", 401, reason="signed_out")
        bad = api_refused(row["email"])  # the session is kept, so it works again once this is lifted
        if bad:
            return bad
        if now() - row["last_used"] > 3600:  # slide the expiry, at most one write an hour
            db().execute("UPDATE app_sessions SET last_used=?, expires_at=? WHERE token_hash=?",
                         (now(), now() + SESSION_DAYS * 86400, row["token_hash"]))
            db().commit()
        g.client_email, g.client_session = row["email"], row["token_hash"]
        return fn(*a, **k)
    return w


def client_file_json(f):
    d = {k: v for k, v in file_json(f).items() if k not in ("account", "device", "device_name")}  # anyone may ask
    d["download_url"] = url_for("client_download", slug=g.app_row["slug"], fid=f["id"], _external=True)
    d["sealed"] = f["category"] in split_list(g.app_row["signed_read"])
    return d


def readable(category):
    return category in split_list(g.app_row["public_read"])


SEAL_MAX = 20 * 1024 * 1024  # a sealed file is built in memory


def content_refused(category):
    """None when this call may read [category], or the error reply. A category for signed-in accounts
    also needs a session with a TV key, and the app check when the app requires it."""
    a = g.app_row
    if category not in split_list(a["signed_read"]):
        return None if readable(category) else api_error(f"'{category}' cannot be read without a key.", 403,
                                                         reason="not_public")
    row = session_row()
    if not row:
        return api_error("Sign in again: the session is missing, expired or signed out.", 401, reason="signed_out")
    bad = api_refused(row["email"])
    if bad:
        return bad
    if not row["public_key"]:
        return api_error("Sign in once more to open this: this sign-in is from before TVs had their own key.", 401,
                         reason="sign_in_again")
    if not attest_allows(a, row):
        return api_error("This needs a check that the app is genuine. Update the app, or try again.", 403,
                         reason="attest_required")
    g.client_email, g.client_key = row["email"], base64.b64decode(row["public_key"])
    return None


def needs_signin():
    if not g.app_row["public_signin"]:
        return api_error(f"Keyless sign-in is off for {g.app_row['name']}.", 403, reason="signin_off")
    return None


@app.route("/api/v1/apps/<slug>/ping")
@client
def client_ping():
    a = g.app_row
    return jsonify(ok=True, app=a["slug"], name=a["name"], read=split_list(a["public_read"]),
                   signed_read=split_list(a["signed_read"]), send=split_list(a["public_write"]),
                   sign_in=bool(a["public_signin"]), tv_limit=a["tv_limit"], attestation=ATTEST_MODES[a["attest"]],
                   user_files=a["user_category"] or None,
                   who="listed people" if a["page_access"] == "listed" else "any e-mail",
                   domains=split_list(a["allowed_domains"]),
                   suspended=LEVELS[a["suspended"]][0] if a["suspended"] else None)


@app.route("/api/v1/apps/<slug>/files")
@client
def client_list():
    cat = (request.args.get("category") or "").lower()
    bad = content_refused(cat)
    if bad:
        return bad
    enforce_retention(g.app_row)
    try:
        limit = max(1, min(100, int(request.args.get("limit", 20))))
    except ValueError:
        limit = 20
    rows = api_query(cat, None, limit, shared_only=True)
    return jsonify(ok=True, count=len(rows), files=[client_file_json(f) for f in rows])


@app.route("/api/v1/apps/<slug>/latest")
@client
def client_latest():
    cat = (request.args.get("category") or "").lower()
    bad = content_refused(cat)
    if bad:
        return bad
    rows = api_query(cat, None, 1, shared_only=True)
    if not rows:
        return api_error("No files found.", 404)
    return jsonify(ok=True, file=client_file_json(rows[0]))


@app.route("/api/v1/apps/<slug>/files/<fid>/download")
@client
def client_download(fid):
    f = db().execute("SELECT * FROM files WHERE id=? AND app_id=?", (fid, g.app_row["id"])).fetchone()
    signed = f and f["category"] in split_list(g.app_row["signed_read"])
    if not f or f["owner"] or not (signed or readable(f["category"])):
        return api_error("File not found.", 404)
    if not signed:
        return send_stored(f)
    bad = content_refused(f["category"])
    if bad:
        return bad
    if f["size"] > SEAL_MAX:
        return api_error(f"Files for signed-in accounts can have up to {human(SEAL_MAX)}.", 413, reason="too_big")
    body = seal_bytes(read_stored(f), g.client_key)
    db().execute("UPDATE files SET downloads=downloads+1 WHERE id=?", (f["id"],))
    db().commit()
    return Response(body, mimetype="application/octet-stream", headers={
        "X-Sealed": "1", "X-File-SHA256": f["sha256"], "Content-Disposition": "attachment"})


def json_upload(category, name, owner=""):
    """Stores the request body, which must be JSON, as [name] in [category]."""
    raw = request.get_data(cache=False)
    try:
        json.loads(raw or b"null")
    except (ValueError, RecursionError):
        abort(api_error("Body is not valid JSON.", 400, reason="bad_json"))
    from werkzeug.datastructures import FileStorage
    fs = FileStorage(stream=io.BytesIO(raw), filename=name, content_type="application/json")
    try:
        return store_upload(g.app_row, fs, category, request.args.get("note", ""), request.args.get("version", ""),
                            owner=owner)
    except RuleError as e:
        abort(api_error(str(e), 400, reason=e.reason))


@app.route("/api/v1/apps/<slug>/json", methods=["POST"])
@client
def client_send():
    """Anyone sends a small JSON file (a status, an error report) to a category open for it."""
    cat = (request.args.get("category") or "").lower()
    if cat not in split_list(g.app_row["public_write"]):
        return api_error(f"'{cat}' does not take files without a key.", 403, reason="not_public")
    if (request.content_length or 0) > CLIENT_JSON_MAX:
        return api_error(f"Without a key, files are limited to {CLIENT_JSON_MAX // 1024} KB.", 413, reason="too_big")
    bad = limited(f"send:{g.app_row['id']}", CLIENT_SENDS_PER_HOUR)
    if bad:
        return bad
    row = session_row()  # optional: a signed-in TV's files carry its account
    if row and not refusal(g.app_row, row["email"]):
        g.client_email = row["email"]
    name = secure_filename(request.args.get("name") or "") or f"data-{datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')}"
    if not name.lower().endswith(".json"):
        name += ".json"
    return jsonify(ok=True, file=client_file_json(json_upload(cat, name))), 201


@app.route("/api/v1/apps/<slug>/user/code", methods=["POST"])
@client
def client_user_code():
    bad = needs_signin() or api_email()[1] or limited("code", CLIENT_CODES_PER_HOUR)
    return bad or user_code_reply()


@app.route("/api/v1/apps/<slug>/user/verify", methods=["POST"])
@client
def client_user_verify():
    """As /api/v1/user/verify, and the reply also carries a session for the calls below."""
    return needs_signin() or user_verify_reply(with_session=True)


@app.route("/api/v1/apps/<slug>/user/token", methods=["POST"])
@client
def client_user_token():
    """As /api/v1/user/token: needs a fresh code. A null token removes the account and its file."""
    return needs_signin() or user_token_reply()


@app.route("/api/v1/apps/<slug>/me")
@client
@signed_in
def client_me():
    s = db().execute("SELECT * FROM app_sessions WHERE token_hash=?", (g.client_session,)).fetchone()
    return jsonify(ok=True, email=g.client_email, access_until=last_day(g.app_row["id"], g.client_email),
                   tv_limit=tv_limit(g.app_row, g.client_email), **attest_state(g.app_row, s),
                   session_expires_at=datetime.fromtimestamp(s["expires_at"], timezone.utc).isoformat())


@app.route("/api/v1/apps/<slug>/logout", methods=["POST"])
@client
@signed_in
def client_logout():
    db().execute("DELETE FROM app_sessions WHERE token_hash=?", (g.client_session,))
    db().commit()
    return jsonify(ok=True)


# ---------------------------------------------------------------- is the app genuine? (Android key attestation)
# The TV makes a key in its secure hardware with our challenge in it. The hardware vouches for that key
# with certificates that lead to Google, and these say which app asked, how that app was signed, and
# whether the device is locked and started verified. The checks follow Google's own verifier
# (github.com/android/keyattestation); no maintained Python library covers them.
ATTEST_OFF, ATTEST_REPORT, ATTEST_REQUIRED = 0, 1, 2
ATTEST_MODES = ("off", "report", "required")
ATTEST_DAYS = 7              # a passed check holds this long
CHALLENGE_TTL = 5 * 60
GOOGLE_ATTESTATION = "https://android.googleapis.com/attestation/"
GOOGLE_FRESH, GOOGLE_USABLE = 86400, 7 * 86400  # fetch Google's lists daily; without an answer keep the last ones
ATTEST_EXTENSION = x509.ObjectIdentifier("1.3.6.1.4.1.11129.2.1.17")
_google_retry = {}


class AttestError(Exception):
    """A failed check. [problem] is a short fixed word for programs; the message is for the admin."""

    def __init__(self, problem, message):
        super().__init__(message)
        self.problem = problem


class AttestUnavailable(Exception):
    pass


def fetch_google(name):
    req = urllib.request.Request(GOOGLE_ATTESTATION + name, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=10, context=make_ssl_context()) as resp:
        return json.loads(resp.read(8 * 1024 * 1024))


def google_list(name):
    """Google's "root" certificates or revocation "status", from the settings table when fetched lately."""
    saved = json.loads(setting("google_" + name) or "null")
    age = now() - saved["at"] if saved else None
    if saved and 0 <= age < GOOGLE_FRESH:
        return saved["data"]
    if _google_retry.get(name, 0) <= now():
        try:
            data = fetch_google(name)
            if not (isinstance(data, list) and data if name == "root" else isinstance(data["entries"], dict)):
                raise ValueError("unexpected content")
            set_setting("google_" + name, json.dumps({"at": now(), "data": data}))
            db().commit()
            return data
        except Exception as e:  # the network, TLS and JSON errors have no common class
            _google_retry[name] = now() + 300
            print(f"[apphub] Google's attestation {name} list could not be fetched: {e}", flush=True)
    if saved and 0 <= age < GOOGLE_USABLE:
        return saved["data"]
    raise AttestUnavailable


def der(data):
    """The elements of a DER value, strictly: [(tag, content)]. A context tag [n] is given as ("c", n)."""
    out, i = [], 0
    try:
        while i < len(data):
            first, tag = data[i], data[i] & 0x1f
            i += 1
            if tag == 0x1f:
                tag = 0
                while True:
                    tag, more, i = tag << 7 | data[i] & 0x7f, data[i] & 0x80, i + 1
                    if not more:
                        break
            size, i = data[i], i + 1
            if size & 0x80:
                n = size & 0x7f
                if not 1 <= n <= 4:
                    raise ValueError
                size, i = int.from_bytes(data[i:i + n], "big"), i + n
            if i + size > len(data):
                raise ValueError
            out.append((("c", tag) if first & 0xc0 == 0x80 else first, data[i:i + size]))
            i += size
    except (IndexError, ValueError):
        raise AttestError("bad_chain", "The attestation in the certificate is damaged.")
    return out


def der_take(items, *tags):
    """The contents of [items], which must start with elements of exactly these [tags]."""
    if [t for t, _ in items[:len(tags)]] != list(tags):
        raise AttestError("bad_chain", "The attestation in the certificate has an unknown form.")
    return [v for _, v in items[:len(tags)]]


def read_attestation(extension):
    """What the secure hardware says, from the attestation extension of a certificate."""
    seq, = der_take(der(extension), 0x30)
    _, level, _, key_level, challenge, _, software, hardware = der_take(der(seq), 2, 10, 2, 10, 4, 4, 0x30, 0x30)
    software, hardware = dict(der(software)), dict(der(hardware))
    result = dict(level=min(int.from_bytes(level, "big"), int.from_bytes(key_level, "big")), challenge=challenge,
                  locked=False, boot=None, packages=set(), signers=set())
    if ("c", 704) in hardware:  # rootOfTrust: only the hardware's own word counts
        root, = der_take(der(hardware["c", 704]), 0x30)
        _, locked, boot = der_take(der(root), 4, 1, 10)
        result.update(locked=locked == b"\xff", boot=int.from_bytes(boot, "big"))
    if ("c", 709) in software:  # attestationApplicationId
        box, = der_take(der(software["c", 709]), 4)
        seq, = der_take(der(box), 0x30)
        packages, signers = der_take(der(seq), 0x31, 0x31)
        result["packages"] = {der_take(der(p), 4)[0].decode("utf-8", "replace")
                              for t, p in der(packages) if t == 0x30}
        result["signers"] = {v.hex() for t, v in der(signers) if t == 4}
    return result


def trusted_chain(certs):
    """Checks that [certs] (the app's key first) lead to one of Google's roots and none is revoked."""
    revoked = google_list("status")["entries"]
    roots = []
    for pem in google_list("root"):
        try:
            roots.append(x509.load_pem_x509_certificate(pem.encode()))
        except (ValueError, UnsupportedAlgorithm):
            pass  # a root of a kind this version can't read: its chains are then not trusted

    def key_of(cert):
        return cert.public_key().public_bytes(serialization.Encoding.DER, serialization.PublicFormat.SubjectPublicKeyInfo)
    for c in certs:
        # The list names serial numbers in hexadecimal, and older ones in decimal.
        if f"{c.serial_number:x}" in revoked or str(c.serial_number) in revoked:
            raise AttestError("revoked", "Google has revoked a key of this device.")
    if any(key_of(certs[-1]) == key_of(root) for root in roots):
        certs = certs[:-1]
    anchor = [root for root in roots if certs and root.subject == certs[-1].issuer]
    for i, c in enumerate(certs):
        for issuer in (anchor if i == len(certs) - 1 else [certs[i + 1]]):
            try:
                c.verify_directly_issued_by(issuer)
                break
            except (ValueError, TypeError, InvalidSignature, UnsupportedAlgorithm):
                pass
        else:
            raise AttestError("untrusted", "The certificates do not lead to Google's attestation root.")
    # The TV itself dates the first certificate. Keys built in at the factory cannot be renewed, so those
    # may have run out; their maker names itself by a serial number.
    t = datetime.fromtimestamp(now(), timezone.utc)
    built_in = any(n.oid == x509.NameOID.SERIAL_NUMBER for n in certs[-1].subject)
    for c in certs[1:]:
        if t < c.not_valid_before_utc or (t > c.not_valid_after_utc and not built_in):
            raise AttestError("expired", "A certificate of this device is out of date.")
    if len(certs) < 2:
        raise AttestError("bad_chain", "The certificate chain is too short.")


def check_attestation(a, chain, challenge):
    """Passes for a genuine app on a locked, verified device with secure hardware; else AttestError."""
    try:
        if not isinstance(chain, list) or not 2 <= len(chain) <= 10:
            raise ValueError
        certs = [x509.load_der_x509_certificate(base64.b64decode(c, validate=True)) for c in chain]
        found = [[e.value.value for e in c.extensions if e.oid == ATTEST_EXTENSION] for c in certs]
        [c.public_key() for c in certs]
    except (ValueError, TypeError, UnsupportedAlgorithm, x509.DuplicateExtension, x509.UnsupportedGeneralNameType):
        raise AttestError("bad_chain", "That is not a certificate chain.")
    # Only the attestation nearest the root is the hardware's. With an attested key someone can sign
    # further certificates that say anything, so a chain that goes on after it is refused.
    if not found[0] or any(found[1:]):
        raise AttestError("bad_chain", "The first certificate, and only that one, must carry the attestation.")
    trusted_chain(certs)
    said = read_attestation(found[0][0])
    if not secrets.compare_digest(said["challenge"], challenge):
        raise AttestError("wrong_challenge", "The attestation answers another challenge.")
    if said["level"] not in (1, 2):
        raise AttestError("no_hardware", "The key is not in secure hardware.")
    if said["packages"] != {a["attest_package"]} or said["signers"] != {a["attest_cert"]}:
        raise AttestError("wrong_app", f"Asked by another app or a copy: {', '.join(sorted(said['packages'])) or 'unknown'}.")
    if not said["locked"]:
        raise AttestError("unlocked", "The device's bootloader is unlocked.")
    if said["boot"] != 0:
        raise AttestError("unverified_boot", "The device did not start verified software.")
    return "StrongBox" if said["level"] == 2 else "Secure hardware (TEE)"


def attest_passed(row):
    return row["attest_ok"] == 1 and row["attest_at"] > now() - ATTEST_DAYS * 86400


def attest_allows(a, row):
    return a["attest"] != ATTEST_REQUIRED or attest_passed(row) or bool(person(a, row["email"])["attest_free"])


app.jinja_env.globals.update(attest_passed=attest_passed)


def attest_state(a, row):
    until = datetime.fromtimestamp(row["attest_at"] + ATTEST_DAYS * 86400, timezone.utc).isoformat() if attest_passed(row) else None
    return dict(attestation=ATTEST_MODES[a["attest"]], attested_until=until)


def needs_attest():
    if g.app_row["attest"] == ATTEST_OFF:
        return api_error(f"{g.app_row['name']} does not check its app.", 403, reason="attest_off")
    return None


@app.route("/api/v1/apps/<slug>/attest/challenge")
@client
@signed_in
def client_challenge():
    """A one-time challenge for this session: the attestationChallenge of a new key on the TV."""
    bad = needs_attest()
    if bad:
        return bad
    challenge = base64.b64encode(secrets.token_bytes(32)).decode()
    db().execute("UPDATE app_sessions SET challenge=?, challenge_at=? WHERE token_hash=?",
                 (challenge, now(), g.client_session))
    db().commit()
    return jsonify(ok=True, challenge=challenge, expires_in=CHALLENGE_TTL)


@app.route("/api/v1/apps/<slug>/attest", methods=["POST"])
@client
@signed_in
def client_attest():
    """Checks the certificate chain of a key made with the challenge, and keeps the result for this session."""
    bad = needs_attest() or limited("attest", 30)
    if bad:
        return bad
    a, con = g.app_row, db()
    s = con.execute("SELECT * FROM app_sessions WHERE token_hash=?", (g.client_session,)).fetchone()
    try:
        google_list("root"), google_list("status")  # before the challenge is spent
    except AttestUnavailable:
        return api_error("The check is not available right now. Try again later.", 503, reason="attest_unavailable")
    spent = s["challenge"] and con.execute("UPDATE app_sessions SET challenge='' WHERE token_hash=? AND challenge=?",
                                           (g.client_session, s["challenge"])).rowcount
    con.commit()
    if not spent or s["challenge_at"] < now() - CHALLENGE_TTL:
        return api_error("Get a new challenge first: this one was used or is too old.", 400, reason="bad_challenge")
    problem = None
    try:
        note = check_attestation(a, json_body().get("chain"), base64.b64decode(s["challenge"]))
    except AttestError as e:
        problem, note = e.problem, str(e)
    con.execute("UPDATE app_sessions SET attest_ok=?, attest_at=?, attest_note=? WHERE token_hash=?",
                (2 if problem else 1, now(), note, g.client_session))
    if problem:
        log(a["id"], f"App check failed: {problem}", g.client_email)
    con.commit()
    s = con.execute("SELECT * FROM app_sessions WHERE token_hash=?", (g.client_session,)).fetchone()
    return jsonify(ok=True, result="failed" if problem else "passed", problem=problem, **attest_state(a, s))


# ---------------------------------------------------------------- signing a TV in with a phone
PHONE_TTL = 10 * 60
PHONE_PER_HOUR = 10   # started from one network
PHONE_POLL = 4        # seconds the TV waits between two questions


def phone_hash(token):
    return hashlib.sha256(("apphub-phone:" + str(token)).encode("utf-8", "replace")).hexdigest()


@app.route("/api/v1/apps/<slug>/user/phone", methods=["POST"])
@client
def client_phone():
    """The TV starts a sign-in that is finished on a phone: a link for a QR code, and a number to compare."""
    bad = needs_signin() or no_sign_ins()
    if bad:
        return bad
    public_key = read_public_key(json_body().get("public_key"))
    if public_key is None:
        return bad_public_key()
    bad = limited("phone", PHONE_PER_HOUR)
    if bad:
        return bad
    page, poll, number = secrets.token_urlsafe(9), "ap_" + secrets.token_urlsafe(32), str(10 + secrets.randbelow(90))
    con = db()
    con.execute("DELETE FROM phone_signins WHERE expires_at<?", (now() - 3600,))
    con.execute("INSERT INTO phone_signins(page_hash,poll_hash,app_id,number,public_key,device_name,created_at,expires_at) "
                "VALUES(?,?,?,?,?,?,?,?)", (phone_hash(page), phone_hash(poll), g.app_row["id"], number,
                                            base64.b64encode(public_key).decode(), sender_device()[1], now(), now() + PHONE_TTL))
    con.commit()
    return jsonify(ok=True, poll_token=poll, url=url_for("phone_page", token=page, _external=True), number=number,
                   expires_in=PHONE_TTL, poll_seconds=PHONE_POLL), 201


@app.route("/api/v1/apps/<slug>/user/phone/poll", methods=["POST"])
@client
def client_phone_poll():
    """The TV asks whether the phone is done. If so: the reply of /user/verify, once."""
    body = json_body()
    bad = needs_signin() or no_sign_ins() or bad_new_token(body.get("new_token"))
    if bad:
        return bad
    poll = phone_hash(body.get("poll_token"))
    p = db().execute("SELECT * FROM phone_signins WHERE poll_hash=? AND app_id=? AND expires_at>?",
                     (poll, g.app_row["id"], now())).fetchone()
    if not p or p["state"] == "used":
        return api_error("This sign-in has run out. Start again on the TV.", 400, reason="phone_expired")
    if p["state"] == "denied":
        return api_error("The sign-in was refused on the phone.", 403, reason="phone_denied")
    if p["state"] == "waiting":
        return jsonify(ok=True, state="waiting", expires_in=math.ceil(p["expires_at"] - now()), poll_seconds=PHONE_POLL)
    bad = api_refused(p["email"])
    if bad:
        return bad

    def use_up():
        done = db().execute("UPDATE phone_signins SET state='used' WHERE poll_hash=? AND state='approved'", (poll,)).rowcount
        db().commit()
        return bool(done)
    r = sign_in(p["email"], base64.b64decode(p["public_key"]), body.get("new_token"), use_up, with_session=True,
                replace=body.get("replace") is True)
    return jsonify(state="done", email=p["email"], **r.get_json()) if r.status_code == 200 else r


@app.route("/p/<token>", methods=["GET", "POST"])
def phone_page(token):
    """The page behind the TV's QR code: compare the number, prove the e-mail address, confirm."""
    con, f = db(), request.form
    p = con.execute("SELECT * FROM phone_signins WHERE page_hash=? AND expires_at>? AND state='waiting'",
                    (phone_hash(token), now())).fetchone()
    a = p and con.execute("SELECT * FROM apps WHERE id=?", (p["app_id"],)).fetchone()
    if not a or not a["public_signin"]:
        return render_template("phone_done.html", title="This link has run out",
                               text="It works for 10 minutes and only once. Start again on the TV."), 410
    if a["suspended"]:
        abort(503, suspended_text(a))
    email, action, sent = f.get("email", "").strip().lower()[:254], f.get("action"), False

    def finish(state):
        done = con.execute("UPDATE phone_signins SET state=?, email=?, expires_at=? WHERE page_hash=? AND state='waiting'",
                           (state, email if state == "approved" else "", max(p["expires_at"], now() + 120),
                            p["page_hash"])).rowcount
        if done:
            log(a["id"], f"Sign-in with a phone {state}", email if state == "approved" else p["device_name"],
                actor="page visitor")
        con.commit()
    if action == "deny":
        finish("denied")
        return render_template("phone_done.html", title="Refused", text="The TV was not signed in. You can close this page.")
    if action in ("code", "approve"):
        try:
            if not EMAIL_RE.fullmatch(email):
                raise RuleError("That is not a valid e-mail address.")
            stranger = unlisted(a, email)
            why = None if stranger else refusal(a, email)
            if why:
                raise RuleError(why)
            if action == "code":
                wait = 0 if resend_wait(email) else network_wait("code", CLIENT_CODES_PER_HOUR)
                if wait:
                    raise RuleError(too_many_text(wait))
                send_code(email, "phone", a["id"], pretend=stranger)
                sent = True
                flash("If this address may use the app, a code is on its way. It can take a few minutes; look in spam too.")
            else:
                sent = bool(f.get("code"))
                if f.get("sure") != "1":
                    raise RuleError("Tick the box to confirm that this is your own TV.")
                if f.get("pw") and a["page_access"] == "listed":
                    check_member_password(a, email, f["pw"])
                else:
                    verify_code(email, f.get("code", ""), a["id"])
                if stranger:
                    raise RuleError("Wrong code.")
                finish("approved")
                return render_template("phone_done.html", title="Done", text="Your TV signs in within a few seconds. "
                                       "You can close this page.")
        except (RuleError, MailError) as e:
            flash(str(e))
    return render_template("phone.html", a=a, acc=a["color"], p=p, email=email, sent=sent)


def my_file():
    return db().execute("SELECT * FROM files WHERE app_id=? AND owner=? ORDER BY created_at DESC",
                        (g.app_row["id"], g.client_email)).fetchone()


def needs_user_files():
    if not g.app_row["user_category"]:
        return api_error(f"{g.app_row['name']} keeps no files for its users.", 403, reason="user_files_off")
    return None


@app.route("/api/v1/apps/<slug>/me/file", methods=["GET"])
@client
@signed_in
def client_my_file():
    """The signed-in user's own file: the JSON body, with X-File-Id, X-File-SHA256 and X-Uploaded-At."""
    bad = needs_user_files()
    if bad:
        return bad
    f = my_file()
    if not f:
        return api_error("Nothing is saved for this account yet.", 404, reason="no_file")
    r = send_stored(f, count=False)
    r.headers["X-File-Id"] = f["id"]
    r.headers["X-Uploaded-At"] = datetime.fromtimestamp(f["created_at"], timezone.utc).isoformat()
    return r


@app.route("/api/v1/apps/<slug>/me/file", methods=["PUT", "POST"])
@client
@signed_in
def client_save_my_file():
    """Replaces the signed-in user's own file with the request body (JSON)."""
    bad = needs_user_files()
    if bad:
        return bad
    tag = hashlib.sha256(f"{g.app_row['id']}:{g.client_email}".encode()).hexdigest()[:16]
    f = json_upload(g.app_row["user_category"], f"{tag}.json", owner=g.client_email)
    for old in db().execute("SELECT * FROM files WHERE app_id=? AND owner=? AND id<>?",
                            (g.app_row["id"], g.client_email, f["id"])).fetchall():
        remove_file_row(old, "replaced by the user's newer file")
    db().commit()
    return jsonify(ok=True, id=f["id"], size=f["size"], sha256=f["sha256"],
                   uploaded_at=datetime.fromtimestamp(f["created_at"], timezone.utc).isoformat())


@app.route("/api/v1/apps/<slug>/me/file", methods=["DELETE"])
@client
@signed_in
def client_delete_my_file():
    bad = needs_user_files()
    if bad:
        return bad
    for f in db().execute("SELECT * FROM files WHERE app_id=? AND owner=?",
                          (g.app_row["id"], g.client_email)).fetchall():
        remove_file_row(f, "deleted by its user")
    db().commit()
    return jsonify(ok=True)


@app.errorhandler(413)
def too_big(_e):
    msg = f"Upload is larger than the server limit of {GLOBAL_MAX_MB:g} MB."
    if request.path.startswith("/api/"):
        return api_error(msg, 413)
    flash(msg)
    slug = (request.view_args or {}).get("slug")
    return redirect(url_for("app_page", slug=slug) if slug else url_for("dashboard"))


@app.errorhandler(HTTPException)
def http_error(e):
    """Programs get their errors as JSON, also the ones Flask raises itself."""
    if request.path.startswith("/api/"):
        return api_error("Not found." if e.code == 404 else e.description, e.code)
    return e


check_secret_key()

if __name__ == "__main__":
    app.run(debug=True)
