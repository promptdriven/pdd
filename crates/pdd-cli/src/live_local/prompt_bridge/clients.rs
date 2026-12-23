// Prompt: prompts/cli/live-local.prompt.md

//! Embedded sandbox-internal UDS service clients (Postgres, Redis, HTTP) and CLI arg extractors.

#[cfg(unix)]
use serde_json::Value;

/// Built-in sandbox-internal Python3 Postgres v3 + SCRAM-SHA-256 client over Unix socket.
/// Executes strictly INSIDE the throwaway sandbox connecting only to `$PDD_NEED_<ID>_SOCKET`.
#[cfg(unix)]
pub(super) const SANDBOX_PG_CLIENT_PY: &str = r#"
import base64, hashlib, hmac, os, secrets, socket, struct, sys

sock_path = os.environ.get(sys.argv[1], "")
sql = sys.argv[2]
read_only = len(sys.argv) > 3 and sys.argv[3] == "1"
user = os.environ.get("PGUSER", "pdd")
password = os.environ.get("PGPASSWORD", "pdd_local")
database = os.environ.get("PGDATABASE", "pdd_test")

if not sock_path:
    sys.stderr.write("missing postgres sandbox socket env\n")
    sys.exit(2)

def recv_exact(s, n):
    buf = bytearray()
    while len(buf) < n:
        c = s.recv(n - len(buf))
        if not c:
            raise RuntimeError("EOF from postgres socket")
        buf.extend(c)
    return bytes(buf)

def read_msg(s):
    hdr = recv_exact(s, 5)
    tag = chr(hdr[0])
    ln = struct.unpack("!I", hdr[1:5])[0]
    return tag, recv_exact(s, ln - 4)

def send_msg(s, tag, body):
    s.sendall(tag.encode("ascii") + struct.pack("!I", len(body) + 4) + body)

s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
s.settimeout(15.0)
s.connect(sock_path)
try:
    if read_only:
        params = f"user\x00{user}\x00database\x00{database}\x00options\x00-c default_transaction_read_only=on\x00\x00".encode("utf-8")
    else:
        params = f"user\x00{user}\x00database\x00{database}\x00\x00".encode("utf-8")
    s.sendall(struct.pack("!II", len(params) + 8, 196608) + params)
    while True:
        tag, body = read_msg(s)
        if tag == "R":
            auth = struct.unpack("!I", body[:4])[0]
            if auth == 0:
                continue
            elif auth == 3:
                send_msg(s, "p", password.encode("utf-8") + b"\x00")
            elif auth == 5:
                salt = body[4:8]
                d1 = hashlib.md5(password.encode() + user.encode()).hexdigest().encode()
                d2 = "md5" + hashlib.md5(d1 + salt).hexdigest()
                send_msg(s, "p", d2.encode("ascii") + b"\x00")
            elif auth == 10:
                c_nonce = base64.b64encode(secrets.token_bytes(18)).decode("ascii")
                bare = f"n=,r={c_nonce}"
                first = ("n,," + bare).encode("utf-8")
                mech = b"SCRAM-SHA-256\x00"
                send_msg(s, "p", mech + struct.pack("!I", len(first)) + first)
            elif auth == 11:
                srv = body[4:].decode("utf-8")
                kv = dict(p.split("=", 1) for p in srv.split(","))
                salt = base64.b64decode(kv["s"])
                iters = int(kv["i"])
                s_nonce = kv["r"]
                salted = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, iters)
                ckey = hmac.new(salted, b"Client Key", hashlib.sha256).digest()
                skey = hashlib.sha256(ckey).digest()
                no_proof = f"c=biws,r={s_nonce}"
                auth_msg = f"{bare},{srv},{no_proof}".encode("utf-8")
                csig = hmac.new(skey, auth_msg, hashlib.sha256).digest()
                proof = base64.b64encode(bytes(a ^ b for a, b in zip(ckey, csig))).decode("ascii")
                send_msg(s, "p", f"{no_proof},p={proof}".encode("utf-8"))
            elif auth == 12:
                continue
            else:
                raise RuntimeError(f"unsupported auth type {auth}")
        elif tag == "E":
            sys.stderr.write(body.decode("utf-8", "replace") + "\n")
            sys.exit(1)
        elif tag == "Z":
            break

    if read_only:
        send_msg(s, "Q", b"BEGIN TRANSACTION READ ONLY\x00")
        while True:
            tag, body = read_msg(s)
            if tag == "E":
                sys.stderr.write(body.decode("utf-8", "replace") + "\n")
                sys.exit(1)
            elif tag == "Z":
                break
        # Extended Query protocol strictly allows a single SQL statement inside the read-only
        # transaction (blocks `; COMMIT; ...`, CTE DELETE, SELECT INTO, nextval, lo_from_bytea).
        send_msg(s, "P", b"\x00" + sql.encode("utf-8") + b"\x00\x00\x00")
        send_msg(s, "B", b"\x00\x00\x00\x00\x00\x00\x00\x00")
        send_msg(s, "E", b"\x00\x00\x00\x00\x00")
        send_msg(s, "S", b"")
    else:
        send_msg(s, "Q", sql.encode("utf-8") + b"\x00")
    had_err = False
    while True:
        tag, body = read_msg(s)
        if tag == "D":
            ncols = struct.unpack("!H", body[:2])[0]
            pos = 2
            cols = []
            for _ in range(ncols):
                clen = struct.unpack("!i", body[pos:pos+4])[0]
                pos += 4
                if clen < 0:
                    cols.append("")
                else:
                    cols.append(body[pos:pos+clen].decode("utf-8", "replace"))
                    pos += clen
            sys.stdout.write("|".join(cols) + "\n")
        elif tag == "E":
            had_err = True
            sys.stderr.write(body.decode("utf-8", "replace") + "\n")
        elif tag == "Z":
            break
    if had_err:
        sys.exit(1)
finally:
    try:
        send_msg(s, "X", b"")
    except Exception:
        pass
    s.close()
"#;

/// Built-in sandbox-internal Python3 Redis RESP client over Unix socket.
/// Executes strictly INSIDE the throwaway sandbox connecting only to `$PDD_NEED_<ID>_SOCKET`.
#[cfg(unix)]
pub(super) const SANDBOX_REDIS_CLIENT_PY: &str = r#"
import os, socket, sys

sock_path = os.environ.get(sys.argv[1], "")
cmd_args = sys.argv[2:]
if not sock_path:
    sys.stderr.write("missing redis sandbox socket env\n")
    sys.exit(2)
if not cmd_args:
    sys.stderr.write("missing redis command\n")
    sys.exit(2)

def encode_resp(parts):
    out = [f"*{len(parts)}\r\n".encode("utf-8")]
    for p in parts:
        b = p.encode("utf-8")
        out.append(f"${len(b)}\r\n".encode("utf-8") + b + b"\r\n")
    return b"".join(out)

def read_line(f):
    line = f.readline()
    if not line:
        raise RuntimeError("EOF from redis socket")
    return line.rstrip(b"\r\n")

def read_reply(f):
    prefix = f.read(1)
    if not prefix:
        raise RuntimeError("EOF from redis socket")
    if prefix == b"+":
        return (False, read_line(f).decode("utf-8", "replace"))
    if prefix == b"-":
        return (True, read_line(f).decode("utf-8", "replace"))
    if prefix == b":":
        return (False, read_line(f).decode("utf-8", "replace"))
    if prefix == b"$":
        n = int(read_line(f))
        if n < 0:
            return (False, "(nil)")
        data = f.read(n)
        f.read(2)
        return (False, data.decode("utf-8", "replace"))
    if prefix == b"*":
        n = int(read_line(f))
        if n < 0:
            return (False, "(nil)")
        items = []
        for _ in range(n):
            err, val = read_reply(f)
            if err:
                return (True, val)
            items.append(val)
        return (False, "\n".join(items))
    raise RuntimeError(f"unexpected RESP prefix {prefix!r}")

s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
s.settimeout(10.0)
s.connect(sock_path)
try:
    s.sendall(encode_resp(cmd_args))
    f = s.makefile("rb")
    is_err, text = read_reply(f)
    if is_err:
        sys.stderr.write(text + "\n")
        sys.exit(1)
    sys.stdout.write(text + "\n")
finally:
    s.close()
"#;

/// Built-in sandbox-internal Python3 HTTP-over-UDS client for `mailpit` / `localstack` /
/// outside-sandbox `test-api` HTTP proxy when `curl` is unavailable inside `LockedDocker`.
#[cfg(unix)]
pub(super) const SANDBOX_HTTP_UDS_CLIENT_PY: &str = r#"
import http.client, json, os, socket, sys, urllib.parse

sock_env = sys.argv[1]
url = sys.argv[2]
is_proxy = sys.argv[3] == "proxy"
method = sys.argv[4] if len(sys.argv) > 4 and sys.argv[4] else "GET"
body_bytes = sys.argv[5].encode("utf-8") if len(sys.argv) > 5 and sys.argv[5] else None
extra_headers = json.loads(sys.argv[6]) if len(sys.argv) > 6 and sys.argv[6] else {}
sock_path = os.environ.get(sock_env, "")
if not sock_path:
    sys.stderr.write(f"missing sandbox socket env {sock_env}\n")
    sys.exit(2)

class UnixHTTPConnection(http.client.HTTPConnection):
    def __init__(self, path, host="localhost"):
        super().__init__(host, timeout=15)
        self._unix_path = path
    def connect(self):
        self.sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.sock.settimeout(15.0)
        self.sock.connect(self._unix_path)

parsed = urllib.parse.urlsplit(url)
host_hdr = parsed.netloc or "localhost"
req_target = url if is_proxy else ((parsed.path or "/") + (f"?{parsed.query}" if parsed.query else ""))
headers = {"Host": host_hdr, "Connection": "close"}
for k, v in extra_headers.items():
    if k.lower() not in ("host", "connection"):
        headers[k] = v
conn = UnixHTTPConnection(sock_path, host_hdr)
try:
    conn.request(method, req_target, body=body_bytes, headers=headers)
    resp = conn.getresponse()
    body = resp.read()
    if resp.status >= 400:
        sys.stderr.write(f"HTTP {resp.status}: " + body.decode("utf-8", "replace") + "\n")
        sys.exit(22)
    if method == "HEAD":
        head_lines = [f"HTTP/1.1 {resp.status} {resp.reason}"]
        for hk, hv in resp.getheaders():
            head_lines.append(f"{hk}: {hv}")
        sys.stdout.write("\r\n".join(head_lines) + "\r\n\r\n")
    else:
        sys.stdout.buffer.write(body)
finally:
    conn.close()
"#;

#[cfg(unix)]
pub(super) fn extract_curl_http_options(args: &[String]) -> (String, String, String) {
    let mut method: Option<String> = None;
    let mut body = String::new();
    let mut headers = serde_json::Map::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "-I" || a == "--head" {
            method = Some("HEAD".to_string());
        } else if a.starts_with('-') && !a.starts_with("--") && a.len() > 2 && a.contains('I') {
            // Combined short flags like `-fsSI`
            method = Some("HEAD".to_string());
        } else if a == "-X" || a == "--request" {
            if let Some(m) = args.get(i + 1) {
                method = Some(m.trim().to_ascii_uppercase());
                i += 1;
            }
        } else if a == "-d" || a == "--data" || a == "--data-raw" || a == "--data-binary" {
            if let Some(d) = args.get(i + 1) {
                body = d.clone();
                if method.is_none() {
                    method = Some("POST".to_string());
                }
                i += 1;
            }
        } else if a == "-H" || a == "--header" {
            if let Some(h) = args.get(i + 1) {
                if let Some((k, v)) = h.split_once(':') {
                    headers.insert(k.trim().to_string(), Value::String(v.trim().to_string()));
                }
                i += 1;
            }
        }
        i += 1;
    }
    let headers_json = if headers.is_empty() {
        String::new()
    } else {
        Value::Object(headers).to_string()
    };
    (
        method.unwrap_or_else(|| "GET".to_string()),
        body,
        headers_json,
    )
}

#[cfg(unix)]
pub(super) fn extract_psql_sql_arg(args: &[String]) -> String {
    let mut iter = args.iter();
    while let Some(a) = iter.next() {
        if a == "-c" || a == "-tAc" || a == "-Ac" {
            if let Some(sql) = iter.next() {
                return sql.clone();
            }
        } else if let Some(sql) = a.strip_prefix("-c") {
            if !sql.is_empty() {
                return sql.to_string();
            }
        }
    }
    args.iter()
        .rev()
        .find(|a| !a.starts_with('-') && !a.trim().is_empty())
        .cloned()
        .unwrap_or_else(|| "SELECT 1".to_string())
}
