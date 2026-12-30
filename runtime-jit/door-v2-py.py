# Prompt: prompts/cli/code-space-jit.prompt.md

"""Runs existing Python modules behind the shared pdd.door.v2 Host protocol.

Usage: python3 door-v2-py.py [--root <workspace_root>] [target]
"""

import sys

# Phase 1: Scrub search paths and isolate protocol stdout using ONLY C-builtin modules
# (`sys`, `posix`/`nt`) BEFORE importing ANY `.py` stdlib module (including `os` or `threading`)
# so a project-local `os.py` / `threading.py` can never load or write to fd 1 before setup.
sys.dont_write_bytecode = True
_NATIVE_OS = None
if "posix" in sys.builtin_module_names:
    import posix as _NATIVE_OS
elif "nt" in sys.builtin_module_names:
    import nt as _NATIVE_OS

_PRE_ISOLATED_WIRE_FD = None
_BOOT_ISOLATE_FAILED = False
if __name__ == "__main__" and _NATIVE_OS is not None:
    try:
        if sys.stdout is not None:
            sys.stdout.flush()
        _PRE_ISOLATED_WIRE_FD = _NATIVE_OS.dup(1)
        _NATIVE_OS.dup2(2, 1)
        sys.stdout = sys.stderr
    except OSError:
        _BOOT_ISOLATE_FAILED = True

_BOOT_PATHSEP = ";" if "nt" in sys.builtin_module_names else ":"


def _boot_strip_trailing_sep(p: str) -> str:
    if len(p) > 1:
        p = p.rstrip("/\\")
    return p


def _boot_dir_of(p: str) -> str:
    p = _boot_strip_trailing_sep(p)
    idx = max(p.rfind("/"), p.rfind("\\"))
    return p[:idx] if idx > 0 else ("/" if idx == 0 else "")


def _boot_is_interp_stdlib_or_site(entry: str) -> bool:
    norm = entry.replace("\\", "/")
    if norm.endswith("/site-packages") or norm.endswith("/dist-packages"):
        return True
    for pref in (
        getattr(sys, "prefix", ""),
        getattr(sys, "base_prefix", ""),
        getattr(sys, "exec_prefix", ""),
    ):
        if not pref:
            continue
        pnorm = _boot_strip_trailing_sep(pref).replace("\\", "/")
        if norm == pnorm or norm.startswith(pnorm + "/"):
            if (
                "/site-packages" in norm
                or "/dist-packages" in norm
                or "/lib/" in norm
                or "/Lib/" in norm
                or norm.endswith("/lib")
                or norm.endswith("/Lib")
                or "/DLLs" in norm
            ):
                return True
    return False


_BOOT_RAW_BLOCKED = set()
if _NATIVE_OS is not None:
    try:
        _BOOT_RAW_BLOCKED.add(_boot_strip_trailing_sep(_NATIVE_OS.getcwd()))
    except OSError:
        pass
    _env_raw = _NATIVE_OS.environ.get(b"PYTHONPATH", _NATIVE_OS.environ.get("PYTHONPATH", ""))
    if isinstance(_env_raw, bytes):
        _env_raw = _env_raw.decode("utf-8", "surrogateescape")
    for _ep in _env_raw.split(_BOOT_PATHSEP):
        if _ep:
            _BOOT_RAW_BLOCKED.add(_boot_strip_trailing_sep(_ep))
if sys.argv and sys.argv[0]:
    _sd = _boot_dir_of(sys.argv[0])
    if _sd:
        _BOOT_RAW_BLOCKED.add(_sd)
_skip_next = False
for _idx, _arg in enumerate(sys.argv[1:]):
    if _skip_next:
        _skip_next = False
        continue
    if _arg == "--root" and _idx + 2 < len(sys.argv):
        _BOOT_RAW_BLOCKED.add(_boot_strip_trailing_sep(sys.argv[_idx + 2]))
        _skip_next = True
    elif _arg.startswith("--root=") and len(_arg) > len("--root="):
        _BOOT_RAW_BLOCKED.add(_boot_strip_trailing_sep(_arg[len("--root="):]))
    elif _arg and not _arg.startswith("-"):
        _BOOT_RAW_BLOCKED.add(_boot_strip_trailing_sep(_arg))
        if _arg.endswith(".py"):
            _td = _boot_dir_of(_arg)
            if _td:
                _BOOT_RAW_BLOCKED.add(_td)


def _boot_pre_scrub_blocked(entry: str) -> bool:
    if entry in ("", "."):
        return True
    if _boot_is_interp_stdlib_or_site(entry):
        return False
    norm = _boot_strip_trailing_sep(entry).replace("\\", "/")
    for blk in _BOOT_RAW_BLOCKED:
        bn = _boot_strip_trailing_sep(blk).replace("\\", "/")
        if bn and (norm == bn or norm.startswith(bn + "/")):
            return True
    return False


_RAW_INITIAL_SYS_PATH = list(sys.path)
sys.path[:] = [_p for _p in sys.path if not _boot_pre_scrub_blocked(_p)]

# Snapshot interpreter-startup modules before Phase-2 adapter stdlib imports so workspace
# modules with stdlib names (e.g. `calendar.py`, `token.py`, `signal.py`, `socket.py`) are not
# silently shadowed by imports performed solely by this door bootstrap.
_PRE_DOOR_SYS_MODULES = frozenset(sys.modules.keys())

# Phase 2: Now safe to import stdlib `os` and refine path scrubbing with canonical `realpath`.
import os

_SCRIPT_DIR = os.path.realpath(os.path.dirname(os.path.abspath(__file__)))
_BOOT_BLOCKED_DIRS = {_SCRIPT_DIR, os.path.realpath(os.getcwd())}
for _idx, _arg in enumerate(sys.argv[1:]):
    if _arg == "--root" and _idx + 2 < len(sys.argv):
        _BOOT_BLOCKED_DIRS.add(os.path.realpath(os.path.abspath(sys.argv[_idx + 2])))
    elif _arg.startswith("--root=") and len(_arg) > len("--root="):
        _BOOT_BLOCKED_DIRS.add(os.path.realpath(os.path.abspath(_arg[len("--root="):])))
    elif not _arg.startswith("-") and os.path.exists(_arg):
        _rp = os.path.realpath(os.path.abspath(_arg))
        _BOOT_BLOCKED_DIRS.add(_rp if os.path.isdir(_rp) else os.path.dirname(_rp))
_ENV_PY_PATH_LIST = [
    os.path.realpath(os.path.abspath(_p))
    for _p in os.environ.get("PYTHONPATH", "").split(os.pathsep)
    if _p
]
_ENV_PY_PATHS = set(_ENV_PY_PATH_LIST)
_INITIAL_USER_SYS_PATHS = [
    os.path.realpath(os.path.abspath(_p))
    for _p in _RAW_INITIAL_SYS_PATH
    if _p not in ("", ".") and not _boot_is_interp_stdlib_or_site(_p)
]


_INTERP_PREFIXES = tuple(
    os.path.realpath(os.path.abspath(_p))
    for _p in {getattr(sys, "prefix", ""), getattr(sys, "base_prefix", ""), getattr(sys, "exec_prefix", "")}
    if _p
)


def _is_interpreter_site_dir(rp: str) -> bool:
    base = os.path.basename(rp)
    if base in ("site-packages", "dist-packages"):
        return True
    for pref in _INTERP_PREFIXES:
        if rp == pref or rp.startswith(pref + os.sep):
            # Only exempt lib/site-packages subtrees inside a project-local venv, never the project root itself.
            if (os.sep + "site-packages") in rp or (os.sep + "dist-packages") in rp or (os.sep + "lib" + os.sep) in rp or (os.sep + "Lib" + os.sep) in rp:
                return True
    return False


def _boot_path_blocked(entry: str) -> bool:
    if entry in ("", "."):
        return True
    rp = os.path.realpath(os.path.abspath(entry))
    if rp in _ENV_PY_PATHS:
        return True
    if _is_interpreter_site_dir(rp):
        return False
    for blk in _BOOT_BLOCKED_DIRS:
        if rp == blk or rp.startswith(blk + os.sep):
            return True
    return False


sys.path[:] = [_p for _p in sys.path if not _boot_path_blocked(_p)]

import threading

import ast
import asyncio
import concurrent.futures
import concurrent.futures.thread  # noqa: F401 - eager import avoids lazy `import queue` after finder install
import contextvars
import datetime as _dt_mod
import hashlib
import importlib
import importlib.abc
import importlib.machinery
import importlib.util
import inspect
import json
import math
import queue  # noqa: F401 - eager import avoids lazy `import queue` under pinned mode
import re
import struct
import stat
import time as _time_mod
import types

_DOOR_SCRIPT_REALPATH = os.path.realpath(os.path.abspath(__file__)) if "__file__" in globals() else ""
_STDLIB_MODULE_NAMES = frozenset(
    getattr(
        sys,
        "stdlib_module_names",
        (
            "abc", "aifc", "antigravity", "argparse", "array", "ast", "asynchat", "asyncio",
            "asyncore", "atexit", "audioop", "base64", "bdb", "binascii", "bisect", "builtins",
            "bz2", "calendar", "cgi", "cgitb", "chunk", "cmath", "cmd", "code", "codecs",
            "codeop", "collections", "colorsys", "compileall", "concurrent", "configparser",
            "contextlib", "contextvars", "copy", "copyreg", "cProfile", "crypt", "csv", "ctypes",
            "curses", "dataclasses", "datetime", "dbm", "decimal", "difflib", "dis", "distutils",
            "doctest", "email", "encodings", "ensurepip", "enum", "errno", "faulthandler",
            "fcntl", "filecmp", "fileinput", "fnmatch", "fractions", "ftplib", "functools", "gc",
            "genericpath", "getopt", "getpass", "gettext", "glob", "graphlib", "grp", "gzip",
            "hashlib", "heapq", "hmac", "html", "http", "imaplib", "imghdr", "imp", "importlib",
            "inspect", "io", "ipaddress", "itertools", "json", "keyword", "lib2to3", "linecache",
            "locale", "logging", "lzma", "mailbox", "mailcap", "marshal", "math", "mimetypes",
            "mmap", "modulefinder", "msilib", "msvcrt", "multiprocessing", "netrc", "nis", "nntplib",
            "nt", "ntpath", "nturl2path", "numbers", "opcode", "operator", "optparse", "os",
            "ossaudiodev", "pathlib", "pdb", "pickle", "pickletools", "pipes", "pkgutil", "platform",
            "plistlib", "poplib", "posix", "posixpath", "pprint", "profile", "pstats", "pty", "pwd",
            "py_compile", "pyclbr", "pydoc", "pydoc_data", "queue", "quopri", "random", "re",
            "readline", "reprlib", "resource", "rlcompleter", "runpy", "sched", "secrets", "select",
            "selectors", "shelve", "shlex", "shutil", "signal", "site", "smtpd", "smtplib", "sndhdr",
            "socket", "socketserver", "spwd", "sqlite3", "sre_compile", "sre_constants", "sre_parse",
            "ssl", "stat", "statistics", "string", "stringprep", "struct", "subprocess", "sunau",
            "symtable", "sys", "sysconfig", "syslog", "tabnanny", "tarfile", "telnetlib", "tempfile",
            "termios", "textwrap", "this", "threading", "time", "timeit", "tkinter", "token",
            "tokenize", "trace", "traceback", "tracemalloc", "tty", "turtle", "turtledemo", "types",
            "typing", "unicodedata", "unittest", "urllib", "uu", "uuid", "venv", "warnings", "wave",
            "weakref", "webbrowser", "winreg", "winsound", "wsgiref", "xdrlib", "xml", "xmlrpc",
            "zipapp", "zipfile", "zipimport", "zlib", "zoneinfo",
        ),
    )
)
_DOOR_PROTECTED_STDLIB = frozenset({
    "asyncio", "builtins", "concurrent", "contextvars", "datetime",
    "importlib", "io", "os", "sys", "threading", "time",
})

VERSION = "pdd.door.v2"
LIMIT = 256 * 1024
MAX_SAFE_INT = 9_007_199_254_740_991
MAX_ERROR_MESSAGE_BYTES = 1024
MAX_ERROR_DETAILS_BYTES = 32 * 1024
MAX_HASHED_FILE_BYTES = 16 * 1024 * 1024
MAX_HASHED_FILES = 256
MAX_TOTAL_HASHED_BYTES = 32 * 1024 * 1024
MAX_JSON_DEPTH = 64
MAX_DECLARED_ERRORS = 256
MAX_SUBSTITUTIONS = 256
MAX_REENTRY_DEPTH = 16

RFC3339_UTC_RE = re.compile(
    r"\A(\d{4})-(\d{2})-(\d{2})[Tt](\d{2}):(\d{2}):(\d{2})(?:\.(\d{1,9}))?(?:[Zz]|[+-]00:00)\Z",
    re.ASCII,
)
IDENTIFIER_RE = re.compile(r"\A[a-zA-Z0-9][a-zA-Z0-9_.-]{0,127}\Z", re.ASCII)
ERROR_CODE_RE = re.compile(r"\A[a-zA-Z0-9_.-]{1,128}\Z", re.ASCII)
DOMAIN_CODE_RE = re.compile(r"\A[A-Z][A-Z0-9_]{0,127}\Z", re.ASCII)
PY_IDENT_RE = re.compile(r"\A[A-Za-z_][A-Za-z0-9_]{0,127}\Z", re.ASCII)
HEX64_RE = re.compile(r"\A[0-9a-fA-F]{64}\Z", re.ASCII)
SAFE_ID_TOKEN_RE = re.compile(r"\A[1-9][0-9]{0,15}\Z", re.ASCII)
RESERVED_IDENTIFIERS = frozenset({"constructor", "prototype", "__proto__"})
DB_RETURN_SHAPES = frozenset({
    "rows", "row", "tuples", "tuple", "scalar",
    "columns", "row_count", "changes", "last_insert_id",
    "none", "raw",
})

POSIX_ERRNO_CODES = frozenset(
    {
        "E2BIG", "EACCES", "EADDRINUSE", "EADDRNOTAVAIL", "EAFNOSUPPORT", "EAGAIN",
        "EALREADY", "EBADF", "EBADMSG", "EBUSY", "ECANCELED", "ECHILD", "ECONNABORTED",
        "ECONNREFUSED", "ECONNRESET", "EDEADLK", "EDESTADDRREQ", "EDOM", "EDQUOT",
        "EEXIST", "EFAULT", "EFBIG", "EHOSTDOWN", "EHOSTUNREACH", "EIDRM", "EILSEQ",
        "EINPROGRESS", "EINTR", "EINVAL", "EIO", "EISCONN", "EISDIR", "ELOOP", "EMFILE",
        "EMLINK", "EMSGSIZE", "EMULTIHOP", "ENAMETOOLONG", "ENETDOWN", "ENETRESET",
        "ENETUNREACH", "ENFILE", "ENOBUFS", "ENODATA", "ENODEV", "ENOENT", "ENOEXEC",
        "ENOLCK", "ENOLINK", "ENOMEM", "ENOMSG", "ENOPROTOOPT", "ENOSPC", "ENOSR",
        "ENOSTR", "ENOSYS", "ENOTBLK", "ENOTCONN", "ENOTDIR", "ENOTEMPTY", "ENOTRECOVERABLE",
        "ENOTSOCK", "ENOTSUP", "ENOTTY", "ENXIO", "EOPNOTSUPP", "EOVERFLOW", "EOWNERDEAD",
        "EPERM", "EPFNOSUPPORT", "EPIPE", "EPROTO", "EPROTONOSUPPORT", "EPROTOTYPE",
        "ERANGE", "EREMOTE", "EROFS", "ESHUTDOWN", "ESOCKTNOSUPPORT", "ESPIPE", "ESRCH",
        "ESTALE", "ETIME", "ETIMEDOUT", "ETOOMANYREFS", "ETXTBSY", "EUSERS", "EWOULDBLOCK",
        "EXDEV", "MODULE_NOT_FOUND",
    }
)

HARD_SYSTEM_EXCEPTION_TYPES = (
    OSError,
    TypeError,
    SyntaxError,
    NameError,
    AttributeError,
    ZeroDivisionError,
    MemoryError,
    ImportError,
    RecursionError,
    SystemError,
    UnicodeError,
    ArithmeticError,
    EOFError,
    AssertionError,
    BufferError,
    ReferenceError,
    asyncio.CancelledError,
)

SYSTEM_EXCEPTION_TYPES = HARD_SYSTEM_EXCEPTION_TYPES + (
    LookupError,
    RuntimeError,
    StopIteration,
    StopAsyncIteration,
    Warning,
    GeneratorExit,
)

_UNSET = object()
_EOF = object()
_ACTIVE_CALL_CTX = contextvars.ContextVar("_pdd_active_call", default=None)


class _ProtocolError(Exception):
    def __init__(self, code: str = "door-invalid-frame"):
        super().__init__(code)
        self.code = code


class DoorDeclaredError(Exception):
    def __init__(self, code: str, message: 'str | None' = None, *, declared: bool = True, details=None):
        super().__init__(message if message is not None else code)
        self.code = code
        self.declared = declared
        self.details = details


def require_frame(condition: bool) -> None:
    if not condition:
        raise _ProtocolError("door-invalid-frame")


def shape(value, *keys: str) -> bool:
    return isinstance(value, dict) and len(value) == len(keys) and all(k in value for k in keys)


def is_safe_positive_int(val) -> bool:
    return type(val) is int and 1 <= val <= MAX_SAFE_INT


def is_valid_error_code(code) -> bool:
    return isinstance(code, str) and bool(ERROR_CODE_RE.match(code))


def is_valid_identifier(name) -> bool:
    return (
        isinstance(name, str)
        and bool(IDENTIFIER_RE.match(name))
        and name not in RESERVED_IDENTIFIERS
    )


def is_safe_relative_path(rel) -> bool:
    if not isinstance(rel, str) or not rel or len(rel) > 1024 or "\x00" in rel:
        return False
    if rel.startswith("/") or rel.startswith("\\") or rel.endswith("/") or rel.endswith("\\"):
        return False
    if re.match(r"^[a-zA-Z]:", rel):
        return False
    parts = re.split(r"[/\\]", rel)
    if any(p in ("", "..") for p in parts):
        return False
    return any(p != "." for p in parts)


def is_contained_in(root: str, target: str) -> bool:
    try:
        rel = os.path.relpath(target, root)
    except ValueError:
        return False
    if rel == ".":
        return False
    return rel != ".." and not rel.startswith(".." + os.sep) and not os.path.isabs(rel)


def is_contained_or_equal(root: str, target: str) -> bool:
    return target == root or is_contained_in(root, target)


def module_name_from_file(rel_file: str) -> str:
    parts = [p for p in rel_file.replace("\\", "/").split("/") if p and p != "."]
    norm = "/".join(parts)
    if norm.endswith("/__init__.py"):
        norm = norm[: -len("/__init__.py")]
    elif norm == "__init__.py":
        norm = "__init__"
    elif norm.endswith(".py"):
        norm = norm[: -len(".py")]
    return norm.replace("/", ".")


def truncate_utf8_bytes(text: str, max_bytes: int) -> str:
    encoded = text.encode("utf-8")
    if len(encoded) <= max_bytes:
        return text
    out = []
    used = 0
    for ch in text:
        b = len(ch.encode("utf-8"))
        if used + b > max_bytes:
            break
        out.append(ch)
        used += b
    return "".join(out)


def bounded_json_dumps(root, max_bytes: int, *, coerce_non_finite: bool = False) -> 'str | None':
    parts = []
    used = 0
    active = set()

    def append(chunk: str) -> bool:
        nonlocal used
        n = len(chunk.encode("utf-8"))
        if used + n > max_bytes:
            return False
        used += n
        parts.append(chunk)
        return True

    def encode_str(s: str) -> bool:
        if len(s) > max_bytes:
            return False
        return append(json.dumps(s, ensure_ascii=False))

    def walk(val, depth: int) -> bool:
        if depth > MAX_JSON_DEPTH:
            return False
        if val is None:
            return append("null")
        if type(val) is bool:
            return append("true" if val else "false")
        if type(val) is int:
            return append(str(val))
        if type(val) is float:
            if not math.isfinite(val):
                return append("null") if coerce_non_finite else False
            return append(json.dumps(val))
        if isinstance(val, str):
            return encode_str(val)
        if isinstance(val, (list, tuple)):
            obj_id = id(val)
            if obj_id in active:
                return False
            active.add(obj_id)
            try:
                if not append("["):
                    return False
                for i, item in enumerate(val):
                    if i > 0 and not append(","):
                        return False
                    if not walk(item, depth + 1):
                        return False
                return append("]")
            finally:
                active.remove(obj_id)
        if isinstance(val, dict):
            obj_id = id(val)
            if obj_id in active:
                return False
            active.add(obj_id)
            try:
                if not append("{"):
                    return False
                first = True
                for k, v in val.items():
                    if not isinstance(k, str):
                        return False
                    if not first and not append(","):
                        return False
                    first = False
                    if not encode_str(k) or not append(":") or not walk(v, depth + 1):
                        return False
                return append("}")
            finally:
                active.remove(obj_id)
        return False

    if not walk(root, 0):
        return None
    return "".join(parts)


def sanitize_error_details(details):
    if details is None:
        return None
    serialized = bounded_json_dumps(details, MAX_ERROR_DETAILS_BYTES)
    if serialized is None:
        return None
    try:
        return json.loads(serialized)
    except Exception:
        return None


def validate_envelope_json(line: str) -> None:
    """Reject duplicate top-level envelope keys and non-canonical/unsafe `id` tokens."""
    i = 0
    n = len(line)

    def skip_ws() -> None:
        nonlocal i
        while i < n and line[i] in " \t\r\n":
            i += 1

    def read_string() -> str:
        nonlocal i
        require_frame(i < n and line[i] == '"')
        start = i
        i += 1
        while i < n:
            ch = line[i]
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                i += 1
                try:
                    return json.loads(line[start:i])
                except Exception:
                    raise _ProtocolError("door-invalid-frame")
            i += 1
        raise _ProtocolError("door-invalid-frame")

    def skip_value() -> None:
        nonlocal i
        skip_ws()
        require_frame(i < n)
        ch = line[i]
        if ch == '"':
            read_string()
            return
        if ch in "{[":
            depth = 0
            while i < n:
                c = line[i]
                if c == '"':
                    read_string()
                    continue
                if c in "{[":
                    depth += 1
                elif c in "}]":
                    depth -= 1
                    i += 1
                    if depth == 0:
                        return
                    continue
                i += 1
            raise _ProtocolError("door-invalid-frame")
        while i < n and line[i] not in ",}] \t\r\n":
            i += 1

    skip_ws()
    if i >= n or line[i] != "{":
        return
    i += 1
    seen = set()
    skip_ws()
    if i < n and line[i] == "}":
        return
    while i < n:
        skip_ws()
        key = read_string()
        require_frame(key not in seen)
        seen.add(key)
        skip_ws()
        require_frame(i < n and line[i] == ":")
        i += 1
        skip_ws()
        if key == "id":
            tok_start = i
            skip_value()
            raw_tok = line[tok_start:i].strip()
            require_frame(bool(SAFE_ID_TOKEN_RE.match(raw_tok)) and int(raw_tok) <= MAX_SAFE_INT)
        else:
            skip_value()
        skip_ws()
        if i < n and line[i] == ",":
            i += 1
            continue
        if i < n and line[i] == "}":
            return
        raise _ProtocolError("door-invalid-frame")


def _reject_non_finite(_val: str):
    raise _ProtocolError("door-invalid-frame")


def parse_frame_json(line: str):
    validate_envelope_json(line)
    try:
        parsed = json.loads(line, parse_constant=_reject_non_finite)
    except Exception:
        raise _ProtocolError("door-invalid-frame")
    if isinstance(parsed, dict) and "id" in parsed:
        require_frame(is_safe_positive_int(parsed["id"]))
    return parsed


def parse_strict_utc_rfc3339(iso_string: str) -> 'tuple[_dt_mod.datetime, int]':
    require_frame(isinstance(iso_string, str))
    m = RFC3339_UTC_RE.match(iso_string)
    require_frame(m is not None)
    year, month, day, hour, minute, second = (int(m.group(k)) for k in range(1, 7))
    frac = m.group(7) or ""
    nanos = int(frac[:9].ljust(9, "0")) if frac else 0
    micros = nanos // 1000
    require_frame(1 <= month <= 12 and 0 <= hour <= 23 and 0 <= minute <= 59 and 0 <= second <= 59)
    try:
        dt = _dt_mod.datetime(year, month, day, hour, minute, second, micros, tzinfo=_dt_mod.timezone.utc)
    except ValueError:
        raise _ProtocolError("door-invalid-frame")
    epoch = _dt_mod.datetime(1970, 1, 1, tzinfo=_dt_mod.timezone.utc)
    delta = dt - epoch
    whole_secs = delta.days * 86400 + delta.seconds
    epoch_ns = whole_secs * 1_000_000_000 + nanos
    return dt, epoch_ns


def _prev_float_toward_neg_inf(x: float) -> float:
    if not math.isfinite(x):
        return x
    if x == 0.0:
        return -struct.unpack(">d", struct.pack(">Q", 1))[0]
    bits = struct.unpack(">Q", struct.pack(">d", x))[0]
    bits = bits - 1 if x > 0.0 else bits + 1
    return struct.unpack(">d", struct.pack(">Q", bits))[0]


def install_fixed_clock(iso_string: str):
    orig_time = _time_mod.time
    orig_time_ns = _time_mod.time_ns
    orig_clock_gettime = getattr(_time_mod, "clock_gettime", None)
    orig_clock_gettime_ns = getattr(_time_mod, "clock_gettime_ns", None)
    realtime_clk = getattr(_time_mod, "CLOCK_REALTIME", None)
    orig_gmtime = _time_mod.gmtime
    orig_localtime = _time_mod.localtime
    orig_mktime = _time_mod.mktime
    orig_asctime = _time_mod.asctime
    orig_ctime = _time_mod.ctime
    orig_strftime = _time_mod.strftime
    orig_date = _dt_mod.date
    orig_datetime = _dt_mod.datetime

    utc_epoch = orig_datetime(1970, 1, 1, tzinfo=_dt_mod.timezone.utc)

    def _utc_dt_from_ts(ts):
        if isinstance(ts, bool) or not isinstance(ts, (int, float)):
            raise TypeError("an integer or float is required")
        if not math.isfinite(ts):
            raise ValueError("timestamp out of range")
        # Pure-Python epoch arithmetic avoids Windows CRT negative-timestamp EINVAL/OSError.
        return utc_epoch + _dt_mod.timedelta(seconds=float(ts))

    _EPOCH_ORDINAL = orig_date(1970, 1, 1).toordinal()

    def _utc_timegm(t):
        year, month, day, hour, minute, second = t[:6]
        days = orig_date(year, month, 1).toordinal() - _EPOCH_ORDINAL + day - 1
        hours = days * 24 + hour
        minutes = hours * 60 + minute
        return float(minutes * 60 + second)

    def _utc_struct_from_dt(dt):
        tt = dt.timetuple()
        return _time_mod.struct_time(
            (
                tt.tm_year, tt.tm_mon, tt.tm_mday,
                tt.tm_hour, tt.tm_min, tt.tm_sec,
                tt.tm_wday, tt.tm_yday, 0,
            ),
            {"tm_zone": "UTC", "tm_gmtoff": 0},
        )

    def _utc_struct_from_ts(ts):
        if isinstance(ts, bool) or not isinstance(ts, (int, float)):
            raise TypeError("an integer or float is required")
        if not math.isfinite(ts):
            raise ValueError("timestamp out of range")
        whole = math.floor(ts)
        return _utc_struct_from_dt(utc_epoch + _dt_mod.timedelta(seconds=whole))

    fixed_dt, fixed_ns = parse_strict_utc_rfc3339(iso_string)
    fixed_whole_s = fixed_ns // 1_000_000_000
    fixed_rem_ns = fixed_ns - (fixed_whole_s * 1_000_000_000)
    fixed_s = fixed_whole_s + (fixed_rem_ns / 1_000_000_000.0)
    has_sub_us = (fixed_rem_ns % 1000) != 0
    for _ in range(8):
        dt_from_s = _utc_dt_from_ts(fixed_s)
        if (
            math.floor(fixed_s) <= fixed_whole_s
            and dt_from_s.date() <= fixed_dt.date()
            and (dt_from_s <= fixed_dt or has_sub_us)
        ):
            break
        fixed_s = _prev_float_toward_neg_inf(fixed_s)
    if _utc_dt_from_ts(fixed_s).date() > fixed_dt.date():
        fixed_s = fixed_whole_s + (fixed_dt.microsecond / 1_000_000.0)
        for _ in range(8):
            if math.floor(fixed_s) <= fixed_whole_s and _utc_dt_from_ts(fixed_s) <= fixed_dt:
                break
            fixed_s = _prev_float_toward_neg_inf(fixed_s)
    fixed_naive = fixed_dt.replace(tzinfo=None)
    fixed_utc_struct = _utc_struct_from_dt(fixed_dt)

    # Preserve isinstance/issubclass semantics across original C date/datetime objects,
    # datetime-is-a-date checks, and fixed subclasses without widening unrelated subclasses.
    class _FixedDateMeta(type):
        def __instancecheck__(cls, inst):
            if cls is _FixedDate:
                return isinstance(inst, orig_date)
            return type.__instancecheck__(cls, inst)

        def __subclasscheck__(cls, sub):
            if cls is _FixedDate:
                return issubclass(sub, orig_date)
            return type.__subclasscheck__(cls, sub)

    class _FixedDateTimeMeta(type):
        def __instancecheck__(cls, inst):
            if cls is _FixedDateTime:
                return isinstance(inst, orig_datetime)
            return type.__instancecheck__(cls, inst)

        def __subclasscheck__(cls, sub):
            if cls is _FixedDateTime:
                return issubclass(sub, orig_datetime)
            return type.__subclasscheck__(cls, sub)

    class _FixedDate(orig_date, metaclass=_FixedDateMeta):
        @classmethod
        def today(cls):
            return cls(fixed_dt.year, fixed_dt.month, fixed_dt.day)

        @classmethod
        def fromtimestamp(cls, timestamp):
            dt = _utc_dt_from_ts(math.floor(float(timestamp)))
            return cls(dt.year, dt.month, dt.day)

    class _FixedDateTime(orig_datetime, metaclass=_FixedDateTimeMeta):
        def timestamp(self):
            base = (
                orig_datetime(
                    self.year, self.month, self.day,
                    self.hour, self.minute, self.second,
                    self.microsecond, tzinfo=_dt_mod.timezone.utc,
                )
                if self.tzinfo is None
                else orig_datetime.astimezone(self, _dt_mod.timezone.utc)
            )
            return (base - utc_epoch).total_seconds()

        def astimezone(self, tz=None):
            base = self if self.tzinfo is not None else self.replace(tzinfo=_dt_mod.timezone.utc)
            target_tz = _dt_mod.timezone.utc if tz is None else tz
            return orig_datetime.astimezone(base, target_tz)

        @classmethod
        def now(cls, tz=None):
            if tz is None:
                return cls(
                    fixed_naive.year, fixed_naive.month, fixed_naive.day,
                    fixed_naive.hour, fixed_naive.minute, fixed_naive.second,
                    fixed_naive.microsecond,
                )
            converted = fixed_dt.astimezone(tz)
            return cls(
                converted.year, converted.month, converted.day,
                converted.hour, converted.minute, converted.second,
                converted.microsecond, tzinfo=converted.tzinfo, fold=converted.fold,
            )

        @classmethod
        def utcnow(cls):
            return cls(
                fixed_naive.year, fixed_naive.month, fixed_naive.day,
                fixed_naive.hour, fixed_naive.minute, fixed_naive.second,
                fixed_naive.microsecond,
            )

        @classmethod
        def today(cls):
            return cls.now(None)

        @classmethod
        def fromtimestamp(cls, timestamp, tz=None):
            dt = _utc_dt_from_ts(timestamp)
            if tz is None:
                return cls(
                    dt.year, dt.month, dt.day,
                    dt.hour, dt.minute, dt.second,
                    dt.microsecond,
                )
            converted = orig_datetime.astimezone(dt, tz)
            return cls(
                converted.year, converted.month, converted.day,
                converted.hour, converted.minute, converted.second,
                converted.microsecond, tzinfo=converted.tzinfo, fold=converted.fold,
            )

        @classmethod
        def utcfromtimestamp(cls, timestamp):
            dt = _utc_dt_from_ts(timestamp)
            return cls(
                dt.year, dt.month, dt.day,
                dt.hour, dt.minute, dt.second,
                dt.microsecond,
            )

    had_tz = "TZ" in os.environ
    orig_tz = os.environ.get("TZ")
    orig_tzname = _time_mod.tzname
    orig_timezone = _time_mod.timezone
    orig_altzone = _time_mod.altzone
    orig_daylight = _time_mod.daylight
    has_tzset = hasattr(_time_mod, "tzset")
    if has_tzset:
        os.environ["TZ"] = "UTC"
        _time_mod.tzset()

    _time_mod.tzname = ("UTC", "UTC")
    _time_mod.timezone = 0
    _time_mod.altzone = 0
    _time_mod.daylight = 0
    _time_mod.time = lambda: fixed_s
    _time_mod.time_ns = lambda: fixed_ns
    if realtime_clk is not None and orig_clock_gettime is not None:
        _time_mod.clock_gettime = lambda clk_id: fixed_s if clk_id == realtime_clk else orig_clock_gettime(clk_id)
    if realtime_clk is not None and orig_clock_gettime_ns is not None:
        _time_mod.clock_gettime_ns = lambda clk_id: fixed_ns if clk_id == realtime_clk else orig_clock_gettime_ns(clk_id)
    _time_mod.gmtime = lambda secs=None: fixed_utc_struct if secs is None else _utc_struct_from_ts(secs)
    # Deterministic UTC calendar for localtime/mktime/asctime/ctime/strftime so tests never vary by machine TZ.
    _time_mod.localtime = lambda secs=None: fixed_utc_struct if secs is None else _utc_struct_from_ts(secs)
    _time_mod.mktime = _utc_timegm
    _time_mod.asctime = lambda t=None: orig_asctime(fixed_utc_struct if t is None else t)
    _time_mod.ctime = lambda secs=None: orig_asctime(fixed_utc_struct if secs is None else _utc_struct_from_ts(secs))
    _time_mod.strftime = lambda fmt, t=None: orig_strftime(
        fmt, fixed_utc_struct if t is None else t
    )
    _dt_mod.date = _FixedDate
    _dt_mod.datetime = _FixedDateTime

    def restore():
        _time_mod.time = orig_time
        _time_mod.time_ns = orig_time_ns
        if orig_clock_gettime is not None:
            _time_mod.clock_gettime = orig_clock_gettime
        if orig_clock_gettime_ns is not None:
            _time_mod.clock_gettime_ns = orig_clock_gettime_ns
        _time_mod.gmtime = orig_gmtime
        _time_mod.localtime = orig_localtime
        _time_mod.mktime = orig_mktime
        _time_mod.asctime = orig_asctime
        _time_mod.ctime = orig_ctime
        _time_mod.strftime = orig_strftime
        _dt_mod.date = orig_date
        _dt_mod.datetime = orig_datetime
        if has_tzset:
            if had_tz and orig_tz is not None:
                os.environ["TZ"] = orig_tz
            else:
                os.environ.pop("TZ", None)
            _time_mod.tzset()
        _time_mod.tzname = orig_tzname
        _time_mod.timezone = orig_timezone
        _time_mod.altzone = orig_altzone
        _time_mod.daylight = orig_daylight

    return restore


def is_system_or_runtime_error(
    exc: BaseException,
    effective_code: 'str | None',
    *,
    matched_by_class: bool = False,
) -> bool:
    if getattr(exc, "declared", None) is False and not getattr(exc, "_pdd_declared_omitted", False):
        return True
    if not is_valid_error_code(effective_code):
        return True
    assert effective_code is not None
    if effective_code.startswith("door-"):
        return True
    errno_val = getattr(exc, "errno", None)
    if isinstance(errno_val, (int, float)) and not isinstance(errno_val, bool):
        return True
    port_val = getattr(exc, "port", None)
    if (
        isinstance(getattr(exc, "syscall", None), str)
        or isinstance(getattr(exc, "path", None), str)
        or isinstance(getattr(exc, "dest", None), str)
        or isinstance(getattr(exc, "address", None), str)
        or (isinstance(port_val, (int, float)) and not isinstance(port_val, bool))
    ):
        return True
    if (
        effective_code.startswith("ERR_")
        or effective_code.startswith("UV_")
        or effective_code.startswith("EAI_")
        or effective_code.startswith("SQLITE_")
        or effective_code in POSIX_ERRNO_CODES
    ):
        return True
    if isinstance(exc, HARD_SYSTEM_EXCEPTION_TYPES):
        return True
    if not matched_by_class and isinstance(exc, SYSTEM_EXCEPTION_TYPES):
        return True
    if matched_by_class and type(exc).__module__ == "builtins":
        return True
    return False


def sanitize_application_error(
    exc: BaseException,
    declared_codes: 'set[str]',
    route_error_classes: 'list[tuple[type, str]]',
) -> dict:
    resolved_code = None
    matched_by_class = False
    matches = [
        (cls, mapped_code)
        for cls, mapped_code in route_error_classes
        if isinstance(cls, type) and isinstance(exc, cls)
    ]
    if matches:
        most_derived = [
            (cls, mapped_code)
            for cls, mapped_code in matches
            if not any(
                other is not cls and issubclass(other, cls)
                for other, _ in matches
            )
        ]
        candidates = most_derived or matches
        exc_code = getattr(exc, "code", None)
        exact = next((m for m in candidates if isinstance(exc_code, str) and m[1] == exc_code), None)
        resolved_code = (exact or candidates[0])[1]
        matched_by_class = True

    if resolved_code is None:
        exc_code = getattr(exc, "code", None)
        exc_declared = getattr(exc, "declared", None) is True
        if (
            isinstance(exc_code, str)
            and is_valid_error_code(exc_code)
            and (exc_declared or exc_code in declared_codes)
        ):
            resolved_code = exc_code
        elif exc_code is None and not isinstance(exc, SYSTEM_EXCEPTION_TYPES):
            try:
                fallback_msg = str(exc)
            except (Exception, asyncio.CancelledError):
                return {"code": "door-application-error"}
            if is_valid_error_code(fallback_msg) and fallback_msg in declared_codes:
                resolved_code = fallback_msg

    if resolved_code is None or is_system_or_runtime_error(exc, resolved_code, matched_by_class=matched_by_class):
        return {"code": "door-application-error"}

    payload = {"code": resolved_code}
    try:
        explicit_msg = getattr(exc, "message", None)
        if isinstance(explicit_msg, str) and explicit_msg:
            raw_msg = explicit_msg
        elif (
            isinstance(exc, KeyError)
            and type(exc).__str__ is KeyError.__str__
            and len(exc.args) == 1
            and isinstance(exc.args[0], str)
        ):
            raw_msg = exc.args[0]
        else:
            raw_msg = str(exc)
    except (Exception, asyncio.CancelledError):
        return {"code": "door-application-error"}
    msg = raw_msg.replace("\x00", "")
    if msg and msg != resolved_code:
        clean_msg = truncate_utf8_bytes(msg, MAX_ERROR_MESSAGE_BYTES)
        if clean_msg and clean_msg != resolved_code:
            payload["message"] = clean_msg
    details = sanitize_error_details(getattr(exc, "details", None))
    if details is not None:
        payload["details"] = details
    return payload


def is_safe_error_object(err) -> bool:
    if not isinstance(err, dict):
        return False
    allowed = {"code", "declared", "message", "details"}
    if not set(err.keys()).issubset(allowed):
        return False
    if not is_valid_error_code(err.get("code")):
        return False
    if "declared" in err and type(err["declared"]) is not bool:
        return False
    if "message" in err and not isinstance(err["message"], str):
        return False
    return True


def validate_db_returns(raw_returns) -> dict:
    require_frame(isinstance(raw_returns, dict) and len(raw_returns) <= MAX_SUBSTITUTIONS)
    clean = {}
    for fn_name, shape_spec in raw_returns.items():
        require_frame(
            isinstance(fn_name, str)
            and 0 < len(fn_name) <= 256
            and "\x00" not in fn_name
            and fn_name not in RESERVED_IDENTIFIERS
        )
        if isinstance(shape_spec, str):
            require_frame(shape_spec in DB_RETURN_SHAPES)
            clean[fn_name] = shape_spec
        elif isinstance(shape_spec, dict):
            require_frame(1 <= len(shape_spec) <= 32)
            clean_fields = {}
            for field_name, field_shape in shape_spec.items():
                require_frame(
                    isinstance(field_name, str)
                    and 0 < len(field_name) <= 128
                    and "\x00" not in field_name
                    and field_name not in RESERVED_IDENTIFIERS
                )
                require_frame(isinstance(field_shape, str) and field_shape in DB_RETURN_SHAPES)
                clean_fields[field_name] = field_shape
            clean[fn_name] = clean_fields
        else:
            require_frame(False)
    return clean


def validate_one_substitution(sub) -> dict:
    require_frame(isinstance(sub, dict))
    require_frame(set(sub.keys()).issubset({"kind", "prompt", "resource", "returns"}))
    kind = sub.get("kind")
    if kind == "prompt":
        prompt = sub.get("prompt")
        require_frame(isinstance(prompt, str) and 0 < len(prompt) <= 512 and "\x00" not in prompt)
        require_frame(sub.get("resource") is None)
        require_frame(sub.get("returns") is None)
        return {"kind": "prompt", "prompt": prompt}
    if kind == "database":
        resource = sub.get("resource")
        require_frame(is_valid_identifier(resource))
        require_frame(sub.get("prompt") is None)
        out = {"kind": "database", "resource": resource}
        if "returns" in sub and sub["returns"] is not None:
            out["returns"] = validate_db_returns(sub["returns"])
        return out
    raise _ProtocolError("door-invalid-frame")


def validate_declared_errors(setup: dict) -> 'set[str]':
    raw = setup.get("declared_errors")
    if raw is None:
        return set()
    require_frame(isinstance(raw, list) and len(raw) <= MAX_DECLARED_ERRORS)
    out = set()
    for code in raw:
        require_frame(is_valid_error_code(code) and not code.startswith("door-"))
        out.add(code)
    return out


def validate_substitutions(setup: dict) -> 'dict[str, dict]':
    raw = setup.get("substitutions")
    if raw is None:
        return {}
    require_frame(isinstance(raw, dict) and len(raw) <= MAX_SUBSTITUTIONS)
    out = {}
    for spec, sub in raw.items():
        require_frame(isinstance(spec, str) and 0 < len(spec) <= 512 and "\x00" not in spec)
        out[spec] = validate_one_substitution(sub)
    return out


def validate_imports(setup: dict) -> 'dict[str, str]':
    raw = setup.get("imports")
    if raw is None:
        return {}
    require_frame(isinstance(raw, dict) and len(raw) <= MAX_SUBSTITUTIONS)
    out = {}
    for spec, target in raw.items():
        require_frame(isinstance(spec, str) and 0 < len(spec) <= 512 and "\x00" not in spec)
        require_frame(isinstance(target, str) and 0 < len(target) <= 1024 and "\x00" not in target)
        out[spec] = target
    return out


def read_regular_file_bounded(path: str, max_bytes: int) -> 'bytes | None':
    try:
        st = os.stat(path)
    except OSError:
        return None
    if not stat.S_ISREG(st.st_mode) or st.st_size > max_bytes:
        return None
    try:
        with open(path, "rb") as f:
            data = f.read(max_bytes + 1)
    except OSError:
        return None
    if len(data) > max_bytes:
        return None
    return data


def verify_file_hashes(setup, real_root):
    raw = setup.get("file_hashes")
    if raw is None:
        return True, None, None
    require_frame(isinstance(raw, dict))
    if not raw or len(raw) > MAX_HASHED_FILES:
        return False, None, None
    pinned = {}
    digests = {}
    lexical_to_real = {}
    total_bytes = 0
    for rel_path, expected in raw.items():
        require_frame(isinstance(rel_path, str) and len(rel_path) > 0 and "\x00" not in rel_path)
        require_frame(isinstance(expected, str) and bool(HEX64_RE.match(expected)))
        if not is_safe_relative_path(rel_path):
            return False, None, None
        lexical = os.path.normpath(os.path.join(real_root, rel_path))
        if not is_contained_in(real_root, lexical):
            return False, None, None
        real_target = os.path.realpath(lexical)
        if not is_contained_in(real_root, real_target):
            return False, None, None
        if real_target in digests:
            if digests[real_target] != expected.lower():
                return False, None, None
        else:
            data = read_regular_file_bounded(real_target, MAX_HASHED_FILE_BYTES)
            if data is None:
                return False, None, None
            total_bytes += len(data)
            if total_bytes > MAX_TOTAL_HASHED_BYTES:
                return False, None, None
            digest = hashlib.sha256(data).hexdigest().lower()
            if digest != expected.lower():
                return False, None, None
            pinned[real_target] = data
            digests[real_target] = digest
        lexical_to_real[lexical] = real_target
        lexical_to_real.setdefault(real_target, real_target)
    return True, pinned, lexical_to_real


class _PinnedSourceLoader(importlib.abc.Loader):
    def __init__(
        self,
        source_bytes: bytes,
        real_path: str,
        lexical_path: str,
        is_pkg: bool,
        raise_hash_violation,
        verified_paths: 'set[str] | None' = None,
        loaded_by_real_path: 'dict[str, types.ModuleType] | None' = None,
    ):
        self._source_bytes = source_bytes
        self._real_path = real_path
        self._lexical_path = lexical_path
        self._is_pkg = is_pkg
        self._raise_hash_violation = raise_hash_violation
        self._verified_paths = verified_paths
        self._loaded_by_real_path = loaded_by_real_path

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        # Verify the lexical path has not been symlink-swapped after setup.
        if os.path.lexists(self._lexical_path):
            live_real = os.path.realpath(self._lexical_path)
            if live_real != self._real_path:
                self._raise_hash_violation()
        module.__file__ = self._real_path
        if self._is_pkg:
            module.__path__ = [os.path.dirname(self._real_path)]
            module.__package__ = module.__name__
        if self._verified_paths is not None:
            self._verified_paths.add(self._real_path)
        prev_loaded = (
            self._loaded_by_real_path.get(self._real_path)
            if self._loaded_by_real_path is not None
            else None
        )
        if self._loaded_by_real_path is not None:
            self._loaded_by_real_path[self._real_path] = module
        try:
            code = compile(self._source_bytes, self._real_path, "exec", dont_inherit=True)
            exec(code, module.__dict__)
        except BaseException:
            if self._loaded_by_real_path is not None:
                if prev_loaded is None:
                    self._loaded_by_real_path.pop(self._real_path, None)
                else:
                    self._loaded_by_real_path[self._real_path] = prev_loaded
            raise


class _SwappedModuleLoader(importlib.abc.Loader):
    def __init__(self, module_obj: 'types.ModuleType'):
        self._module_obj = module_obj
        self._orig_name = getattr(module_obj, "__name__", None)

    def create_module(self, spec):
        return self._module_obj

    def exec_module(self, module):
        if self._orig_name:
            module.__name__ = self._orig_name
        return None


class _AliasModuleLoader(importlib.abc.Loader):
    """Returns an already-initialized module object without clobbering its original __spec__."""

    def __init__(self, module_obj: 'types.ModuleType'):
        self._module_obj = module_obj
        self._orig_spec = getattr(module_obj, "__spec__", None)

    def create_module(self, spec):
        return self._module_obj

    def exec_module(self, module):
        if self._orig_spec is not None:
            module.__spec__ = self._orig_spec
        return None


class _DoorMetaPathFinder(importlib.abc.MetaPathFinder):
    def __init__(
        self,
        real_root: str,
        search_dirs: 'list[str]',
        pinned_sources: 'dict[str, bytes] | None',
        pinned_lexical_to_real: 'dict[str, str] | None',
        swapped_modules: 'dict[str, types.ModuleType]',
        swapped_real_paths: 'dict[str, str]',
        swapped_lexical_to_real: 'dict[str, str]',
        import_aliases: 'dict[str, str]',
        allowed_namespace_pkgs: 'set[str]',
        raise_hash_violation,
        load_canonical_file,
        verified_paths: 'set[str]',
        loaded_by_real_path: 'dict[str, types.ModuleType]',
    ):
        self._real_root = real_root
        self._search_dirs = search_dirs
        self._pinned = pinned_sources
        self._pinned_lexical = pinned_lexical_to_real
        self._swapped = swapped_modules
        self._swapped_real_paths = swapped_real_paths
        self._swapped_lexical = swapped_lexical_to_real
        self._aliases = import_aliases
        self._allowed_ns_pkgs = allowed_namespace_pkgs
        self._raise_hash_violation = raise_hash_violation
        self._load_canonical_file = load_canonical_file
        self._verified_paths = verified_paths
        self._loaded_by_real_path = loaded_by_real_path
        self._non_source_suffixes = tuple(
            s for s in importlib.machinery.all_suffixes() if s != ".py"
        )
        self._resolving_aliases = set()

    def _is_in_root_interpreter_path(self, rp: str) -> bool:
        for pref in _INTERP_PREFIXES:
            if not is_contained_or_equal(self._real_root, pref):
                continue
            if rp == pref or rp.startswith(pref + os.sep):
                rel_in_pref = rp[len(pref):]
                parts = [p for p in rel_in_pref.split(os.sep) if p]
                if any(p in ("site-packages", "dist-packages") for p in parts):
                    return True
                if pref != self._real_root and parts and parts[0] in ("lib", "Lib", "lib64", "DLLs"):
                    return True
        return False

    def _is_stdlib_import_caller(self) -> bool:
        """Return True when the active import originates from stdlib or interpreter site-packages,
        not from user code inside `self._real_root`."""
        try:
            frame = sys._getframe(2)
        except (AttributeError, ValueError):
            return False
        while frame is not None:
            fname = frame.f_code.co_filename
            frame = frame.f_back
            if not isinstance(fname, str) or not fname:
                continue
            if fname.startswith("<frozen importlib") or fname.startswith("<frozen _"):
                continue
            norm_fn = fname.replace("\\", "/")
            if "/importlib/" in norm_fn or norm_fn.endswith("/importlib.py"):
                continue
            if fname.startswith("<"):
                continue
            real_f = os.path.realpath(os.path.abspath(fname))
            if _DOOR_SCRIPT_REALPATH and real_f == _DOOR_SCRIPT_REALPATH:
                continue
            if self._is_in_root_interpreter_path(real_f):
                return True
            return not is_contained_in(self._real_root, real_f)
        return False

    def _resolve_candidate(self, base_dir: str, rel_parts: 'list[str]') -> 'tuple[str | None, bool, bool]':
        """Returns (candidate_path, is_pkg, is_py_source)."""
        pkg_base = os.path.join(base_dir, *rel_parts)
        pkg_init = os.path.join(pkg_base, "__init__.py")
        if os.path.lexists(pkg_init):
            return pkg_init, True, True
        for suf in self._non_source_suffixes:
            alt_init = os.path.join(pkg_base, "__init__" + suf)
            if os.path.lexists(alt_init):
                return alt_init, True, False
        parent = os.path.join(base_dir, *rel_parts[:-1]) if len(rel_parts) > 1 else base_dir
        leaf = rel_parts[-1]
        mod_file = os.path.join(parent, leaf + ".py")
        if os.path.lexists(mod_file):
            return mod_file, False, True
        for suf in self._non_source_suffixes:
            alt_mod = os.path.join(parent, leaf + suf)
            if os.path.lexists(alt_mod):
                return alt_mod, False, False
        # Check verified setup-time pinned `__init__.py` snapshot BEFORE treating an existing
        # directory as a namespace package, so deleting a verified `__init__.py` after setup
        # still loads its pinned implementation rather than silently turning into a namespace pkg.
        if self._pinned_lexical is not None:
            norm_pkg_init = os.path.normpath(os.path.abspath(pkg_init))
            if norm_pkg_init in self._pinned_lexical:
                return norm_pkg_init, True, True
        if os.path.isdir(pkg_base) and not os.path.islink(pkg_base):
            return pkg_base, True, True
        # Fall back to verified setup-time pinned snapshots if a pinned file or package
        # directory was deleted after setup acknowledgment (matches door-v2-js.mjs).
        if self._pinned_lexical is not None:
            norm_mod_file = os.path.normpath(os.path.abspath(mod_file))
            if norm_mod_file in self._pinned_lexical:
                return norm_mod_file, False, True
            norm_pkg_prefix = os.path.normpath(os.path.abspath(pkg_base)) + os.sep
            if any(k.startswith(norm_pkg_prefix) for k in self._pinned_lexical):
                return os.path.normpath(os.path.abspath(pkg_base)), True, True
        return None, False, True

    def _lookup_swapped_for_alias(self, alias_target: str) -> 'types.ModuleType | None':
        if alias_target in self._swapped:
            return self._swapped[alias_target]
        derived = module_name_from_file(alias_target)
        if derived in self._swapped:
            return self._swapped[derived]
        norm_rel = alias_target[2:] if alias_target.startswith("./") else alias_target
        if is_safe_relative_path(norm_rel):
            lexical = os.path.normpath(os.path.join(self._real_root, norm_rel))
            if is_contained_in(self._real_root, lexical) and os.path.lexists(lexical):
                real_p = os.path.realpath(lexical)
                if real_p in self._swapped_real_paths:
                    mod_name = self._swapped_real_paths[real_p]
                    if mod_name in self._swapped:
                        return self._swapped[mod_name]
        return None

    def find_spec(self, fullname: str, path=None, target=None):
        if fullname in self._swapped:
            return importlib.machinery.ModuleSpec(fullname, _SwappedModuleLoader(self._swapped[fullname]))

        if fullname in self._aliases:
            alias_target = self._aliases[fullname]
            swapped_obj = self._lookup_swapped_for_alias(alias_target)
            if swapped_obj is not None:
                return importlib.machinery.ModuleSpec(fullname, _SwappedModuleLoader(swapped_obj))
            norm_alias = alias_target[2:] if alias_target.startswith("./") else alias_target
            if is_safe_relative_path(norm_alias):
                lexical = os.path.normpath(os.path.join(self._real_root, norm_alias))
                if not is_contained_in(self._real_root, lexical):
                    self._raise_hash_violation()
                if os.path.lexists(lexical):
                    real_p = os.path.realpath(lexical)
                    if not is_contained_in(self._real_root, real_p):
                        self._raise_hash_violation()
                    if self._pinned_lexical is not None:
                        if self._pinned_lexical.get(lexical) != real_p:
                            self._raise_hash_violation()
                elif self._pinned_lexical is not None and lexical in self._pinned_lexical:
                    real_p = self._pinned_lexical[lexical]
                    if not is_contained_in(self._real_root, real_p):
                        self._raise_hash_violation()
                else:
                    real_p = os.path.realpath(lexical)
                    if not is_contained_in(self._real_root, real_p):
                        self._raise_hash_violation()
                    if self._pinned_lexical is not None:
                        self._raise_hash_violation()
                if self._pinned is not None and real_p not in self._pinned:
                    self._raise_hash_violation()
                is_pkg = os.path.basename(real_p) == "__init__.py"
                if fullname in self._resolving_aliases:
                    # Support cyclic imports through a non-identity alias (e.g. shared_alias -> shared -> other -> shared_alias)
                    # by returning the already-registered in-progress canonical module from sys.modules.
                    canon_name = module_name_from_file(norm_alias)
                    if canon_name != fullname:
                        in_progress = sys.modules.get(canon_name)
                        if in_progress is None:
                            suffix = hashlib.sha256(real_p.encode("utf-8")).hexdigest()[:12]
                            in_progress = sys.modules.get(f"__pdd_door_file_{suffix}")
                        if in_progress is not None:
                            in_prog_file = getattr(in_progress, "__file__", None)
                            if isinstance(in_prog_file, str) and os.path.realpath(in_prog_file) == real_p:
                                return importlib.machinery.ModuleSpec(
                                    fullname,
                                    _AliasModuleLoader(in_progress),
                                    origin=real_p,
                                    is_package=is_pkg,
                                )
                else:
                    self._resolving_aliases.add(fullname)
                    try:
                        canonical_mod = self._load_canonical_file(norm_alias, real_p)
                    finally:
                        self._resolving_aliases.discard(fullname)
                    return importlib.machinery.ModuleSpec(
                        fullname,
                        _AliasModuleLoader(canonical_mod),
                        origin=real_p,
                        is_package=is_pkg,
                    )

        # Synthetic parent package when a child submodule is swapped.
        prefix = fullname + "."
        has_swapped_child = any(k.startswith(prefix) for k in self._swapped)

        rel_parts = fullname.split(".")
        # Never let a stray workspace file hijack an internal stdlib import
        # (e.g. `concurrent.futures.thread` importing `queue` when an unpinned `queue.py` exists).
        if (
            path is None
            and not has_swapped_child
            and rel_parts[0] in _STDLIB_MODULE_NAMES
            and self._is_stdlib_import_caller()
        ):
            return None
        candidate = None
        is_pkg = False
        is_py_source = True
        saw_project_pkg_dir = False
        if path is not None:
            leaf_parts = [rel_parts[-1]]
            for pkg_dir in path:
                if not isinstance(pkg_dir, str):
                    continue
                real_pkg_dir = os.path.realpath(os.path.abspath(pkg_dir))
                if self._is_in_root_interpreter_path(real_pkg_dir):
                    continue
                if is_contained_or_equal(self._real_root, real_pkg_dir):
                    saw_project_pkg_dir = True
                    candidate, is_pkg, is_py_source = self._resolve_candidate(real_pkg_dir, leaf_parts)
                    if candidate is not None:
                        break
            # If Python passed an explicit package __path__ whose entries all live outside the
            # project or inside an in-workspace interpreter/.venv, defer to standard finders.
            if candidate is None and not saw_project_pkg_dir and not has_swapped_child:
                return None
        if candidate is None:
            seen_bases = set()
            for base in self._search_dirs:
                if base in seen_bases or self._is_in_root_interpreter_path(base):
                    continue
                seen_bases.add(base)
                candidate, is_pkg, is_py_source = self._resolve_candidate(base, rel_parts)
                if candidate is not None:
                    break
        if candidate is None and path is None:
            for sp_entry in list(sys.path):
                if not isinstance(sp_entry, str):
                    continue
                real_sp = os.path.realpath(os.path.abspath(sp_entry or "."))
                if real_sp in seen_bases or self._is_in_root_interpreter_path(real_sp):
                    continue
                if is_contained_or_equal(self._real_root, real_sp):
                    seen_bases.add(real_sp)
                    candidate, is_pkg, is_py_source = self._resolve_candidate(real_sp, rel_parts)
                    if candidate is not None:
                        break

        if candidate is None:
            if has_swapped_child:
                spec = importlib.machinery.ModuleSpec(fullname, None, is_package=True)
                spec.submodule_search_locations = [os.path.join(self._real_root, *rel_parts)]
                return spec
            return None

        # Candidate exists inside workspace search dirs (or in verified setup-time pinned
        # snapshots if deleted after setup) — enforce strict containment and preserve
        # setup-time lexical-to-canonical file identity when pinned.
        cand_lex = os.path.normpath(os.path.abspath(candidate))
        cand_exists = os.path.lexists(cand_lex)
        is_deleted_pinned_dir = False
        if cand_exists:
            real_p = os.path.realpath(cand_lex)
        elif self._pinned_lexical is not None and cand_lex in self._pinned_lexical:
            real_p = self._pinned_lexical[cand_lex]
        elif (
            self._pinned_lexical is not None
            and is_pkg
            and not os.path.basename(cand_lex).startswith("__init__")
            and any(k.startswith(cand_lex + os.sep) for k in self._pinned_lexical)
        ):
            real_p = cand_lex
            is_deleted_pinned_dir = True
        else:
            real_p = os.path.realpath(cand_lex)
        if not is_contained_or_equal(self._real_root, real_p):
            self._raise_hash_violation()

        if self._pinned_lexical is not None:
            if cand_lex in self._pinned_lexical:
                if cand_exists and self._pinned_lexical[cand_lex] != real_p:
                    self._raise_hash_violation()
            elif cand_lex in self._swapped_lexical:
                if cand_exists and self._swapped_lexical[cand_lex] != real_p:
                    self._raise_hash_violation()
            elif not is_deleted_pinned_dir and not os.path.isdir(real_p):
                # Under pinning, never allow an unpinned lexical path (e.g. a newly created
                # symlink pointing to another pinned file) to borrow a verified entry, except
                # a non-symlink 0-byte package `__init__.py` validated below.
                if not (is_pkg and cand_lex.endswith("__init__.py") and not os.path.islink(cand_lex)):
                    self._raise_hash_violation()

        if real_p in self._swapped_real_paths:
            swapped_name = self._swapped_real_paths[real_p]
            if swapped_name in self._swapped:
                return importlib.machinery.ModuleSpec(
                    fullname, _SwappedModuleLoader(self._swapped[swapped_name])
                )

        if os.path.isdir(real_p) and not is_py_source:
            self._raise_hash_violation()

        if (is_deleted_pinned_dir or os.path.isdir(real_p)) and not os.path.basename(candidate).startswith("__init__"):
            # Only treat a bare workspace directory (no __init__.py) as a namespace package
            # if it owns a swapped/declared/pinned Python submodule — never shadow stdlib
            # modules like `csv`, `html`, `email`, `http`, `xml`, `test`, or `build`.
            if is_deleted_pinned_dir or has_swapped_child or fullname in self._allowed_ns_pkgs:
                spec = importlib.machinery.ModuleSpec(fullname, None, is_package=True)
                spec.submodule_search_locations = [real_p]
                return spec
            return None

        # Deduplicate module identity by canonical real path so importing the same file via
        # alternate search roots (e.g. `coupon` vs `pkg.coupon`) shares one module instance.
        if is_py_source and real_p in self._loaded_by_real_path:
            if self._pinned is not None and real_p not in self._verified_paths:
                self._raise_hash_violation()
            return importlib.machinery.ModuleSpec(
                fullname,
                _AliasModuleLoader(self._loaded_by_real_path[real_p]),
                origin=real_p,
                is_package=is_pkg,
            )

        if self._pinned is not None:
            # Never permit sourceless .pyc or native .so/.pyd workspace modules when pinned.
            if not is_py_source:
                self._raise_hash_violation()
            if real_p in self._pinned:
                return importlib.machinery.ModuleSpec(
                    fullname,
                    _PinnedSourceLoader(
                        self._pinned[real_p],
                        real_p,
                        candidate,
                        is_pkg,
                        self._raise_hash_violation,
                        self._verified_paths,
                        self._loaded_by_real_path,
                    ),
                    origin=real_p,
                    is_package=is_pkg,
                )
            # Allow empty 0-byte __init__.py for packages containing pinned/swapped children.
            if is_pkg and candidate.endswith("__init__.py") and not os.path.islink(cand_lex):
                data = read_regular_file_bounded(real_p, 0)
                if data == b"":
                    return importlib.machinery.ModuleSpec(
                        fullname,
                        _PinnedSourceLoader(
                            b"",
                            real_p,
                            candidate,
                            True,
                            self._raise_hash_violation,
                            self._verified_paths,
                            self._loaded_by_real_path,
                        ),
                        origin=real_p,
                        is_package=True,
                    )
            self._raise_hash_violation()

        if is_py_source:
            data = read_regular_file_bounded(real_p, MAX_HASHED_FILE_BYTES)
            if data is not None:
                return importlib.machinery.ModuleSpec(
                    fullname,
                    _PinnedSourceLoader(
                        data,
                        real_p,
                        candidate,
                        is_pkg,
                        self._raise_hash_violation,
                        None,
                        self._loaded_by_real_path,
                    ),
                    origin=real_p,
                    is_package=is_pkg,
                )

        return None


def _write_all(stream, data: bytes) -> None:
    view = memoryview(data)
    written = 0
    total = len(view)
    while written < total:
        n = stream.write(view[written:])
        if n is None or n <= 0:
            raise OSError("short write on door wire")
        written += n
    if hasattr(stream, "flush"):
        stream.flush()


class DoorSession:
    def __init__(self, real_root, target_file, search_dirs, stdin_buf, wire_buf, target_rel_file=None):
        self.real_root = real_root
        self.target_file = target_file
        self.target_rel_file = target_rel_file
        self.search_dirs = search_dirs
        self.stdin_buf = stdin_buf
        self.wire_buf = wire_buf

        # Private unforgeable exception class + per-session token so user code cannot spoof
        # `door-hash-mismatch` by raising a module-level exception class.
        token = object()

        class _InternalHashViolation(BaseException):
            _pdd_token = token

        self._hash_token = token
        self._hash_exc_cls = _InternalHashViolation

        self.previous_id = 0
        self.current_id = None
        self.reentry_depth = 0
        self.seen_setup = False
        self.seen_call = False
        self.hash_violation = False
        self.broken = False
        self._verified_loaded_paths = set()

        self.active_setup = None
        self.declared_errors = set()
        self.modules_cfg = {}
        self.module_file_map = {}
        self.prompt_error_codes = {}
        self.prompt_error_classes = {}
        self.prompt_error_by_code = {}
        self.pinned_sources = None
        self.pinned_lexical_to_real = None
        self.loaded_target_module = None
        self._loaded_by_real_path = {}
        self._wire_cv = threading.Condition()
        self._wire_stack = []
        self._event_loop = None
        self._event_loop_tid = None
        self._loop_thread_blocked_depth = 0
        self._worker_reentry_on_loop_count = 0
        self._worker_reentry_tasks = set()
        self._swap_executor = None
        self._async_swap_locks = {}
        self.finder = None
        self.restore_clock = None

    def _get_swap_executor(self):
        if self._swap_executor is None:
            self._swap_executor = concurrent.futures.ThreadPoolExecutor(
                max_workers=MAX_REENTRY_DEPTH + 16
            )
        return self._swap_executor

    def _get_async_swap_lock(self, cid: int, loop):
        key = (cid, id(loop))
        lock = self._async_swap_locks.get(key)
        if lock is None:
            lock = asyncio.Lock()
            self._async_swap_locks[key] = lock
        return lock

    def _run_coroutine(self, coro):
        if isinstance(coro, asyncio.Future) and coro.done():
            return coro.result()
        in_running_thread = False
        try:
            asyncio.get_running_loop()
            in_running_thread = True
        except RuntimeError:
            pass
        if not in_running_thread and (
            self._event_loop is None
            or (not self._event_loop.is_closed() and not self._event_loop.is_running())
        ):
            if self._event_loop is None or self._event_loop.is_closed():
                self._event_loop = asyncio.new_event_loop()
            asyncio.set_event_loop(self._event_loop)
            self._event_loop_tid = threading.get_ident()
            try:
                res = self._event_loop.run_until_complete(coro)
                while self._worker_reentry_tasks:
                    pending = list(self._worker_reentry_tasks)
                    self._event_loop.run_until_complete(
                        asyncio.gather(*pending, return_exceptions=True)
                    )
                return res
            finally:
                while self._worker_reentry_tasks:
                    pending = list(self._worker_reentry_tasks)
                    try:
                        self._event_loop.run_until_complete(
                            asyncio.gather(*pending, return_exceptions=True)
                        )
                    except BaseException:
                        break
                self._event_loop_tid = None
        if not in_running_thread:
            use_main_loop = False
            with self._wire_cv:
                if (
                    self._event_loop is not None
                    and not self._event_loop.is_closed()
                    and self._event_loop.is_running()
                    and self._loop_thread_blocked_depth == 0
                ):
                    self._worker_reentry_on_loop_count += 1
                    use_main_loop = True
            if use_main_loop:
                ctx = contextvars.copy_context()
                cfut = concurrent.futures.Future()

                def _schedule():
                    try:
                        task = asyncio.ensure_future(coro, loop=self._event_loop)
                    except BaseException as exc:
                        if not cfut.done():
                            cfut.set_exception(exc)
                        return
                    self._worker_reentry_tasks.add(task)

                    def _done(t):
                        self._worker_reentry_tasks.discard(t)
                        if cfut.done():
                            return
                        if t.cancelled():
                            cfut.set_exception(asyncio.CancelledError())
                        else:
                            exc = t.exception()
                            if exc is not None:
                                cfut.set_exception(exc)
                            else:
                                cfut.set_result(t.result())

                    task.add_done_callback(_done)

                try:
                    self._event_loop.call_soon_threadsafe(ctx.run, _schedule)
                    return cfut.result()
                finally:
                    with self._wire_cv:
                        self._worker_reentry_on_loop_count -= 1
                        self._wire_cv.notify_all()
            temp_loop = asyncio.new_event_loop()
            try:
                asyncio.set_event_loop(temp_loop)
                return temp_loop.run_until_complete(coro)
            finally:
                try:
                    temp_loop.run_until_complete(temp_loop.shutdown_asyncgens())
                except Exception:
                    pass
                temp_loop.close()
                asyncio.set_event_loop(None)

        async def _await_any(aw):
            return await aw

        runnable = coro if inspect.iscoroutine(coro) else _await_any(coro)
        ctx = contextvars.copy_context()
        with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
            return pool.submit(ctx.run, asyncio.run, runnable).result()

    def _raise_hash_violation(self) -> None:
        self.hash_violation = True
        raise self._hash_exc_cls()

    def _is_genuine_hash_violation(self, exc: BaseException) -> bool:
        return (
            self.hash_violation
            and isinstance(exc, self._hash_exc_cls)
            and getattr(exc, "_pdd_token", None) is self._hash_token
        )

    def send(self, frame):
        if self.broken:
            raise _ProtocolError("door-invalid-frame")
        serialized = bounded_json_dumps(frame, LIMIT - 1, coerce_non_finite=True)
        require_frame(serialized is not None)
        assert serialized is not None
        try:
            _write_all(self.wire_buf, (serialized + "\n").encode("utf-8"))
        except OSError:
            self.broken = True
            raise _ProtocolError("door-invalid-frame")

    def receive(self):
        if self.broken:
            raise _ProtocolError("door-invalid-frame")
        while True:
            try:
                raw = self.stdin_buf.readline(LIMIT + 2)
            except OSError:
                self.broken = True
                raise _ProtocolError("door-invalid-frame")
            if not raw:
                return _EOF
            if raw.endswith(b"\n"):
                raw = raw[:-1]
            if raw.endswith(b"\r"):
                raw = raw[:-1]
            require_frame(len(raw) <= LIMIT)
            if not raw:
                continue
            try:
                line = raw.decode("utf-8")
            except UnicodeDecodeError:
                raise _ProtocolError("door-invalid-frame")
            return parse_frame_json(line)

    def _load_file_isolated(
        self,
        real_path: str,
        mod_name: str,
        *,
        rel_file: 'str | None' = None,
        defer_parent_init: bool = False,
        deferred_pkgs: 'set[str] | None' = None,
        record_loaded: bool = True,
    ) -> 'types.ModuleType':
        if self.pinned_sources is not None:
            if real_path not in self.pinned_sources:
                self._raise_hash_violation()
            data = self.pinned_sources[real_path]
        else:
            data = read_regular_file_bounded(real_path, MAX_HASHED_FILE_BYTES)
            if data is None:
                self._raise_hash_violation()
            assert data is not None
        mod = types.ModuleType(mod_name)
        mod.__file__ = real_path
        is_pkg = os.path.basename(real_path) == "__init__.py"
        temp_pkgs = []
        if is_pkg:
            mod.__path__ = [os.path.dirname(real_path)]
            mod.__package__ = mod_name
        elif rel_file is not None:
            derived = self._module_name_for_rel(rel_file)
            pkg_name = derived.rpartition(".")[0]
            if pkg_name:
                if defer_parent_init and pkg_name not in sys.modules:
                    parts = pkg_name.split(".")
                    for depth in range(1, len(parts) + 1):
                        anc = ".".join(parts[:depth])
                        if anc not in sys.modules:
                            shell = types.ModuleType(anc)
                            shell.__package__ = anc
                            shell.__path__ = [os.path.join(self.real_root, *parts[:depth])]
                            sys.modules[anc] = shell
                            temp_pkgs.append(anc)
                else:
                    importlib.import_module(pkg_name)
                mod.__package__ = pkg_name
        prev = sys.modules.get(mod_name)
        prev_loaded = self._loaded_by_real_path.get(real_path) if record_loaded else None
        sys.modules[mod_name] = mod
        if self.pinned_sources is not None:
            self._verified_loaded_paths.add(real_path)
        if record_loaded:
            self._loaded_by_real_path[real_path] = mod
        try:
            exec(compile(data, real_path, "exec", dont_inherit=True), mod.__dict__)
        except BaseException:
            if prev is None:
                sys.modules.pop(mod_name, None)
            else:
                sys.modules[mod_name] = prev
            if record_loaded:
                if prev_loaded is None:
                    self._loaded_by_real_path.pop(real_path, None)
                else:
                    self._loaded_by_real_path[real_path] = prev_loaded
            raise
        finally:
            if deferred_pkgs is not None:
                deferred_pkgs.update(temp_pkgs)
            for anc in reversed(temp_pkgs):
                sys.modules.pop(anc, None)
        return mod

    def _load_module_for_file(self, rel_file, real_path):
        if self.pinned_lexical_to_real is not None:
            norm_rel = rel_file[2:] if rel_file.startswith("./") else rel_file
            lex = os.path.normpath(os.path.join(self.real_root, norm_rel))
            cur_real = os.path.realpath(lex)
            if self.pinned_lexical_to_real.get(lex) != cur_real or cur_real != real_path:
                self._raise_hash_violation()
        cached = self._loaded_by_real_path.get(real_path)
        if cached is not None:
            return cached

        mod_name = self._module_name_for_rel(rel_file)
        existing = sys.modules.get(mod_name)
        if existing is not None:
            existing_file = getattr(existing, "__file__", None)
            if (
                isinstance(existing_file, str)
                and os.path.realpath(existing_file) == real_path
                and (self.pinned_sources is None or real_path in self._verified_loaded_paths)
            ):
                self._loaded_by_real_path[real_path] = existing
                return existing
            # Name collides with an already-loaded stdlib/adapter module (e.g. `json.py`):
            # load the workspace file under a non-colliding internal name without clobbering sys.modules.
            suffix = hashlib.sha256(real_path.encode("utf-8")).hexdigest()[:12]
            mod = self._load_file_isolated(real_path, f"__pdd_door_file_{suffix}", rel_file=rel_file)
            self._loaded_by_real_path[real_path] = mod
            return mod

        try:
            mod = importlib.import_module(mod_name)
            mod_file = getattr(mod, "__file__", None)
            if isinstance(mod_file, str) and os.path.realpath(mod_file) == real_path:
                self._loaded_by_real_path[real_path] = mod
                return mod
            # Imported module resolved elsewhere (e.g. stdlib shadow): load exact workspace file.
            suffix = hashlib.sha256(real_path.encode("utf-8")).hexdigest()[:12]
            isolated = self._load_file_isolated(real_path, f"__pdd_door_file_{suffix}", rel_file=rel_file)
            self._loaded_by_real_path[real_path] = isolated
            return isolated
        except self._hash_exc_cls:
            raise
        except ModuleNotFoundError as err:
            # Only fall back to isolated file execution when the target module/package itself
            # could not be resolved (not when user code inside it failed to import a missing dep).
            missing = err.name or ""
            if missing == mod_name or mod_name.startswith(f"{missing}."):
                suffix = hashlib.sha256(real_path.encode("utf-8")).hexdigest()[:12]
                mod = self._load_file_isolated(real_path, f"__pdd_door_target_{suffix}", rel_file=rel_file)
                self._loaded_by_real_path[real_path] = mod
                return mod
            raise

    def _refuse_call(self, reason: str):
        ctx = _ACTIVE_CALL_CTX.get()
        if ctx is not None:
            guard = ctx[3]
            with guard["lock"]:
                if guard["refusal"] is None:
                    guard["refusal"] = reason
        try:
            sys.stderr.write(f"door-v2-py: {reason}\n")
            sys.stderr.flush()
        except OSError:
            pass
        raise TypeError(reason)

    def _shape_db_reply(self, reply, shape_spec, fn_name: str):
        if shape_spec == "raw":
            return reply
        if not isinstance(reply, dict):
            self._refuse_call(f"database-reply-invalid:{fn_name}")
        raw_columns = reply.get("columns")
        if raw_columns is None:
            columns = []
        elif isinstance(raw_columns, list) and all(isinstance(c, str) for c in raw_columns):
            columns = raw_columns
        else:
            self._refuse_call(f"database-reply-invalid:{fn_name}")
        raw_rows = reply.get("rows")
        if raw_rows is None:
            rows = []
        elif isinstance(raw_rows, list) and all(
            isinstance(r, list) and (not columns or len(r) == len(columns))
            for r in raw_rows
        ):
            rows = raw_rows
        else:
            self._refuse_call(f"database-reply-invalid:{fn_name}")

        def _extract(kind: str):
            if kind == "raw":
                return reply
            if kind == "none":
                return None
            if kind == "columns":
                return list(columns)
            if kind == "rows":
                if len(set(columns)) != len(columns):
                    self._refuse_call(f"database-duplicate-column:{fn_name}")
                if not columns or not rows:
                    return []
                return [dict(zip(columns, r)) for r in rows]
            if kind == "row":
                if len(set(columns)) != len(columns):
                    self._refuse_call(f"database-duplicate-column:{fn_name}")
                if not columns or not rows:
                    return None
                return dict(zip(columns, rows[0]))
            if kind == "tuples":
                if not columns or not rows:
                    return []
                return [tuple(r) for r in rows]
            if kind == "tuple":
                if not columns or not rows:
                    return None
                return tuple(rows[0])
            if kind == "scalar":
                if not columns or not rows or not rows[0]:
                    return None
                return rows[0][0]
            if kind == "row_count":
                if "rowCount" in reply:
                    rc = reply["rowCount"]
                    if type(rc) is not int:
                        self._refuse_call(f"database-reply-invalid:{fn_name}")
                    return rc
                return len(rows)
            if kind == "changes":
                if "affectedRows" in reply:
                    ar = reply["affectedRows"]
                    if type(ar) is not int:
                        self._refuse_call(f"database-reply-invalid:{fn_name}")
                    return ar
                return 0
            if kind == "last_insert_id":
                if "lastInsertId" in reply:
                    lid = reply["lastInsertId"]
                    if lid is not None and type(lid) is not int:
                        self._refuse_call(f"database-reply-invalid:{fn_name}")
                    return lid
                return None
            self._refuse_call(f"database-return-shape-unsupported:{fn_name}")

        if isinstance(shape_spec, str):
            return _extract(shape_spec)
        if isinstance(shape_spec, dict):
            return {field: _extract(field_shape) for field, field_shape in shape_spec.items()}
        self._refuse_call(f"database-return-shape-unsupported:{fn_name}")

    def ask(self, kind, payload, *, expected_call_id=None, fallback_ctx=None):
        if self.broken:
            raise _ProtocolError("door-invalid-frame")
        ctx = _ACTIVE_CALL_CTX.get()
        if ctx is None:
            ctx = fallback_ctx
        if ctx is None:
            raise RuntimeError("door-port-inactive")
        ctx_cid, ctx_state, parent_cid, _ctx_guard = ctx
        if expected_call_id is not None and ctx_cid != expected_call_id:
            raise RuntimeError("door-port-inactive")
        cid = ctx_cid
        admitted = False
        pushed = False
        marked_loop_blocked = False
        try:
            with self._wire_cv:
                if self._event_loop_tid is not None and threading.get_ident() == self._event_loop_tid:
                    self._loop_thread_blocked_depth += 1
                    marked_loop_blocked = True
                if self.broken:
                    raise _ProtocolError("door-invalid-frame")
                if not ctx_state[0]:
                    raise RuntimeError("door-port-inactive")
                ctx_state[1] += 1
                admitted = True
                while True:
                    if self.broken:
                        raise _ProtocolError("door-invalid-frame")
                    top = self._wire_stack[-1] if self._wire_stack else None
                    if top == parent_cid:
                        if self.current_id is None or self.current_id != ctx_cid:
                            raise RuntimeError("door-port-inactive")
                        self._wire_stack.append(cid)
                        pushed = True
                        break
                    if marked_loop_blocked and self._worker_reentry_on_loop_count > 0:
                        raise RuntimeError("door-port-reentry-deadlock")
                    self._wire_cv.wait()
            self.send({"id": cid, kind: payload})
            while True:
                answer = self.receive()
                if answer is _EOF:
                    raise _ProtocolError("door-invalid-frame")
                if kind == "invoke" and shape(answer, "v", "id", "call"):
                    require_frame(self.reentry_depth < MAX_REENTRY_DEPTH)
                    self.reentry_depth += 1
                    try:
                        self.serve_call(answer)
                    finally:
                        self.reentry_depth -= 1
                        self.current_id = cid
                    if self.hash_violation:
                        self._raise_hash_violation()
                    continue
                break

            expected_key = "invoke_result" if kind == "invoke" else "reply"
            if shape(answer, "id", "error"):
                require_frame(answer["id"] == cid)
                err = answer["error"]
                require_frame(is_safe_error_object(err))
            else:
                require_frame(shape(answer, "id", expected_key) and answer["id"] == cid)
        except (_ProtocolError, OSError):
            self.broken = True
            raise _ProtocolError("door-invalid-frame")
        finally:
            with self._wire_cv:
                if marked_loop_blocked:
                    self._loop_thread_blocked_depth -= 1
                if pushed and self._wire_stack and self._wire_stack[-1] == cid:
                    self._wire_stack.pop()
                if admitted:
                    ctx_state[1] -= 1
                self._wire_cv.notify_all()

        if shape(answer, "id", "error"):
            err = answer["error"]
            code = err["code"]
            has_wire_msg = "message" in err
            msg = err.get("message", code)
            declared_raw = err.get("declared")
            details = err.get("details")
            invoked_prompt = payload.get("prompt") if kind == "invoke" else None
            # Match JS parity: instantiate mapped project error class unless Host explicitly set `declared: false`.
            err_cls = (
                self.prompt_error_by_code.get(invoked_prompt, {}).get(code)
                if declared_raw is not False and isinstance(invoked_prompt, str)
                else None
            )
            if err_cls is not None:
                used_fallback_init = False
                try:
                    inst = err_cls(msg)
                except Exception:
                    used_fallback_init = True
                    try:
                        inst = err_cls()
                    except Exception:
                        try:
                            inst = err_cls.__new__(err_cls)
                        except Exception:
                            inst = BaseException.__new__(err_cls)
                        Exception.__init__(inst, msg)
                if used_fallback_init and has_wire_msg:
                    try:
                        if str(inst) != msg:
                            inst.args = (msg,)
                    except Exception:
                        pass
                attr_updates = [
                    ("code", code),
                    ("declared", bool(declared_raw)),
                ]
                if declared_raw is None:
                    attr_updates.append(("_pdd_declared_omitted", True))
                if has_wire_msg:
                    attr_updates.append(("message", msg))
                if details is not None:
                    attr_updates.append(("details", details))
                for attr_name, attr_val in attr_updates:
                    try:
                        setattr(inst, attr_name, attr_val)
                    except Exception:
                        pass
                raise inst
            raise DoorDeclaredError(code, msg, declared=bool(declared_raw), details=details)

        return answer[expected_key]

    def _module_name_for_rel(self, rel_file: str) -> str:
        norm_rel = rel_file[2:] if rel_file.startswith("./") else rel_file
        if is_safe_relative_path(norm_rel):
            full = os.path.normpath(os.path.join(self.real_root, norm_rel))
            # Prefer a contained non-root search_dir (e.g. `<root>/src` or in-root PYTHONPATH)
            # so `src/mypkg/service.py` loads as `mypkg.service`, matching `from mypkg.models import ...`.
            best_sub = None
            for sd in self.search_dirs:
                if (
                    sd != self.real_root
                    and is_contained_in(sd, full)
                    and not os.path.lexists(os.path.join(sd, "__init__.py"))
                ):
                    sub_rel = os.path.relpath(full, sd).replace(os.sep, "/")
                    if best_sub is None or len(sub_rel) < len(best_sub):
                        best_sub = sub_rel
            if best_sub is not None:
                return module_name_from_file(best_sub)
        return module_name_from_file(rel_file)

    def _resolve_module_file(self, spec: str) -> 'str | None':
        norm = spec[2:] if spec.startswith("./") else spec
        if is_safe_relative_path(norm):
            lex = os.path.normpath(os.path.join(self.real_root, norm))
            if is_contained_in(self.real_root, lex) and os.path.lexists(lex):
                real_p = os.path.realpath(lex)
                if is_contained_in(self.real_root, real_p) and os.path.isfile(real_p):
                    return real_p
        if not norm.endswith(".py") and "/" not in norm and "\\" not in norm:
            parts = norm.split(".")
            if parts and all(p and p not in (".", "..") for p in parts):
                for base in self.search_dirs:
                    for cand in (
                        os.path.join(base, *parts) + ".py",
                        os.path.join(base, *parts, "__init__.py"),
                    ):
                        if os.path.lexists(cand):
                            real_p = os.path.realpath(cand)
                            if is_contained_in(self.real_root, real_p) and os.path.isfile(real_p):
                                return real_p
        return None

    def _resolve_import_from_file(self, current_file: str, level: int, module: 'str | None') -> 'str | None':
        if level > 0:
            base = os.path.dirname(current_file)
            for _ in range(level - 1):
                base = os.path.dirname(base)
            if not is_contained_or_equal(self.real_root, base):
                return None
            parts = module.split(".") if module else []
            if any(not part or part in (".", "..") for part in parts):
                return None
            cands = (
                [os.path.join(base, *parts) + ".py", os.path.join(base, *parts, "__init__.py")]
                if parts
                else [os.path.join(base, "__init__.py")]
            )
            for cand in cands:
                norm_c = os.path.normpath(os.path.abspath(cand))
                if not is_contained_in(self.real_root, norm_c):
                    continue
                if os.path.lexists(norm_c):
                    real_p = os.path.realpath(norm_c)
                    if is_contained_in(self.real_root, real_p) and os.path.isfile(real_p):
                        return real_p
                elif self.pinned_lexical_to_real is not None and norm_c in self.pinned_lexical_to_real:
                    real_p = self.pinned_lexical_to_real[norm_c]
                    if is_contained_in(self.real_root, real_p):
                        return real_p
            return None
        if module:
            return self._resolve_module_file(module)
        return None

    def _inspect_async_ops_file(
        self,
        real_p: str,
        in_stack: 'set[str]',
        cache: 'dict[str, set[str]]',
        depth: int,
    ) -> 'set[str]':
        if real_p in cache:
            return set(cache[real_p])
        if depth > 8 or real_p in in_stack:
            return set()
        in_stack.add(real_p)
        try:
            if self.pinned_sources is not None:
                data = self.pinned_sources.get(real_p)
            else:
                data = read_regular_file_bounded(real_p, MAX_HASHED_FILE_BYTES)
            if data is None:
                return set()
            try:
                tree = ast.parse(data, filename=real_p)
            except (SyntaxError, ValueError):
                return set()
            found = set()
            mod_aliases = {}
            for node in tree.body:
                if isinstance(node, ast.AsyncFunctionDef):
                    found.add(node.name)
                elif isinstance(node, ast.Import):
                    for alias in node.names:
                        target_file = self._resolve_import_from_file(real_p, 0, alias.name)
                        if target_file is not None:
                            bind = alias.asname or alias.name.split(".")[0]
                            if alias.asname or "." not in alias.name:
                                mod_aliases[bind] = target_file
                elif isinstance(node, ast.ImportFrom):
                    target_file = self._resolve_import_from_file(real_p, node.level or 0, node.module)
                    if target_file is not None:
                        imported_async = self._inspect_async_ops_file(target_file, in_stack, cache, depth + 1)
                        for alias in node.names:
                            if alias.name == "*":
                                found.update(imported_async)
                            elif alias.name in imported_async:
                                found.add(alias.asname or alias.name)
                    for alias in node.names:
                        if alias.name == "*":
                            continue
                        sub_mod_name = f"{node.module}.{alias.name}" if node.module else alias.name
                        sub_file = self._resolve_import_from_file(real_p, node.level or 0, sub_mod_name)
                        if sub_file is not None:
                            mod_aliases[alias.asname or alias.name] = sub_file
                elif isinstance(node, ast.Assign):
                    is_async_rhs = False
                    if isinstance(node.value, ast.Name) and node.value.id in found:
                        is_async_rhs = True
                    elif (
                        isinstance(node.value, ast.Attribute)
                        and isinstance(node.value.value, ast.Name)
                        and node.value.value.id in mod_aliases
                    ):
                        sub_async = self._inspect_async_ops_file(
                            mod_aliases[node.value.value.id], in_stack, cache, depth + 1
                        )
                        if node.value.attr in sub_async:
                            is_async_rhs = True
                    if is_async_rhs:
                        for tgt in node.targets:
                            if isinstance(tgt, ast.Name):
                                found.add(tgt.id)
            cache[real_p] = set(found)
            return found
        finally:
            in_stack.discard(real_p)

    def _inspect_awaited_ops_in_pinned_callers(
        self,
        mod_names: 'set[str]',
    ) -> 'set[str]':
        if self.pinned_sources is None or not mod_names:
            return set()
        found = set()
        for real_p, data in self.pinned_sources.items():
            if not real_p.endswith(".py"):
                continue
            try:
                tree = ast.parse(data, filename=real_p)
            except (SyntaxError, ValueError):
                continue
            direct_ops = {}
            mod_aliases = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        if alias.name in mod_names:
                            if alias.asname:
                                mod_aliases.add(alias.asname)
                            elif "." not in alias.name:
                                mod_aliases.add(alias.name)
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    if node.level:
                        rel_dir = os.path.dirname(real_p)
                        for _ in range(max(0, node.level - 1)):
                            rel_dir = os.path.dirname(rel_dir)
                        base_mod = self._module_name_for_rel(
                            os.path.relpath(rel_dir, self.real_root)
                        )
                        if base_mod:
                            mod = f"{base_mod}.{mod}" if mod else base_mod
                    if mod in mod_names:
                        for alias in node.names:
                            if alias.name != "*":
                                direct_ops[alias.asname or alias.name] = alias.name
                    else:
                        for alias in node.names:
                            if alias.name == "*":
                                continue
                            cand = f"{mod}.{alias.name}" if mod else alias.name
                            if cand in mod_names:
                                mod_aliases.add(alias.asname or alias.name)
            if not direct_ops and not mod_aliases:
                continue

            def _record_call(call_node):
                if not isinstance(call_node, ast.Call):
                    return
                fn_node = call_node.func
                if isinstance(fn_node, ast.Name) and fn_node.id in direct_ops:
                    found.add(direct_ops[fn_node.id])
                elif (
                    isinstance(fn_node, ast.Attribute)
                    and isinstance(fn_node.value, ast.Name)
                    and fn_node.value.id in mod_aliases
                ):
                    found.add(fn_node.attr)

            for node in ast.walk(tree):
                if isinstance(node, ast.Await):
                    _record_call(node.value)
                elif isinstance(node, ast.Call):
                    fn_node = node.func
                    is_task_combinator = (
                        isinstance(fn_node, ast.Attribute)
                        and fn_node.attr in ("gather", "create_task", "ensure_future", "wait_for", "shield")
                    ) or (
                        isinstance(fn_node, ast.Name)
                        and fn_node.id in ("gather", "create_task", "ensure_future", "wait_for", "shield")
                    )
                    if is_task_combinator:
                        for arg in node.args:
                            _record_call(arg)
        return found

    def _inspect_async_ops(self, spec: str, mod_names: 'set[str] | None' = None) -> 'set[str]':
        found = set()
        real_p = self._resolve_module_file(spec)
        if real_p is not None:
            found.update(self._inspect_async_ops_file(real_p, set(), {}, 0))
        if self.pinned_sources is not None and mod_names:
            found.update(self._inspect_awaited_ops_in_pinned_callers(mod_names))
        return found

    def _build_swapped_module(
        self,
        mod_name: str,
        entries: 'list[tuple[dict, dict[str, list[str]]]]',
        reexported_errors: 'dict[str, type]',
        async_ops: 'set[str] | None' = None,
        *,
        from_modules: bool = True,
    ) -> 'types.ModuleType':
        mod = types.ModuleType(mod_name)
        for err_name, err_cls in reexported_errors.items():
            setattr(mod, err_name, err_cls)

        async_names = async_ops or set()
        assigned_ops = {}
        assigned_db_shapes = {}
        fallback_prompt = None
        has_explicit_ops = False
        db_resource = None

        def wrap_maybe_async(fn, name: str):
            if name in async_names:
                def _async_wrapper(*args, **kwargs):
                    active = _ACTIVE_CALL_CTX.get()
                    entry = None
                    guard = None
                    if active is not None:
                        guard = active[3]
                        entry = [False, None]

                    async def _run():
                        if entry is not None and guard is not None:
                            with guard["lock"]:
                                entry[0] = True
                        loop = asyncio.get_running_loop()
                        ctx = contextvars.copy_context()
                        cur = _ACTIVE_CALL_CTX.get()
                        # Serialize sibling async swapped ops within the same call id BEFORE
                        # occupying a worker thread so arbitrary asyncio.gather fan-out uses
                        # at most 1 thread per active call depth (<= MAX_REENTRY_DEPTH + 1)
                        # and can never exhaust _swap_executor during re-entry.
                        swap_lock = self._get_async_swap_lock(cur[0], loop) if cur is not None else None
                        if swap_lock is not None:
                            async with swap_lock:
                                return await loop.run_in_executor(
                                    self._get_swap_executor(),
                                    lambda: ctx.run(fn, *args, **kwargs),
                                )
                        return await loop.run_in_executor(
                            self._get_swap_executor(),
                            lambda: ctx.run(fn, *args, **kwargs),
                        )

                    coro = _run()
                    if entry is not None and guard is not None:
                        entry[1] = coro
                        with guard["lock"]:
                            guard["pending_coros"].append(entry)
                    return coro

                _async_wrapper.__name__ = name
                if hasattr(inspect, "markcoroutinefunction"):
                    inspect.markcoroutinefunction(_async_wrapper)
                return _async_wrapper

            def _sync_wrapper(*args, **kwargs):
                return fn(*args, **kwargs)

            _sync_wrapper.__name__ = name
            return _sync_wrapper

        def make_prompt_fn(swap_prompt: str, op_name: str, param_names: 'list[str]'):
            if not param_names:
                def _prompt_op_untyped(*args, **kwargs):
                    if len(args) == 1 and not kwargs:
                        inp = args[0]
                    elif not args:
                        inp = dict(kwargs)
                    else:
                        raise TypeError(
                            f"{op_name}() takes at most 1 positional argument or keyword arguments"
                        )
                    return self.ask("invoke", {"prompt": swap_prompt, "op": op_name, "input": inp})

                return wrap_maybe_async(_prompt_op_untyped, op_name)

            sig = inspect.Signature(
                [
                    inspect.Parameter(n, inspect.Parameter.POSITIONAL_OR_KEYWORD, default=_UNSET)
                    for n in param_names
                ]
            )

            def _prompt_op(*args, **kwargs):
                bound = sig.bind(*args, **kwargs)
                inp = {k: v for k, v in bound.arguments.items() if v is not _UNSET}
                return self.ask("invoke", {"prompt": swap_prompt, "op": op_name, "input": inp})

            return wrap_maybe_async(_prompt_op, op_name)

        def _normalize_sql_params(params):
            if params is None:
                return []
            if isinstance(params, dict):
                return params
            if isinstance(params, (list, tuple)):
                return list(params)
            return params

        def _bind_db_sql_args(fn_name: str, param_names: 'list[str]', args, kwargs):
            sql_keys = {"sql"}
            params_keys = {"params"}
            if len(param_names) >= 1 and param_names[0]:
                sql_keys.add(param_names[0])
            if len(param_names) >= 2 and param_names[1]:
                params_keys.add(param_names[1])
            kw = dict(kwargs)
            sql = _UNSET
            params = _UNSET
            if len(args) >= 1:
                sql = args[0]
            else:
                for k in list(kw.keys()):
                    if k in sql_keys:
                        if sql is not _UNSET:
                            self._refuse_call(f"database-call-unsupported:{fn_name}")
                        sql = kw.pop(k)
            if sql is _UNSET or not isinstance(sql, str):
                self._refuse_call(f"database-call-unsupported:{fn_name}")
            if len(args) == 2:
                params = _normalize_sql_params(args[1])
            elif len(args) > 2:
                if any(k in params_keys for k in kw):
                    self._refuse_call(f"database-call-unsupported:{fn_name}")
                params = list(args[1:])
            for k in list(kw.keys()):
                if k in params_keys:
                    if params is not _UNSET:
                        self._refuse_call(f"database-call-unsupported:{fn_name}")
                    params = _normalize_sql_params(kw.pop(k))
            if kw:
                self._refuse_call(f"database-call-unsupported:{fn_name}")
            return sql, ([] if params is _UNSET else params)

        def make_db_fns(resource: str):
            def _local_query(sql: str, params=None):
                if not isinstance(sql, str):
                    self._refuse_call("database-call-unsupported:local_query")
                return self.ask(
                    "port",
                    {
                        "op": "sql.local_query",
                        "args": {
                            "resource": resource,
                            "sql": sql,
                            "params": _normalize_sql_params(params),
                        },
                    },
                )

            def _execute(statement: str, params=None):
                if not isinstance(statement, str):
                    self._refuse_call("database-call-unsupported:execute")
                return self.ask(
                    "port",
                    {
                        "op": "sql.execute",
                        "args": {
                            "resource": resource,
                            "statement": statement,
                            "params": _normalize_sql_params(params),
                        },
                    },
                )

            def _make_shaped(fn_name: str, shape_spec, param_names: 'list[str]'):
                def _shaped(*args, **kwargs):
                    sql, bound_params = _bind_db_sql_args(fn_name, param_names, args, kwargs)
                    reply = self.ask(
                        "port",
                        {
                            "op": "sql.local_query",
                            "args": {
                                "resource": resource,
                                "sql": sql,
                                "params": bound_params,
                            },
                        },
                    )
                    return self._shape_db_reply(reply, shape_spec, fn_name)

                return _shaped

            def _make_refused(fn_name: str):
                def _refused(*_args, **_kwargs):
                    self._refuse_call(f"database-return-shape-unspecified:{fn_name}")

                return _refused

            return _local_query, _local_query, _execute, _make_shaped, _make_refused

        for swap, operations in entries:
            if swap["kind"] == "prompt":
                swap_prompt = swap["prompt"]
                if operations:
                    has_explicit_ops = True
                    for op_name, param_names in operations.items():
                        owner = ("prompt", swap_prompt)
                        if op_name in assigned_ops and assigned_ops[op_name] != owner:
                            raise _ProtocolError("door-invalid-frame")
                        assigned_ops[op_name] = owner
                        setattr(mod, op_name, make_prompt_fn(swap_prompt, op_name, param_names))
                else:
                    if fallback_prompt is not None and fallback_prompt != swap_prompt:
                        raise _ProtocolError("door-invalid-frame")
                    fallback_prompt = swap_prompt
                if fallback_prompt is None and len(entries) == 1:
                    if "invoke" not in operations and not hasattr(mod, "invoke"):
                        setattr(
                            mod,
                            "invoke",
                            lambda op, inp=None, _p=swap_prompt: self.ask(
                                "invoke", {"prompt": _p, "op": op, "input": {} if inp is None else inp}
                            ),
                        )
            else:
                resource = swap["resource"]
                if db_resource is not None and db_resource != resource:
                    raise _ProtocolError("door-invalid-frame")
                db_resource = resource
                _raw_query, _raw_local_query, _raw_execute, _make_shaped, _make_refused = make_db_fns(resource)
                mod.resource = resource  # type: ignore[attr-defined]
                returns_map = swap.get("returns")
                if operations or returns_map:
                    has_explicit_ops = True
                if not from_modules and returns_map is None:
                    # Named top-level `substitutions` without explicit `returns` keep the Host's raw reply.
                    for name, raw_fn in (
                        ("query", _raw_query),
                        ("local_query", _raw_local_query),
                        ("execute", _raw_execute),
                    ):
                        owner = ("database", resource)
                        if name in assigned_ops and assigned_ops[name] != owner:
                            raise _ProtocolError("door-invalid-frame")
                        assigned_ops[name] = owner
                        setattr(mod, name, wrap_maybe_async(raw_fn, name))
                else:
                    # Swapped project database module (or substitution with explicit `returns`):
                    # build the exact declared return shape for every described function, and
                    # refuse any undescribed function fail-closed instead of leaking raw replies.
                    ret = returns_map if isinstance(returns_map, dict) else {}
                    target_names = list(operations.keys())
                    for rname in ret:
                        if rname not in target_names:
                            target_names.append(rname)
                    if not target_names:
                        target_names.append("query")
                    for op_name in target_names:
                        if op_name == "resource":
                            continue
                        owner = ("database", resource)
                        if op_name in assigned_ops and assigned_ops[op_name] != owner:
                            raise _ProtocolError("door-invalid-frame")
                        assigned_ops[op_name] = owner
                        if op_name in ret:
                            shape_spec = ret[op_name]
                            if op_name in assigned_db_shapes and assigned_db_shapes[op_name] != shape_spec:
                                raise _ProtocolError("door-invalid-frame")
                            assigned_db_shapes[op_name] = shape_spec
                            p_names = operations.get(op_name, [])
                            setattr(
                                mod,
                                op_name,
                                wrap_maybe_async(_make_shaped(op_name, shape_spec, p_names), op_name),
                            )
                        elif op_name not in assigned_db_shapes:
                            setattr(mod, op_name, wrap_maybe_async(_make_refused(op_name), op_name))
                    if "execute" not in target_names and "execute" not in assigned_ops:
                        assigned_ops["execute"] = ("database", resource)
                        setattr(mod, "execute", wrap_maybe_async(_raw_execute, "execute"))

        if fallback_prompt is not None:
            if not hasattr(mod, "invoke"):
                setattr(
                    mod,
                    "invoke",
                    lambda op, inp=None, _p=fallback_prompt: self.ask(
                        "invoke", {"prompt": _p, "op": op, "input": {} if inp is None else inp}
                    ),
                )

            def _mod_getattr(name: str, _p=fallback_prompt):
                if name.startswith("__") and name.endswith("__"):
                    raise AttributeError(name)

                def _dynamic_op(inp=None, **kwargs):
                    if inp is None and kwargs:
                        payload_in = kwargs
                    elif isinstance(inp, dict) and kwargs:
                        payload_in = {**inp, **kwargs}
                    elif inp is None:
                        payload_in = {}
                    else:
                        payload_in = inp
                    return self.ask("invoke", {"prompt": _p, "op": name, "input": payload_in})

                return wrap_maybe_async(_dynamic_op, name)

            mod.__getattr__ = _mod_getattr  # type: ignore[attr-defined]
        elif not has_explicit_ops and db_resource is None:
            raise _ProtocolError("door-invalid-frame")

        return mod

    def handle_setup(self, setup: dict) -> bool:
        require_frame(isinstance(setup, dict))
        allowed_keys = {
            "modules", "file", "export", "params", "imports",
            "substitutions", "file_hashes", "fixed_time", "record", "declared_errors",
        }
        require_frame(set(setup.keys()).issubset(allowed_keys))
        for non_null_key in ("modules", "file", "export", "params", "imports", "substitutions", "file_hashes", "record", "declared_errors"):
            if non_null_key in setup:
                require_frame(setup[non_null_key] is not None)

        if "file" in setup and setup["file"] is not None:
            require_frame(isinstance(setup["file"], str) and len(setup["file"]) > 0 and "\x00" not in setup["file"])
            if not is_safe_relative_path(setup["file"]):
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                return False

        if "export" in setup and setup["export"] is not None:
            require_frame(isinstance(setup["export"], str) and 0 < len(setup["export"]) <= 256 and "\x00" not in setup["export"])

        if "params" in setup and setup["params"] is not None:
            require_frame(isinstance(setup["params"], list) and len(setup["params"]) <= 64)
            for p in setup["params"]:
                require_frame(isinstance(p, str) and 0 < len(p) <= 256 and "\x00" not in p)

        if "record" in setup and setup["record"] is not None:
            require_frame(type(setup["record"]) is bool)

        self.declared_errors = validate_declared_errors(setup)
        substitutions = validate_substitutions(setup)
        import_aliases = validate_imports(setup)

        ok_hashes, pinned, pinned_lexical = verify_file_hashes(setup, self.real_root)
        if not ok_hashes:
            self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
            return False
        self.pinned_sources = pinned
        self.pinned_lexical_to_real = pinned_lexical

        # Track parent namespace packages that genuinely contain declared or pinned workspace modules
        # so bare non-package folders (like `csv/`, `html/`, `test/`) never shadow stdlib modules.
        allowed_ns_pkgs = set()

        # Support standard Python `src/` layout automatically when configured entry/module
        # paths live under `src/` and `src/` is a source root (not a package with `__init__.py`).
        _cfg_files = []
        if isinstance(setup.get("file"), str):
            _cfg_files.append(setup["file"])
        if isinstance(setup.get("modules"), dict):
            for _m in setup["modules"].values():
                if isinstance(_m, dict) and isinstance(_m.get("file"), str):
                    _cfg_files.append(_m["file"])
        if any(
            (f[2:] if f.startswith("./") else f).startswith("src/")
            for f in _cfg_files
        ):
            _src_lex = os.path.join(self.real_root, "src")
            _src_real = os.path.realpath(_src_lex)
            if (
                is_contained_in(self.real_root, _src_real)
                and os.path.isdir(_src_real)
                and not os.path.islink(_src_lex)
                and not os.path.lexists(os.path.join(_src_real, "__init__.py"))
                and _src_real not in self.search_dirs
            ):
                self.search_dirs.append(_src_real)

        def register_ns_ancestors(rel_file: str) -> None:
            for mod_n in {module_name_from_file(rel_file), self._module_name_for_rel(rel_file)}:
                parts = mod_n.split(".")
                for idx in range(1, len(parts)):
                    allowed_ns_pkgs.add(".".join(parts[:idx]))

        if setup.get("file_hashes") is not None:
            for rel_p in setup["file_hashes"]:
                if isinstance(rel_p, str) and rel_p.endswith(".py"):
                    register_ns_ancestors(rel_p)

        # Validate setup.file containment & target match
        if setup.get("file") is not None:
            register_ns_ancestors(setup["file"])
            lexical_f = os.path.normpath(os.path.join(self.real_root, setup["file"]))
            if not is_contained_in(self.real_root, lexical_f):
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                return False
            real_f = os.path.realpath(lexical_f)
            if not is_contained_in(self.real_root, real_f) or not os.path.isfile(real_f):
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                return False
            if self.target_file is not None and real_f != self.target_file:
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                return False
            if self.pinned_lexical_to_real is not None and self.pinned_lexical_to_real.get(lexical_f) != real_f:
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                return False
            if self.pinned_sources is not None and real_f not in self.pinned_sources:
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                return False
            if self.target_file is None:
                self.target_file = real_f
                fdir = os.path.dirname(real_f)
                if fdir not in self.search_dirs and not os.path.exists(os.path.join(fdir, "__init__.py")):
                    self.search_dirs.append(fdir)
        elif self.target_file is not None and self.pinned_sources is not None:
            if self.target_file not in self.pinned_sources:
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                return False

        # Parse & validate setup.modules
        raw_modules = setup.get("modules")
        swapped_module_specs = {}
        swapped_real_paths = {}
        swap_prompt_by_key = {}
        error_specs = []

        if raw_modules is not None:
            require_frame(isinstance(raw_modules, dict) and len(raw_modules) <= MAX_SUBSTITUTIONS)
            for prompt_path, mod in raw_modules.items():
                require_frame(is_safe_relative_path(prompt_path))
                require_frame(isinstance(mod, dict))
                require_frame(set(mod.keys()).issubset({"file", "operations", "swap", "errors"}))
                rel_file = mod.get("file")
                require_frame(is_safe_relative_path(rel_file))
                assert isinstance(rel_file, str)
                register_ns_ancestors(rel_file)
                clean_ops = {}
                if "operations" in mod:
                    require_frame(isinstance(mod["operations"], dict) and len(mod["operations"]) <= MAX_SUBSTITUTIONS)
                    for op_name, p_list in mod["operations"].items():
                        require_frame(isinstance(op_name, str) and 0 < len(op_name) <= 256 and "\x00" not in op_name)
                        require_frame(isinstance(p_list, list) and len(p_list) <= 64)
                        for p in p_list:
                            require_frame(isinstance(p, str) and 0 < len(p) <= 256 and "\x00" not in p)
                        clean_ops[op_name] = list(p_list)

                lexical_mod = os.path.normpath(os.path.join(self.real_root, rel_file))
                if not is_contained_in(self.real_root, lexical_mod):
                    self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                    return False

                clean_swap = None
                if mod.get("swap") is not None:
                    clean_swap = validate_one_substitution(mod["swap"])
                    mod_name = self._module_name_for_rel(rel_file)
                    swapped_module_specs.setdefault(mod_name, []).append((rel_file, clean_swap, clean_ops))
                    if clean_swap["kind"] == "prompt":
                        swap_prompt_by_key[prompt_path] = clean_swap["prompt"]
                    if os.path.lexists(lexical_mod):
                        real_m = os.path.realpath(lexical_mod)
                        if not is_contained_in(self.real_root, real_m):
                            self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                            return False
                        swapped_real_paths[real_m] = mod_name
                else:
                    real_m = os.path.realpath(lexical_mod)
                    if not is_contained_in(self.real_root, real_m) or not os.path.isfile(real_m):
                        self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                        return False
                    if self.pinned_sources is not None and real_m not in self.pinned_sources:
                        self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                        return False
                    self.module_file_map[prompt_path] = real_m

                self.modules_cfg[prompt_path] = {
                    "file": rel_file,
                    "operations": clean_ops,
                    "swap": clean_swap,
                }

                if "errors" in mod:
                    require_frame(isinstance(mod["errors"], dict) and len(mod["errors"]) <= MAX_DECLARED_ERRORS)
                    codes = set()
                    for code, spec_str in mod["errors"].items():
                        require_frame(is_valid_error_code(code) and not code.startswith("door-"))
                        require_frame(isinstance(spec_str, str) and 0 < len(spec_str) <= 1024 and "\x00" not in spec_str)
                        require_frame("#" in spec_str)
                        err_file, err_sym = spec_str.split("#", 1)
                        require_frame(is_safe_relative_path(err_file) and bool(PY_IDENT_RE.match(err_sym)))
                        register_ns_ancestors(err_file)
                        lexical_err = os.path.normpath(os.path.join(self.real_root, err_file))
                        if not is_contained_in(self.real_root, lexical_err):
                            self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                            return False
                        real_err = os.path.realpath(lexical_err)
                        if not is_contained_in(self.real_root, real_err) or not os.path.isfile(real_err):
                            self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                            return False
                        if self.pinned_sources is not None and real_err not in self.pinned_sources:
                            self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
                            return False
                        codes.add(code)
                        error_specs.append((prompt_path, code, err_file, real_err, err_sym))
                    self.prompt_error_codes[prompt_path] = codes

        # Install fixed clock before importing any user code
        if setup.get("fixed_time") is not None:
            self.restore_clock = install_fixed_clock(setup["fixed_time"])

        self.active_setup = setup

        # When pinned, keep workspace search dirs OFF sys.path so default PathFinder can never
        # load unpinned .so/.pyc workspace modules; _DoorMetaPathFinder serves all pinned modules.
        if self.pinned_sources is None:
            for d in reversed(self.search_dirs):
                if d not in sys.path:
                    sys.path.insert(0, d)
        else:
            search_real = {os.path.realpath(d) for d in self.search_dirs}
            sys.path[:] = [
                p for p in sys.path
                if (
                    _is_interpreter_site_dir(os.path.realpath(os.path.abspath(p or ".")))
                    or (
                        os.path.realpath(os.path.abspath(p or ".")) not in search_real
                        and not is_contained_or_equal(
                            self.real_root, os.path.realpath(os.path.abspath(p or "."))
                        )
                    )
                )
            ]

        # Python swaps operate at module granularity (matching JS): fail closed if any real
        # file is targeted by both a callable prompt/file and a swapped prompt or substitution.
        callable_real_paths = set(self.module_file_map.values())
        if self.target_file is not None:
            callable_real_paths.add(self.target_file)
        for spec_entries in swapped_module_specs.values():
            for rf, _sub, _ops in spec_entries:
                lex_f = os.path.normpath(os.path.join(self.real_root, rf))
                if os.path.lexists(lex_f) and os.path.realpath(lex_f) in callable_real_paths:
                    require_frame(False)
        for spec in substitutions:
            real_sub = self._resolve_module_file(spec)
            if real_sub is not None and real_sub in callable_real_paths:
                require_frame(False)

        swapped_modules = {}
        swapped_lexical_to_real = {}
        for spec_entries in swapped_module_specs.values():
            for rf, _sub, _ops in spec_entries:
                lex_f = os.path.normpath(os.path.join(self.real_root, rf))
                if os.path.lexists(lex_f):
                    real_f = os.path.realpath(lex_f)
                    if is_contained_in(self.real_root, real_f):
                        swapped_lexical_to_real[lex_f] = real_f
        for spec in substitutions:
            norm_spec = spec[2:] if spec.startswith("./") else spec
            if is_safe_relative_path(norm_spec):
                lex_s = os.path.normpath(os.path.join(self.real_root, norm_spec))
                if is_contained_in(self.real_root, lex_s) and os.path.lexists(lex_s):
                    real_s = os.path.realpath(lex_s)
                    if is_contained_in(self.real_root, real_s):
                        swapped_lexical_to_real[lex_s] = real_s
        self.finder = _DoorMetaPathFinder(
            self.real_root,
            self.search_dirs,
            self.pinned_sources,
            self.pinned_lexical_to_real,
            swapped_modules,
            swapped_real_paths,
            swapped_lexical_to_real,
            import_aliases,
            allowed_ns_pkgs,
            self._raise_hash_violation,
            self._load_module_for_file,
            self._verified_loaded_paths,
            self._loaded_by_real_path,
        )
        # Evict stdlib modules loaded solely by this door bootstrap if a workspace module with
        # the same top-level name exists in search_dirs (matching `python3 app.py` behavior),
        # while keeping door's own module references intact and guarding stdlib callers in finder.
        workspace_top_names = set()
        for base in self.search_dirs:
            if self.finder._is_in_root_interpreter_path(base):
                continue
            try:
                entries = os.listdir(base)
            except OSError:
                continue
            for ent in entries:
                if ent.endswith(".py") and len(ent) > 3:
                    workspace_top_names.add(ent[:-3])
                elif os.path.isfile(os.path.join(base, ent, "__init__.py")):
                    workspace_top_names.add(ent)
        if self.pinned_lexical_to_real is not None:
            for base in self.search_dirs:
                base_prefix = os.path.normpath(os.path.abspath(base)) + os.sep
                for lex_p in self.pinned_lexical_to_real:
                    if lex_p.startswith(base_prefix):
                        rel_tail = lex_p[len(base_prefix):]
                        parts = rel_tail.split(os.sep)
                        if len(parts) == 1 and parts[0].endswith(".py"):
                            workspace_top_names.add(parts[0][:-3])
                        elif len(parts) >= 2 and parts[1] == "__init__.py":
                            workspace_top_names.add(parts[0])
        for mod_key in list(sys.modules.keys()):
            top_name = mod_key.split(".", 1)[0]
            if (
                top_name in workspace_top_names
                and top_name not in _PRE_DOOR_SYS_MODULES
                and top_name not in _DOOR_PROTECTED_STDLIB
                and top_name not in sys.builtin_module_names
                and not top_name.startswith("_")
            ):
                sys.modules.pop(mod_key, None)
        sys.meta_path.insert(0, self.finder)

        try:
            # 1. Build ALL swapped modules FIRST and expose them via self.finder._swapped.
            #    Only pre-cache top-level (non-dotted) modules in sys.modules; dotted submodules
            #    resolve through _SwappedModuleLoader on import so parent `__init__.py` doing
            #    `import pkg.sub; pkg.sub.fn` gets automatic parent attribute attachment.
            for mod_name, spec_entries in swapped_module_specs.items():
                async_ops = set()
                cand_mod_names = {mod_name}
                for rf, _s, _o in spec_entries:
                    cand_mod_names.add(self._module_name_for_rel(rf))
                    for alias_key, alias_target in import_aliases.items():
                        if alias_target == mod_name:
                            cand_mod_names.add(alias_key)
                for rf, _s, _o in spec_entries:
                    async_ops.update(self._inspect_async_ops(rf, cand_mod_names))
                mod_obj = self._build_swapped_module(
                    mod_name,
                    [(s, o) for (_rf, s, o) in spec_entries],
                    {},
                    async_ops=async_ops,
                    from_modules=True,
                )
                swapped_modules[mod_name] = mod_obj
                if "." not in mod_name:
                    sys.modules[mod_name] = mod_obj

            for spec, sub in substitutions.items():
                norm_spec = spec[2:] if spec.startswith("./") else spec
                mod_name = self._module_name_for_rel(norm_spec) if norm_spec.endswith(".py") or "/" in norm_spec else norm_spec
                if "." in mod_name and "/" not in mod_name:
                    mod_parts = mod_name.split(".")
                    for idx in range(1, len(mod_parts)):
                        allowed_ns_pkgs.add(".".join(mod_parts[:idx]))
                if mod_name not in swapped_modules:
                    sub_mod_names = {mod_name, spec}
                    for alias_key, alias_target in import_aliases.items():
                        if alias_target == mod_name:
                            sub_mod_names.add(alias_key)
                    async_ops = self._inspect_async_ops(norm_spec, sub_mod_names)
                    mod_obj = self._build_swapped_module(
                        mod_name, [(sub, {})], {}, async_ops=async_ops, from_modules=False
                    )
                    swapped_modules[mod_name] = mod_obj
                    if "." not in mod_name:
                        sys.modules[mod_name] = mod_obj
                if spec != mod_name:
                    swapped_modules[spec] = swapped_modules[mod_name]
                real_sub = self._resolve_module_file(spec)
                if real_sub is not None:
                    swapped_real_paths.setdefault(real_sub, mod_name)

            def _validate_error_class(cls) -> type:
                if not (
                    isinstance(cls, type)
                    and issubclass(cls, Exception)
                    and cls.__module__ != "builtins"
                    and not issubclass(cls, HARD_SYSTEM_EXCEPTION_TYPES)
                ):
                    raise ValueError("invalid-declared-error-class")
                return cls

            # 2. Extract self-defined error classes from swapped modules and re-export them onto
            #    their swapped module objects BEFORE importing parent packages (`__init__.py`).
            #    Retry deferred cross-swap dependencies across passes so dict order never matters.
            isolated_cache = {}
            deferred_temp_pkgs = set()
            resolved_error_classes = []
            pending_self = [s for s in error_specs if s[3] in swapped_real_paths]
            while pending_self:
                progressed = False
                next_pending = []
                last_err = None
                for spec in pending_self:
                    prompt_path, code, err_file, real_err, err_sym = spec
                    try:
                        err_mod = isolated_cache.get(real_err)
                        if err_mod is None:
                            err_mod = self._load_file_isolated(
                                real_err,
                                f"__pdd_err_{len(isolated_cache)}",
                                rel_file=err_file,
                                defer_parent_init=True,
                                deferred_pkgs=deferred_temp_pkgs,
                                record_loaded=False,
                            )
                            isolated_cache[real_err] = err_mod
                        err_cls = _validate_error_class(getattr(err_mod, err_sym, None))
                        swapped_mod_obj = swapped_modules.get(swapped_real_paths[real_err])
                        if swapped_mod_obj is not None:
                            setattr(swapped_mod_obj, err_sym, err_cls)
                        resolved_error_classes.append((prompt_path, code, err_cls))
                        progressed = True
                    except (ImportError, AttributeError) as err:
                        last_err = err
                        next_pending.append(spec)
                if not progressed:
                    assert last_err is not None
                    raise last_err
                pending_self = next_pending

            # 3. Materialize real parent packages deferred during step 2, re-attach any cached
            #    sibling submodules that were imported onto temporary shells, and attach completed
            #    swapped submodules onto their real parent packages.
            if deferred_temp_pkgs:
                for mod_name in list(swapped_modules.keys()):
                    if "." in mod_name and "/" not in mod_name and "\\" not in mod_name and not mod_name.endswith(".py"):
                        parts = mod_name.split(".")
                        if any(".".join(parts[:i]) in deferred_temp_pkgs for i in range(1, len(parts))):
                            sys.modules.pop(mod_name, None)
            for pkg_name in sorted(deferred_temp_pkgs, key=lambda s: (s.count("."), s)):
                importlib.import_module(pkg_name)
            if deferred_temp_pkgs:
                for cached_name, cached_mod in sorted(
                    list(sys.modules.items()), key=lambda kv: (kv[0].count("."), kv[0])
                ):
                    if not isinstance(cached_mod, types.ModuleType) or "." not in cached_name:
                        continue
                    parent_name, _, leaf = cached_name.rpartition(".")
                    if parent_name in deferred_temp_pkgs:
                        parent_mod = sys.modules.get(parent_name)
                        if parent_mod is not None and leaf not in parent_mod.__dict__:
                            setattr(parent_mod, leaf, cached_mod)
            for mod_name, mod_obj in list(swapped_modules.items()):
                if "." in mod_name and "/" not in mod_name and "\\" not in mod_name and not mod_name.endswith(".py"):
                    pkg_name, _, leaf = mod_name.rpartition(".")
                    pkg = importlib.import_module(pkg_name)
                    sys.modules.setdefault(mod_name, mod_obj)
                    if leaf not in pkg.__dict__ or isinstance(pkg.__dict__[leaf], types.ModuleType):
                        setattr(pkg, leaf, mod_obj)

            # 4. Resolve remaining (unswapped) error classes now that swaps & packages are wired.
            for prompt_path, code, err_file, real_err, err_sym in error_specs:
                if real_err not in swapped_real_paths:
                    err_mod = self._load_module_for_file(err_file, real_err)
                    err_cls = _validate_error_class(getattr(err_mod, err_sym, None))
                    resolved_error_classes.append((prompt_path, code, err_cls))

            for prompt_path, code, err_cls in resolved_error_classes:
                self.prompt_error_classes.setdefault(prompt_path, []).append((err_cls, code))
                self.prompt_error_by_code.setdefault(prompt_path, {})[code] = err_cls
                swap_target = swap_prompt_by_key.get(prompt_path)
                if swap_target and swap_target != prompt_path:
                    self.prompt_error_by_code.setdefault(swap_target, {})[code] = err_cls

            # 5. In single-module mode, load target module now so hash violations surface at setup time.
            if not self.modules_cfg and self.target_file is not None:
                rel_target = (
                    setup["file"]
                    if isinstance(setup.get("file"), str)
                    else (
                        self.target_rel_file
                        if self.target_rel_file is not None
                        else os.path.relpath(self.target_file, self.real_root).replace(os.sep, "/")
                    )
                )
                self.loaded_target_module = self._load_module_for_file(rel_target, self.target_file)
        except self._hash_exc_cls:
            self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
            return False
        except _ProtocolError:
            raise
        except BaseException:
            if self.hash_violation:
                self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
            else:
                self.send({"v": VERSION, "error": {"code": "module-load-failed"}})
            return False

        if self.hash_violation:
            self.send({"v": VERSION, "error": {"code": "door-hash-mismatch"}})
            return False

        if self.loaded_target_module is None and not self.modules_cfg:
            self.send({"v": VERSION, "error": {"code": "module-load-failed"}})
            return False

        self.seen_setup = True
        self.send({"v": VERSION, "setup_ok": True})
        return True

    def _is_project_callable(self, fn, mod) -> bool:
        fn_mod_name = getattr(fn, "__module__", None)
        if not isinstance(fn_mod_name, str) or not fn_mod_name:
            return False
        if fn_mod_name == getattr(mod, "__name__", None):
            return True
        owner_mod = sys.modules.get(fn_mod_name)
        owner_file = getattr(owner_mod, "__file__", None) if owner_mod is not None else None
        if isinstance(owner_file, str) and owner_file:
            real_owner = os.path.realpath(os.path.abspath(owner_file))
            if is_contained_in(self.real_root, real_owner):
                return True
        return False

    def _resolve_execute_params(self, fn, orig_declared: 'list[str] | None') -> 'list[str] | None':
        if not orig_declared:
            return None
        try:
            sig = inspect.signature(fn)
        except (ValueError, TypeError):
            return []
        params = list(sig.parameters.values())
        non_ports = [
            p for p in params
            if p.name != "ports"
            and p.kind in (
                inspect.Parameter.POSITIONAL_ONLY,
                inspect.Parameter.POSITIONAL_OR_KEYWORD,
                inspect.Parameter.KEYWORD_ONLY,
            )
        ]
        has_var_kw = any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params)
        if len(non_ports) == 1 and not has_var_kw:
            if len(orig_declared) == 1 and non_ports[0].name == orig_declared[0]:
                return orig_declared
            return []
        if non_ports or has_var_kw:
            non_ports_names = {p.name for p in non_ports}
            if has_var_kw or set(orig_declared).issubset(non_ports_names):
                return orig_declared
        return []

    def _invoke_callable(self, fn, call_input, declared_params: 'list[str] | None', ports):
        sig = inspect.signature(fn)
        params = list(sig.parameters.values())
        ports_param = next((p for p in params if p.name == "ports"), None)
        accepts_ports = ports_param is not None
        ports_is_pos_only = (
            ports_param is not None and ports_param.kind == inspect.Parameter.POSITIONAL_ONLY
        )
        has_var_kw = any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params)
        non_ports_sig = [p for p in params if p.name != "ports"]

        if declared_params is not None:
            if len(declared_params) == 0:
                if (isinstance(call_input, dict) and not call_input and not non_ports_sig) or (
                    not non_ports_sig and not has_var_kw
                ):
                    if not accepts_ports:
                        return fn()
                    return fn(ports) if ports_is_pos_only else fn(ports=ports)
                # Fall through to structured-input binding when declared_params is empty
                # and the callable expects an input parameter (matches single-file & JS parity).
            elif isinstance(call_input, dict) and (
                has_var_kw
                or any(p.name in declared_params for p in non_ports_sig)
                or set(call_input.keys()).issubset(set(declared_params))
            ):
                pos_only_params = [
                    p for p in params if p.kind == inspect.Parameter.POSITIONAL_ONLY
                ]
                pos_only_names = {p.name for p in pos_only_params}
                last_supplied = -1
                for idx, p in enumerate(pos_only_params):
                    if (p.name in call_input and p.name in declared_params) or (
                        p.name == "ports" and "ports" not in declared_params
                    ):
                        last_supplied = idx
                pos_args = []
                ports_passed_pos = False
                for idx in range(last_supplied + 1):
                    p = pos_only_params[idx]
                    if p.name in call_input and p.name in declared_params:
                        pos_args.append(call_input[p.name])
                    elif p.name == "ports" and "ports" not in declared_params:
                        pos_args.append(ports)
                        ports_passed_pos = True
                    elif p.default is not inspect.Parameter.empty:
                        pos_args.append(p.default)
                    else:
                        break
                kwargs = {
                    n: call_input[n]
                    for n in declared_params
                    if n in call_input and n not in pos_only_names
                }
                if accepts_ports and "ports" not in declared_params and not ports_passed_pos:
                    kwargs["ports"] = ports
                return fn(*pos_args, **kwargs)
            # Non-dict scalar input falls through to the unified signature-aware binder below.

        # Single-module heuristic when params list was not supplied explicitly.
        if declared_params is None and isinstance(call_input, dict):
            non_ports = [
                p for p in params
                if p.name != "ports" and p.kind in (
                    inspect.Parameter.POSITIONAL_ONLY,
                    inspect.Parameter.POSITIONAL_OR_KEYWORD,
                    inspect.Parameter.KEYWORD_ONLY,
                )
            ]
            non_ports_names = {p.name for p in non_ports}
            single_input_style = (
                len(non_ports) == 1
                and (
                    non_ports[0].name in ("input", "payload", "args", "data", "req", "request", "body", "event")
                    or (
                        getattr(fn, "__name__", None) == "execute"
                        and non_ports[0].default is inspect.Parameter.empty
                    )
                )
            )
            if not single_input_style and (
                (not call_input)
                or (call_input and (set(call_input.keys()).issubset(non_ports_names) or has_var_kw))
            ):
                pos_only_params = [p for p in params if p.kind == inspect.Parameter.POSITIONAL_ONLY]
                pos_only_names = {p.name for p in pos_only_params}
                last_supplied = -1
                for idx, p in enumerate(pos_only_params):
                    if p.name == "ports" or p.name in call_input:
                        last_supplied = idx
                pos_args = []
                ports_passed_pos = False
                for idx in range(last_supplied + 1):
                    p = pos_only_params[idx]
                    if p.name == "ports":
                        pos_args.append(ports)
                        ports_passed_pos = True
                    elif p.name in call_input:
                        pos_args.append(call_input[p.name])
                    elif p.default is not inspect.Parameter.empty:
                        pos_args.append(p.default)
                    else:
                        break
                kwargs = {
                    k: v
                    for k, v in call_input.items()
                    if k not in pos_only_names and (not accepts_ports or ports_passed_pos or k != "ports")
                }
                if accepts_ports and not ports_passed_pos:
                    kwargs["ports"] = ports
                return fn(*pos_args, **kwargs)

        positional = [
            p for p in params
            if p.kind in (
                inspect.Parameter.POSITIONAL_ONLY,
                inspect.Parameter.POSITIONAL_OR_KEYWORD,
            )
        ]
        has_var_pos = any(p.kind == inspect.Parameter.VAR_POSITIONAL for p in params)
        kwonly_non_ports = [
            p for p in params
            if p.kind == inspect.Parameter.KEYWORD_ONLY and p.name != "ports"
        ]
        non_ports_pos = [p for p in positional if p.name != "ports"]
        if (
            isinstance(call_input, dict)
            and len(non_ports_pos) == 0
            and not has_var_pos
            and len(kwonly_non_ports) == 0
            and has_var_kw
        ):
            if not accepts_ports:
                return fn(**call_input)
            if ports_is_pos_only:
                return fn(ports, **call_input)
            kw = dict(call_input)
            kw["ports"] = ports
            return fn(**kw)

        if accepts_ports:
            if not ports_is_pos_only:
                if len(non_ports_pos) == 0 and not has_var_pos:
                    if len(kwonly_non_ports) == 1:
                        return fn(**{kwonly_non_ports[0].name: call_input, "ports": ports})
                    if not has_var_kw:
                        return fn(ports=ports)
                ports_idx = next((i for i, p in enumerate(positional) if p.name == "ports"), -1)
                if ports_idx == 0 and len(non_ports_pos) >= 1:
                    first_non = non_ports_pos[0]
                    if first_non.kind == inspect.Parameter.POSITIONAL_OR_KEYWORD:
                        return fn(**{first_non.name: call_input, "ports": ports})
                    return fn(ports, call_input)
                return fn(call_input, ports=ports)
            ports_idx = next(
                (i for i, p in enumerate(positional) if p.name == "ports"),
                -1,
            )
            first_non_ports_idx = next(
                (i for i, p in enumerate(positional) if p.name != "ports"),
                None,
            )
            if first_non_ports_idx is not None:
                end_idx = max(ports_idx, first_non_ports_idx)
                pos_args = []
                for idx in range(end_idx + 1):
                    p = positional[idx]
                    if idx == ports_idx:
                        pos_args.append(ports)
                    elif idx == first_non_ports_idx:
                        pos_args.append(call_input)
                    elif p.default is not inspect.Parameter.empty:
                        pos_args.append(p.default)
                    else:
                        break
                return fn(*pos_args)
            if len(kwonly_non_ports) == 1:
                return fn(ports, **{kwonly_non_ports[0].name: call_input})
            if has_var_pos:
                return fn(ports, call_input)
            return fn(ports)
        if len(positional) == 0 and not has_var_pos:
            if len(kwonly_non_ports) == 1:
                return fn(**{kwonly_non_ports[0].name: call_input})
            if not has_var_kw:
                return fn()
        return fn(call_input)

    def serve_call(self, frame: dict) -> None:
        require_frame(self.seen_setup)
        require_frame(shape(frame, "v", "id", "call") and frame["v"] == VERSION)
        self.seen_call = True
        cid = frame["id"]
        call = frame["call"]
        require_frame(is_safe_positive_int(cid) and cid > self.previous_id)
        self.previous_id = cid
        require_frame(
            shape(call, "op", "input")
            or (
                shape(call, "prompt", "op", "input")
                and isinstance(call["prompt"], str)
                and 0 < len(call["prompt"]) <= 512
            )
        )
        require_frame(isinstance(call["op"], str) and 0 < len(call["op"]) <= 128)

        prompt_path = call.get("prompt")
        op = call["op"]
        call_input = call["input"]

        prev_id = self.current_id
        self.current_id = cid
        port_active = [True, 0]
        call_guard = {"lock": threading.Lock(), "refusal": None, "pending_coros": []}
        call_ctx = (cid, port_active, prev_id, call_guard)
        ctx_token = _ACTIVE_CALL_CTX.set(call_ctx)

        def _scoped_port_call(port_op, args, _cid=cid, _active=port_active, _ctx=call_ctx):
            if not _active[0]:
                raise RuntimeError("door-port-inactive")
            return self.ask("port", {"op": port_op, "args": args}, expected_call_id=_cid, fallback_ctx=_ctx)

        def _scoped_port_invoke(p, o, inp, _cid=cid, _active=port_active, _ctx=call_ctx):
            if not _active[0]:
                raise RuntimeError("door-port-inactive")
            return self.ask("invoke", {"prompt": p, "op": o, "input": inp}, expected_call_id=_cid, fallback_ctx=_ctx)

        ports = types.SimpleNamespace(
            setup=self.active_setup,
            call=_scoped_port_call,
            invoke=_scoped_port_invoke,
        )

        reply = None
        try:
            if self.modules_cfg:
                if not prompt_path or prompt_path not in self.module_file_map:
                    self.send({"id": cid, "error": {"code": "door-application-error"}})
                    return
                target_cfg = self.modules_cfg[prompt_path]
                ops_allow = target_cfg["operations"]
                if ops_allow and op not in ops_allow:
                    self.send({"id": cid, "error": {"code": "door-application-error"}})
                    return
                mod = self._load_module_for_file(target_cfg["file"], self.module_file_map[prompt_path])
                dispatch_fn = getattr(mod, "dispatch", None)
                if callable(dispatch_fn) and self._is_project_callable(dispatch_fn, mod):
                    result = dispatch_fn(prompt_path, op, call_input, ports)
                else:
                    fn = None if (not ops_allow and op.startswith("_")) else getattr(mod, op, None)
                    if callable(fn) and not ops_allow and not self._is_project_callable(fn, mod):
                        fn = None
                    raw_declared = ops_allow.get(op)
                    if not callable(fn):
                        fn = getattr(mod, "execute", None)
                        if not callable(fn):
                            self.send({"id": cid, "error": {"code": "door-application-error"}})
                            return
                        declared_params = self._resolve_execute_params(fn, raw_declared)
                    else:
                        declared_params = None if raw_declared == [] else raw_declared
                    result = self._invoke_callable(fn, call_input, declared_params, ports)
            else:
                mod = self.loaded_target_module
                if mod is None:
                    self.send({"id": cid, "error": {"code": "door-application-error"}})
                    return
                dispatch_fn = getattr(mod, "dispatch", None)
                if callable(dispatch_fn) and self._is_project_callable(dispatch_fn, mod):
                    result = dispatch_fn(prompt_path, op, call_input, ports)
                else:
                    export_name = (self.active_setup or {}).get("export")
                    explicit_single_op = isinstance(export_name, str) and op == export_name
                    fn = None if (not explicit_single_op and op.startswith("_")) else getattr(mod, op, None)
                    if callable(fn) and not explicit_single_op and not self._is_project_callable(fn, mod):
                        fn = None
                    used_export_fallback = False
                    used_execute_fallback = False
                    if not callable(fn) and isinstance(export_name, str):
                        fn = getattr(mod, export_name, None)
                        used_export_fallback = callable(fn)
                    if not callable(fn):
                        fn = getattr(mod, "execute", None)
                        used_execute_fallback = True
                    if not callable(fn):
                        self.send({"id": cid, "error": {"code": "door-application-error"}})
                        return
                    raw_params = (self.active_setup or {}).get("params")
                    applies_export_params = (
                        export_name is None
                        or explicit_single_op
                        or used_export_fallback
                        or used_execute_fallback
                    )
                    if not applies_export_params:
                        declared_params = None
                    elif used_execute_fallback:
                        declared_params = self._resolve_execute_params(fn, raw_params)
                    else:
                        declared_params = None if raw_params == [] else raw_params
                    result = self._invoke_callable(fn, call_input, declared_params, ports)

            if inspect.isawaitable(result):
                result = self._run_coroutine(result)
            # Validate JSON serializability & frame size before sending so non-JSON return
            # values reply cleanly with door-application-error instead of killing the process.
            candidate = {"id": cid, "result": result}
            if bounded_json_dumps(candidate, LIMIT - 1, coerce_non_finite=True) is None:
                reply = {"error": {"code": "door-application-error"}}
            else:
                reply = {"result": result}
        except self._hash_exc_cls as exc:
            if self._is_genuine_hash_violation(exc):
                reply = {"error": {"code": "door-hash-mismatch", "declared": False}}
            else:
                reply = {"error": {"code": "door-application-error"}}
        except _ProtocolError:
            raise
        except Exception as exc:
            if self.hash_violation:
                reply = {"error": {"code": "door-hash-mismatch", "declared": False}}
            else:
                route_codes = set(self.declared_errors)
                route_classes = []
                if prompt_path and prompt_path in self.modules_cfg:
                    route_codes |= self.prompt_error_codes.get(prompt_path, set())
                    route_classes = self.prompt_error_classes.get(prompt_path, [])
                elif not prompt_path and len(self.prompt_error_classes) == 1:
                    only_prompt, only_classes = next(iter(self.prompt_error_classes.items()))
                    route_codes |= self.prompt_error_codes.get(only_prompt, set())
                    route_classes = only_classes
                try:
                    sanitized = sanitize_application_error(
                        exc,
                        route_codes,
                        route_classes,
                    )
                except BaseException:
                    sanitized = {"code": "door-application-error"}
                reply = {"error": sanitized}
        except BaseException:
            if self.hash_violation:
                reply = {"error": {"code": "door-hash-mismatch", "declared": False}}
            else:
                reply = {"error": {"code": "door-application-error"}}
        finally:
            unawaited_detected = False
            with call_guard["lock"]:
                pending_coros = list(call_guard["pending_coros"])
                call_guard["pending_coros"].clear()
            for awaited_flag, coro in pending_coros:
                if not awaited_flag:
                    unawaited_detected = True
                    if coro is not None:
                        try:
                            coro.close()
                        except Exception:
                            pass
            if unawaited_detected:
                with call_guard["lock"]:
                    if call_guard["refusal"] is None:
                        call_guard["refusal"] = "reply-not-awaited"
                try:
                    sys.stderr.write(f"door-v2-py: {op}: reply-not-awaited\n")
                    sys.stderr.flush()
                except OSError:
                    pass
            with call_guard["lock"]:
                refusal_reason = call_guard["refusal"]
            if (
                refusal_reason is not None
                and reply is not None
                and not self.hash_violation
                and not (
                    isinstance(reply.get("error"), dict)
                    and reply["error"].get("code") == "door-hash-mismatch"
                )
            ):
                reply = {"error": {"code": "door-application-error"}}
            with self._wire_cv:
                drain_marked = (
                    self._event_loop_tid is not None
                    and threading.get_ident() == self._event_loop_tid
                )
                if drain_marked:
                    self._loop_thread_blocked_depth += 1
                try:
                    port_active[0] = False
                    self._wire_cv.notify_all()
                    while port_active[1] > 0:
                        self._wire_cv.wait()
                    self.current_id = prev_id
                    self._wire_cv.notify_all()
                finally:
                    if drain_marked:
                        self._loop_thread_blocked_depth -= 1
            for k in [k for k in self._async_swap_locks if k[0] == cid]:
                self._async_swap_locks.pop(k, None)
            _ACTIVE_CALL_CTX.reset(ctx_token)

        if self.broken:
            raise _ProtocolError("door-invalid-frame")
        if self.hash_violation:
            self.send({"id": cid, "error": {"code": "door-hash-mismatch", "declared": False}})
            return
        out_frame = {"id": cid, **reply}
        if bounded_json_dumps(out_frame, LIMIT - 1, coerce_non_finite=True) is None:
            if "error" in reply and isinstance(reply["error"], dict):
                err_slim = dict(reply["error"])
                err_slim.pop("details", None)
                cand_slim = {"id": cid, "error": err_slim}
                if bounded_json_dumps(cand_slim, LIMIT - 1, coerce_non_finite=True) is not None:
                    out_frame = cand_slim
                else:
                    err_slim.pop("message", None)
                    cand_code = {"id": cid, "error": err_slim}
                    if bounded_json_dumps(cand_code, LIMIT - 1, coerce_non_finite=True) is not None:
                        out_frame = cand_code
                    else:
                        out_frame = {"id": cid, "error": {"code": "door-application-error"}}
            else:
                out_frame = {"id": cid, "error": {"code": "door-application-error"}}
        self.send(out_frame)

    def run(self) -> None:
        try:
            while True:
                frame = self.receive()
                if frame is _EOF:
                    break
                if shape(frame, "v", "setup"):
                    require_frame(frame["v"] == VERSION and not self.seen_setup and not self.seen_call)
                    if not self.handle_setup(frame["setup"]):
                        return
                    continue
                self.serve_call(frame)
                if self.hash_violation:
                    return
        finally:
            if self._event_loop is not None and not self._event_loop.is_closed():
                try:
                    self._event_loop.run_until_complete(self._event_loop.shutdown_asyncgens())
                except Exception:
                    pass
                finally:
                    self._event_loop.close()
                    asyncio.set_event_loop(None)
            if self._swap_executor is not None:
                self._swap_executor.shutdown(wait=False)
                self._swap_executor = None
            if self.restore_clock is not None:
                self.restore_clock()
            if self.finder is not None and self.finder in sys.meta_path:
                sys.meta_path.remove(self.finder)


def parse_cli_args(argv: 'list[str]') -> 'tuple[str | None, str | None]':
    root_arg = None
    target_arg = None
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--root":
            require_frame(root_arg is None and i + 1 < len(argv) and len(argv[i + 1]) > 0)
            root_arg = argv[i + 1]
            i += 2
        elif arg.startswith("--root="):
            val = arg[len("--root="):]
            require_frame(root_arg is None and len(val) > 0)
            root_arg = val
            i += 1
        elif arg.startswith("-"):
            raise _ProtocolError("door-invalid-frame")
        else:
            require_frame(target_arg is None and len(arg) > 0)
            target_arg = arg
            i += 1
    return root_arg, target_arg


def _open_isolated_wire_io():
    """Duplicate fd 1 for protocol stdout (redirecting fd 1 -> fd 2) and fd 0 for protocol stdin
    (redirecting fd 0 -> devnull) so user prints, reads, C extensions, and subprocesses never corrupt
    or steal protocol frames."""
    global _PRE_ISOLATED_WIRE_FD
    if _BOOT_ISOLATE_FAILED:
        raise _ProtocolError("door-invalid-frame")
    try:
        if _PRE_ISOLATED_WIRE_FD is not None:
            wire_fd = _PRE_ISOLATED_WIRE_FD
            _PRE_ISOLATED_WIRE_FD = None
        else:
            sys.stdout.flush()
            wire_fd = os.dup(1)
            os.dup2(2, 1)
            sys.stdout = sys.stderr
        wire_buf = os.fdopen(wire_fd, "wb", buffering=0)
    except OSError:
        raise _ProtocolError("door-invalid-frame")
    stdin_buf = sys.stdin.buffer
    try:
        in_fd = os.dup(0)
        devnull_fd = os.open(os.devnull, os.O_RDONLY)
        try:
            os.dup2(devnull_fd, 0)
        finally:
            os.close(devnull_fd)
        try:
            sys.stdin = open(os.devnull, "r", encoding="utf-8")
        except OSError:
            pass
        stdin_buf = os.fdopen(in_fd, "rb")
    except OSError:
        stdin_buf = sys.stdin.buffer
    return stdin_buf, wire_buf


def main() -> None:
    wire_buf = None
    stdin_buf = None
    try:
        stdin_buf, wire_buf = _open_isolated_wire_io()
        root_arg, target_arg = parse_cli_args(sys.argv[1:])
        explicit_root = os.path.realpath(os.path.abspath(root_arg)) if root_arg is not None else None
        target_file = None
        target_rel_file = None
        search_dirs = []

        if target_arg is not None:
            raw_target = (
                os.path.abspath(target_arg)
                if os.path.isabs(target_arg) or explicit_root is None
                else os.path.abspath(os.path.join(explicit_root, target_arg))
            )
            real_target = os.path.realpath(raw_target)
            if explicit_root is not None:
                require_frame(is_contained_or_equal(explicit_root, real_target))
                real_root = explicit_root
            elif os.path.isdir(real_target):
                real_root = real_target
            else:
                real_root = os.path.dirname(real_target)

            if os.path.isfile(real_target):
                target_file = real_target
                lex_norm = os.path.normpath(raw_target)
                if is_contained_in(real_root, lex_norm):
                    target_rel_file = os.path.relpath(lex_norm, real_root).replace(os.sep, "/")
                search_dirs.append(real_root)
                parent_dir = os.path.dirname(real_target)
                if parent_dir != real_root and not os.path.exists(os.path.join(parent_dir, "__init__.py")):
                    search_dirs.append(parent_dir)
            elif os.path.isdir(real_target):
                search_dirs.append(real_target)
                if real_root not in search_dirs:
                    search_dirs.append(real_root)
            else:
                raise _ProtocolError("door-invalid-frame")
        else:
            real_root = explicit_root if explicit_root is not None else os.path.realpath(os.getcwd())
            search_dirs.append(real_root)

        # Preserve in-root PYTHONPATH and editable `.pth` source roots (e.g. `<root>/src`) inside
        # `search_dirs` so imports resolve through `_DoorMetaPathFinder` under full hash pinning.
        for extra_dir in _ENV_PY_PATH_LIST + _INITIAL_USER_SYS_PATHS:
            if (
                extra_dir != _SCRIPT_DIR
                and is_contained_in(real_root, extra_dir)
                and os.path.isdir(extra_dir)
                and extra_dir not in search_dirs
            ):
                search_dirs.append(extra_dir)

        session = DoorSession(real_root, target_file, search_dirs, stdin_buf, wire_buf, target_rel_file=target_rel_file)
        session.run()
    except _ProtocolError as err:
        sys.stderr.write(f"{err.code}\n")
        sys.stderr.flush()
        sys.exit(1)
    except Exception as err:
        sys.stderr.write(f"{err}\n")
        sys.stderr.flush()
        sys.exit(1)
    finally:
        if stdin_buf is not None and stdin_buf is not sys.stdin.buffer:
            try:
                stdin_buf.close()
            except Exception:
                pass
        if wire_buf is not None:
            try:
                wire_buf.close()
            except Exception:
                pass


if __name__ == "__main__":
    main()
