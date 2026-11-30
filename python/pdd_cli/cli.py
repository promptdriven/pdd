from __future__ import annotations

import hashlib
import ipaddress
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import sysconfig
from typing import Mapping, Sequence
import uuid

from . import __version__

PACKAGE_NAME = "@promptdriven/pdd"
MAX_WRAPPER_DEPTH = 3
ENTRY_SCRIPTS: dict[str, str] = {
    "pdd": "pdd.mjs",
    "pdd-codex": "pdd-codex.mjs",
    "pdd-claude": "pdd-claude.mjs",
}
_PY_INTERP_RE = re.compile(r"^(?:python(?:\d+(?:\.\d+)*)?|pypy(?:\d+(?:\.\d+)*)?)$")
_SEMVER_PRE_RE = re.compile(r"^(\d+\.\d+\.\d+)-(alpha|a|beta|b|rc)\.?(\d+)$", re.IGNORECASE)
_ARCHIVE_EXT_RE = re.compile(r"\.(?:tgz|tar\.gz|tar|zip|tbz2|tar\.bz2|txz|tar\.xz)$", re.IGNORECASE)
_NON_GIT_PREFIXES = ("file:", "npm:", "workspace:", "link:", "portal:", "patch:")
_HOSTED_SHORTCUTS = frozenset({"github", "gitlab", "bitbucket", "gist", "sourcehut"})
_GIT_TRANSPORT_PREFIXES = (
    "git+https://",
    "git+http://",
    "git+ssh://",
    "git+file://",
    "git+ftp://",
    "git+rsync://",
    "git://",
    "ssh://",
)
_ASCII_HOSTNAME_RE = re.compile(
    r"^[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?)*$"
)
_ASCII_DIGITS_RE = re.compile(r"^[0-9]+$")
_IPV4_OCTET_RE = re.compile(r"^(?:0|[1-9][0-9]{0,2})$")
_IPV6_CHARS_RE = re.compile(r"^[0-9A-Fa-f:.]+$")
_NPM_PKG_NAME_RE = re.compile(r"^(?:@[a-z0-9][a-z0-9._-]*/)?[a-z0-9][a-z0-9._-]*$")
_WIN_DRIVE_RE = re.compile(r"^[A-Za-z]:(?:/|$)")
_PORT_PREFIX_RE = re.compile(r"^[0-9]+(?:/|$)")
_SCP_RE = re.compile(r"^([A-Za-z0-9._-]+)@([^/:@#]+):(.+)$")
_SHORTHAND_OWNER_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*$")
_SHORTHAND_REPO_RE = re.compile(r"^[A-Za-z0-9._-]+$")
_FORBIDDEN_SPEC_CHARS = frozenset(";|&`$'\"\\()")


def _has_forbidden_spec_char(text: str) -> bool:
    for ch in text:
        code = ord(ch)
        if code <= 0x20 or (0x7F <= code <= 0x9F) or code == 0xFEFF or ch.isspace() or ch in _FORBIDDEN_SPEC_CHARS:
            return True
    return False


def _has_clean_segments(segments: list[str]) -> bool:
    return bool(segments) and all(seg and seg not in (".", "..") for seg in segments)


def _is_valid_domain_or_ipv4(host: str | None) -> bool:
    if not host or not _ASCII_HOSTNAME_RE.match(host):
        return False
    labels = host.split(".")
    if _ASCII_DIGITS_RE.match(labels[-1]):
        return len(labels) == 4 and all(_IPV4_OCTET_RE.match(part) and int(part) <= 255 for part in labels)
    return True


def _is_valid_ipv6(ipv6: str) -> bool:
    if not ipv6 or not _IPV6_CHARS_RE.match(ipv6):
        return False
    try:
        ipaddress.IPv6Address(ipv6)
        return True
    except ValueError:
        return False


def _is_valid_port_str(port_str: str) -> bool:
    if not port_str:
        return True
    if not _ASCII_DIGITS_RE.match(port_str):
        return False
    trimmed = port_str.lstrip("0") or "0"
    return len(trimmed) <= 5 and int(trimmed) <= 65535


def _parse_url_host(authority: str) -> str | None:
    if not authority:
        return None
    at_idx = authority.find("@")
    hostport = authority
    if at_idx != -1:
        if authority.find("@", at_idx + 1) != -1:
            return None
        userinfo = authority[:at_idx]
        if "[" in userinfo or "]" in userinfo:
            return None
        hostport = authority[at_idx + 1 :]
    if not hostport:
        return None
    if hostport.startswith("["):
        close_idx = hostport.find("]")
        if close_idx == -1:
            return None
        ipv6 = hostport[1:close_idx]
        if not _is_valid_ipv6(ipv6):
            return None
        port_part = hostport[close_idx + 1 :]
        if port_part and (not port_part.startswith(":") or not _is_valid_port_str(port_part[1:])):
            return None
        return f"[{ipv6}]"
    if "[" in hostport or "]" in hostport:
        return None
    colon_idx = hostport.find(":")
    host = hostport
    if colon_idx != -1:
        if hostport.find(":", colon_idx + 1) != -1:
            return None
        host = hostport[:colon_idx]
        if not _is_valid_port_str(hostport[colon_idx + 1 :]):
            return None
    return host if _is_valid_domain_or_ipv4(host) else None


def _is_direct_git_install_spec(spec: str) -> bool:
    if not spec or spec.startswith("-"):
        return False
    lower = spec.lower()
    if any(lower.startswith(prefix) for prefix in _NON_GIT_PREFIXES):
        return False
    if spec in (".", "..", "~") or spec.startswith(("/", "./", "../", "~/")):
        return False
    if _WIN_DRIVE_RE.match(spec):
        return False

    hash_idx = spec.find("#")
    if hash_idx != -1 and not spec[hash_idx + 1 :]:
        return False
    base = spec if hash_idx == -1 else spec[:hash_idx]
    if not base:
        return False
    base_lower = base.lower()

    # 1. Hosted Git shortcuts: github:, gitlab:, bitbucket:, gist:, sourcehut:
    colon_idx = base.find(":")
    if colon_idx > 0 and "://" not in base:
        scheme = base_lower[:colon_idx]
        if scheme in _HOSTED_SHORTCUTS:
            rest = base[colon_idx + 1 :]
            if not rest or rest.startswith("/") or rest.endswith("/") or ":" in rest or "@" in rest or "?" in rest:
                return False
            if _ARCHIVE_EXT_RE.search(rest):
                return False
            segments = rest.split("/")
            if not _has_clean_segments(segments):
                return False
            if scheme == "gist":
                return len(segments) in (1, 2)
            if scheme == "gitlab":
                return len(segments) >= 2 and "-" not in segments
            return len(segments) == 2

    # 2. Explicit Git transport URLs
    for prefix in _GIT_TRANSPORT_PREFIXES:
        if not base_lower.startswith(prefix):
            continue
        rest = base[len(prefix) :]
        if not rest or "?" in rest:
            return False
        if prefix == "git+file://":
            if _ARCHIVE_EXT_RE.search(rest):
                return False
            trimmed = rest.lstrip("/").rstrip("/")
            return bool(trimmed) and _has_clean_segments(trimmed.split("/"))
        if prefix in ("git+ssh://", "ssh://"):
            first_slash = rest.find("/")
            head = rest if first_slash == -1 else rest[:first_slash]
            at_in_auth = head.find("@")
            if at_in_auth != -1:
                if head.find("@", at_in_auth + 1) != -1:
                    return False
                userinfo = head[:at_in_auth]
                if "[" in userinfo or "]" in userinfo:
                    return False
            host_and_path = rest[at_in_auth + 1 :] if at_in_auth != -1 else rest
            if not host_and_path.startswith("["):
                colon_in_host = host_and_path.find(":")
                slash_in_host = host_and_path.find("/")
                if colon_in_host > 0 and (slash_in_host == -1 or colon_in_host < slash_in_host):
                    host = host_and_path[:colon_in_host]
                    after_colon = host_and_path[colon_in_host + 1 :]
                    if not _PORT_PREFIX_RE.match(after_colon):
                        if not _is_valid_domain_or_ipv4(host) or not after_colon or ":" in after_colon or after_colon.startswith("//"):
                            return False
                        if _ARCHIVE_EXT_RE.search(after_colon):
                            return False
                        trimmed = after_colon.lstrip("/").rstrip("/")
                        return bool(trimmed) and _has_clean_segments(trimmed.split("/"))
        path_start = rest.find("/")
        if path_start == -1:
            return False
        if not _parse_url_host(rest[:path_start]):
            return False
        raw_path = rest[path_start:].rstrip("/")
        if not raw_path or raw_path == "/" or _ARCHIVE_EXT_RE.search(raw_path):
            return False
        return _has_clean_segments(raw_path[1:].split("/"))

    # 3. HTTP / HTTPS URLs: any host ending in <name>.git, or known hosted Git repo URLs.
    if base_lower.startswith(("https://", "http://")):
        if "?" in base:
            return False
        scheme_end = base.find("://") + 3
        path_start = base.find("/", scheme_end)
        if path_start == -1:
            return False
        parsed_host = _parse_url_host(base[scheme_end:path_start])
        if not parsed_host:
            return False
        raw_path = base[path_start:].rstrip("/")
        if not raw_path or raw_path == "/" or _ARCHIVE_EXT_RE.search(raw_path):
            return False
        segments = raw_path[1:].split("/")
        if not _has_clean_segments(segments):
            return False

        last = segments[-1]
        if last.lower().endswith(".git") and len(last) > 4:
            return True

        host = parsed_host.lower()
        if host.startswith("www."):
            host = host[4:]
        if host == "github.com":
            return len(segments) == 2 or (len(segments) >= 4 and segments[2] == "tree")
        if host == "gitlab.com":
            if "-" in segments:
                dash_idx = segments.index("-")
                return dash_idx >= 2 and dash_idx + 2 < len(segments) and segments[dash_idx + 1] == "tree"
            return len(segments) >= 2
        if host == "bitbucket.org":
            return len(segments) == 2 or (len(segments) >= 4 and segments[2] == "src")
        if host == "gist.github.com":
            return len(segments) in (1, 2)
        if host == "git.sr.ht":
            return len(segments) == 2 or (len(segments) >= 4 and segments[2] == "tree")
        return False

    # 4. SCP-style Git specs: user@host.tld:org/repo(.git)
    if colon_idx > 0 and "://" not in base:
        match = _SCP_RE.match(base)
        if match:
            _, host, scp_path = match.groups()
            if "." not in host or not _is_valid_domain_or_ipv4(host):
                return False
            if not scp_path or scp_path.startswith((":", "//")) or _ASCII_DIGITS_RE.match(scp_path) or "?" in scp_path:
                return False
            if _ARCHIVE_EXT_RE.search(scp_path):
                return False
            trimmed = scp_path.lstrip("/").rstrip("/")
            if not trimmed:
                return False
            segs = trimmed.split("/")
            if not _has_clean_segments(segs):
                return False
            last = segs[-1]
            return len(segs) >= 2 or (last.lower().endswith(".git") and len(last) > 4)
        return False

    # 5. Bare GitHub shorthand: owner/repo
    if not base.startswith("@") and "@" not in base and ":" not in base and "?" not in base:
        if _ARCHIVE_EXT_RE.search(base):
            return False
        segments = base.split("/")
        if len(segments) != 2:
            return False
        owner, repo = segments
        if not _SHORTHAND_OWNER_RE.match(owner):
            return False
        if not _SHORTHAND_REPO_RE.match(repo) or repo in (".", "..") or repo.startswith("-"):
            return False
        return True

    return False


def _is_git_install_spec(spec: object) -> bool:
    if not isinstance(spec, str) or not spec or _has_forbidden_spec_char(spec):
        return False
    if _is_direct_git_install_spec(spec):
        return True
    at_idx = spec.find("@", 1)
    if at_idx > 0:
        pkg_name = spec[:at_idx]
        inner_spec = spec[at_idx + 1 :]
        if _NPM_PKG_NAME_RE.match(pkg_name) and inner_spec:
            return _is_direct_git_install_spec(inner_spec)
    return False


def _to_pep440(version: str) -> str:
    raw = version.strip()
    match = _SEMVER_PRE_RE.match(raw)
    if not match:
        return raw
    base, label, num = match.groups()
    low = label.lower()
    prefix = "a" if low.startswith("a") else ("b" if low.startswith("b") else "rc")
    return f"{base}{prefix}{num}"


def _version_matches(pkg_version: str | None, expected_version: str) -> bool:
    if not pkg_version:
        return False
    return pkg_version == expected_version or _to_pep440(pkg_version) == _to_pep440(expected_version)


def _script_for_command(command: str) -> str:
    script = ENTRY_SCRIPTS.get(command)
    if script is None:
        raise ValueError(f"Unsupported pdd entrypoint command: {command}")
    return script


def _real_or_none(path: Path | str | None) -> str | None:
    if not path:
        return None
    try:
        if not os.path.exists(path):
            return None
        return os.path.realpath(path)
    except OSError:
        return None


def _lexical_exe_id(path: Path | str) -> str:
    abs_p = os.path.abspath(path)
    return os.path.join(os.path.realpath(os.path.dirname(abs_p)), os.path.basename(abs_p))


def _resolve_argv0_real(argv0: str | None, env: Mapping[str, str]) -> tuple[str | None, str | None]:
    eff = sys.argv[0] if argv0 is None else argv0
    if not eff:
        return None, None
    has_sep = (os.sep in eff) or (bool(os.altsep) and os.altsep in eff)
    resolved_cmd = eff if has_sep else shutil.which(eff, path=env.get("PATH"))
    if not resolved_cmd:
        return Path(eff).name, None
    return Path(resolved_cmd).name, _real_or_none(resolved_cmd)


def _read_pkg_version(entry_mjs: Path) -> str | None:
    pkg_json = entry_mjs.parent.parent / "package.json"
    try:
        data = json.loads(pkg_json.read_text(encoding="utf-8"))
    except (OSError, ValueError, TypeError):
        return None
    if not isinstance(data, dict) or data.get("name") != PACKAGE_NAME:
        return None
    version = data.get("version")
    return version if isinstance(version, str) and version else None


def _cache_root(env: Mapping[str, str]) -> Path:
    explicit = env.get("PDD_CLI_CACHE_DIR", "").strip()
    if explicit:
        return Path(explicit).expanduser()
    xdg = env.get("XDG_CACHE_HOME", "").strip()
    if xdg:
        return Path(xdg).expanduser()
    home = Path(env.get("HOME") or Path.home())
    if sys.platform == "darwin":
        return home / "Library" / "Caches"
    if os.name == "nt":
        local_app_data = env.get("LOCALAPPDATA", "").strip()
        if local_app_data:
            return Path(local_app_data)
    return home / ".cache"


def _find_installed_on_path(
    version: str,
    env: Mapping[str, str],
    self_path: str | None,
    is_windows: bool | None = None,
    command: str = "pdd",
) -> Path | None:
    raw_path = env.get("PATH", "")
    if not raw_path:
        return None
    script_name = _script_for_command(command)
    win_mode = (os.name == "nt") if is_windows is None else is_windows
    exe_names = (f"{command}.cmd", command) if win_mode else (command,)
    for folder in raw_path.split(os.pathsep):
        if not folder:
            continue
        folder_path = Path(folder)
        for name in exe_names:
            candidate = folder_path / name
            if not candidate.is_file():
                continue
            resolved_str = _real_or_none(candidate)
            if not resolved_str or (self_path and resolved_str == self_path):
                continue
            resolved = Path(resolved_str)
            if resolved.name == script_name and _version_matches(_read_pkg_version(resolved), version):
                return resolved
            if win_mode and name.lower() == f"{command}.cmd":
                for win_entry in (
                    folder_path / "node_modules" / "@promptdriven" / "pdd" / "bin" / script_name,
                    folder_path.parent / "node_modules" / "@promptdriven" / "pdd" / "bin" / script_name,
                ):
                    if win_entry.is_file() and _version_matches(_read_pkg_version(win_entry), version):
                        return win_entry.resolve()
    if command != "pdd":
        pdd_entry = _find_installed_on_path(version, env, None, is_windows=win_mode, command="pdd")
        if pdd_entry is not None:
            sibling = pdd_entry.parent / script_name
            if sibling.is_file() and _version_matches(_read_pkg_version(sibling), version):
                return sibling.resolve()
    return None


def _install_into_cache(
    version: str,
    cache_dir: Path,
    env: Mapping[str, str],
    command: str = "pdd",
) -> tuple[Path | None, str]:
    script_name = _script_for_command(command)
    cached_entry = cache_dir / "node_modules" / "@promptdriven" / "pdd" / "bin" / script_name
    if cached_entry.is_file() and _version_matches(_read_pkg_version(cached_entry), version):
        return cached_entry, ""
    if env.get("PDD_CLI_OFFLINE") == "1":
        return None, f"{PACKAGE_NAME}@{version} is not cached and PDD_CLI_OFFLINE=1 is set."

    npm_bin = env.get("PDD_NPM_BIN", "").strip() or shutil.which("npm", path=env.get("PATH"))
    if not npm_bin:
        return None, "npm was not found on PATH to install @promptdriven/pdd."

    try:
        cache_dir.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        return None, f"Could not create cache directory {cache_dir}: {exc}"

    specs = (
        f"{PACKAGE_NAME}@{version}",
        f"github:promptdriven/pdd#v{version}",
        f"github:promptdriven/pdd#alpha-v{version}",
    )
    last_err = ""
    for spec in specs:
        # npm 12+ defaults allow-git to "none"; root-only keeps transitive Git dependencies blocked.
        git_args = ["--allow-git=root"] if _is_git_install_spec(spec) else []
        proc = subprocess.run(
            [
                npm_bin,
                "install",
                "--prefix",
                str(cache_dir),
                "--ignore-scripts",
                *git_args,
                "--no-audit",
                "--no-fund",
                "--package-lock=false",
                spec,
            ],
            env=dict(env),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        if proc.returncode == 0 and cached_entry.is_file() and _version_matches(_read_pkg_version(cached_entry), version):
            return cached_entry, ""
        last_err = (proc.stderr or proc.stdout or "").strip()
    return None, last_err


def resolve_cli_entry(
    version: str = __version__,
    env: Mapping[str, str] | None = None,
    argv0: str | None = None,
    command: str = "pdd",
) -> tuple[Path | None, str]:
    script_name = _script_for_command(command)
    active_env = os.environ if env is None else env
    explicit = active_env.get("PDD_CLI_JS_ENTRY", "").strip()
    if explicit:
        override = Path(explicit).expanduser()
        if override.is_file():
            resolved_override = override.resolve()
            if command == "pdd" or resolved_override.name == script_name:
                return resolved_override, ""
            sibling = resolved_override.parent / script_name
            if sibling.is_file():
                return sibling, ""
            return None, f"PDD_CLI_JS_ENTRY sibling {script_name} does not exist: {sibling}"
        return None, f"PDD_CLI_JS_ENTRY does not exist: {override}"

    pkg_dir = Path(__file__).resolve().parent
    bundled = pkg_dir / "_bundled" / "bin" / script_name
    if bundled.is_file() and _version_matches(_read_pkg_version(bundled), version):
        return bundled, ""

    if active_env.get("PDD_CLI_IGNORE_CHECKOUT") != "1":
        checkout = pkg_dir.parents[1] / "bin" / script_name
        if checkout.is_file() and _version_matches(_read_pkg_version(checkout), version):
            return checkout, ""

    _, self_real = _resolve_argv0_real(argv0, active_env)
    on_path = _find_installed_on_path(version, active_env, self_real, command=command)
    if on_path is not None:
        return on_path, ""

    cache_dir = _cache_root(active_env) / "pdd-cli" / version
    return _install_into_cache(version, cache_dir, active_env, command=command)


def _extract_shebang_interpreter(text: str) -> str | None:
    lines = text.splitlines()
    if not lines or not lines[0].startswith("#!"):
        return None
    raw = lines[0][2:].strip()
    if not raw:
        return None
    parts = raw.split()
    interp = parts[0]
    if Path(interp).name == "env":
        for token in parts[1:]:
            if not token.startswith("-") and "=" not in token:
                return token
        return None
    return interp


def _belongs_to_current_python_env(candidate: Path, text: str) -> bool:
    try:
        cand_dir = os.path.realpath(candidate.parent)
    except OSError:
        return False
    try:
        if cand_dir == os.path.realpath(Path(sys.executable).parent):
            return True
    except OSError:
        pass
    scripts_dir = sysconfig.get_path("scripts")
    if scripts_dir:
        try:
            if cand_dir == os.path.realpath(scripts_dir):
                return True
        except OSError:
            pass
    interp = _extract_shebang_interpreter(text)
    if interp and ((os.sep in interp) or (bool(os.altsep) and os.altsep in interp)):
        try:
            if _lexical_exe_id(interp) == _lexical_exe_id(sys.executable):
                return True
        except OSError:
            pass
    return False


def _is_own_python_wrapper(candidate: Path, self_real: str | None) -> bool:
    cand_real = _real_or_none(candidate)
    if self_real is not None:
        return cand_real is not None and cand_real == self_real
    try:
        st = candidate.stat()
        if st.st_size > 65536:
            return False
        with candidate.open("rb") as fh:
            head = fh.read(4096)
    except OSError:
        return False
    if not head.startswith(b"#!"):
        return False
    text = head.decode("utf-8", errors="ignore")
    if not re.search(r"\bpdd_cli\b", text):
        return False
    return _belongs_to_current_python_env(candidate, text)


def _set_symlink(link_path: Path, target: str | Path) -> None:
    target_str = str(target)
    try:
        if link_path.is_symlink() and os.readlink(link_path) == target_str:
            return
    except OSError:
        pass
    tmp_link = link_path.parent / f".tmp.{os.getpid()}.{uuid.uuid4().hex}"
    try:
        os.symlink(target_str, tmp_link)
        os.replace(tmp_link, link_path)
    except BaseException:
        try:
            os.unlink(tmp_link)
        except OSError:
            pass
        raise


def _sh_single_quote(value: str) -> str:
    return "'" + value.replace("'", "'\\''") + "'"


def _set_exec_wrapper(wrapper_path: Path, target: Path) -> None:
    content = f"#!/bin/sh\nexec {_sh_single_quote(str(target))} \"$@\"\n"
    try:
        if (
            not wrapper_path.is_symlink()
            and wrapper_path.is_file()
            and os.access(wrapper_path, os.X_OK)
            and wrapper_path.read_text(encoding="utf-8") == content
        ):
            return
    except OSError:
        pass
    tmp_file = wrapper_path.parent / f".tmp.{os.getpid()}.{uuid.uuid4().hex}"
    try:
        fd = os.open(tmp_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o755)
        try:
            os.write(fd, content.encode("utf-8"))
        finally:
            os.close(fd)
        os.chmod(tmp_file, 0o755)
        os.replace(tmp_file, wrapper_path)
    except BaseException:
        try:
            os.unlink(tmp_file)
        except OSError:
            pass
        raise


def _sibling_entry_targets(entry_mjs: Path, command: str) -> dict[str, str]:
    targets: dict[str, str] = {}
    entry_real = _real_or_none(entry_mjs)
    if not entry_real:
        return targets
    targets[command] = entry_real
    bin_dir = Path(entry_real).parent
    for cmd_name, script_name in ENTRY_SCRIPTS.items():
        if cmd_name in targets:
            continue
        sibling = bin_dir / script_name
        if sibling.is_file():
            if not os.access(sibling, os.X_OK):
                try:
                    os.chmod(sibling, 0o755)
                except OSError:
                    pass
            sibling_real = _real_or_none(sibling)
            if sibling_real:
                targets[cmd_name] = sibling_real
    return targets


def _sync_mirrored_shim(
    folder: Path,
    entry_real: str,
    cache_root: Path,
    command: str = "pdd",
    entry_targets: Mapping[str, str] | None = None,
) -> Path:
    folder_abs = Path(os.path.abspath(folder))
    targets = dict(entry_targets or {command: entry_real})
    targets[command] = entry_real
    target_sig = "\0".join(f"{k}={v}" for k, v in sorted(targets.items()))
    digest = hashlib.sha256(f"{folder_abs}\0{command}\0{target_sig}".encode("utf-8")).hexdigest()[:12]
    shim_root = cache_root / "pdd-cli" / "shims" / digest
    shim_bin = shim_root / "bin"
    shim_bin.mkdir(parents=True, exist_ok=True)

    legacy_cfg = shim_root / "pyvenv.cfg"
    if legacy_cfg.exists() or legacy_cfg.is_symlink():
        try:
            legacy_cfg.unlink()
        except OSError:
            pass

    _set_symlink(shim_bin / command, entry_real)

    is_venv = (folder_abs.parent / "pyvenv.cfg").is_file()
    present = {command}
    try:
        with os.scandir(folder_abs) as it:
            for item in it:
                if item.name == command:
                    continue
                present.add(item.name)
                dst = shim_bin / item.name
                src = folder_abs / item.name
                try:
                    if item.name in targets and _is_own_python_wrapper(src, None):
                        _set_symlink(dst, targets[item.name])
                    elif is_venv and _PY_INTERP_RE.match(item.name) and os.access(src, os.X_OK):
                        _set_exec_wrapper(dst, src)
                    else:
                        _set_symlink(dst, src)
                except OSError:
                    pass
    except OSError:
        pass

    try:
        with os.scandir(shim_bin) as it:
            for existing in it:
                if existing.name not in present and not existing.name.startswith(".tmp."):
                    try:
                        Path(existing.path).unlink()
                    except OSError:
                        pass
    except OSError:
        pass

    return shim_bin


def _ensure_standalone_shim(
    entry_real: str,
    cache_root: Path,
    command: str = "pdd",
    entry_targets: Mapping[str, str] | None = None,
) -> Path:
    targets = dict(entry_targets or {command: entry_real})
    targets[command] = entry_real
    target_sig = "\0".join(f"{k}={v}" for k, v in sorted(targets.items()))
    digest = hashlib.sha256(f"standalone\0{command}\0{target_sig}".encode("utf-8")).hexdigest()[:12]
    shim_bin = cache_root / "pdd-cli" / "shims" / digest / "bin"
    shim_bin.mkdir(parents=True, exist_ok=True)
    for cmd_name, target_real in targets.items():
        _set_symlink(shim_bin / cmd_name, target_real)
    return shim_bin


def _prepare_child_env(
    entry_mjs: Path,
    env: Mapping[str, str],
    depth: int,
    argv0: str | None = None,
    command: str = "pdd",
) -> dict[str, str]:
    child_env = dict(env)
    child_env["PDD_PYTHON_WRAPPER_DEPTH"] = str(depth + 1)

    if os.name == "nt":
        return child_env

    if not os.access(entry_mjs, os.X_OK):
        try:
            os.chmod(entry_mjs, 0o755)
        except OSError:
            return child_env

    entry_real = _real_or_none(entry_mjs)
    if not entry_real:
        return child_env

    entry_targets = _sibling_entry_targets(entry_mjs, command)
    cmd_name, cand_self_real = _resolve_argv0_real(argv0, child_env)
    self_real = (
        cand_self_real
        if (cmd_name and cmd_name.lower() in (command, f"{command}.cmd", f"{command}.exe"))
        else None
    )

    cache_root = _cache_root(child_env)
    raw_path = child_env.get("PATH", "")
    parts = [p for p in raw_path.split(os.pathsep)] if raw_path else []
    has_entry_on_path = False

    try:
        for idx, folder in enumerate(parts):
            if not folder:
                continue
            candidate = Path(folder) / command
            if not (candidate.is_file() and os.access(candidate, os.X_OK)):
                continue
            if _real_or_none(candidate) == entry_real:
                has_entry_on_path = True
            elif _is_own_python_wrapper(candidate, self_real):
                parts[idx] = str(
                    _sync_mirrored_shim(
                        Path(folder),
                        entry_real,
                        cache_root,
                        command=command,
                        entry_targets=entry_targets,
                    )
                )
                has_entry_on_path = True

        if not has_entry_on_path:
            parts.append(
                str(
                    _ensure_standalone_shim(
                        entry_real,
                        cache_root,
                        command=command,
                        entry_targets=entry_targets,
                    )
                )
            )
        child_env["PATH"] = os.pathsep.join(parts)
    except OSError:
        pass
    return child_env


def _run_interruptible(cmd: Sequence[str], env: Mapping[str, str]) -> int:
    try:
        proc = subprocess.run(cmd, env=dict(env))
    except KeyboardInterrupt:
        return 130
    if proc.returncode < 0:
        return 128 + (-proc.returncode)
    return proc.returncode


def _run_command(
    command: str,
    argv: Sequence[str] | None = None,
    env: Mapping[str, str] | None = None,
    argv0: str | None = None,
) -> int:
    _script_for_command(command)
    active_env = os.environ if env is None else env
    args = list(sys.argv[1:] if argv is None else argv)
    effective_argv0 = sys.argv[0] if argv0 is None else argv0

    try:
        depth = int(active_env.get("PDD_PYTHON_WRAPPER_DEPTH", "0"))
    except ValueError:
        depth = 0
    if depth >= MAX_WRAPPER_DEPTH:
        sys.stderr.write(f"{command} wrapper detected recursive self-invocation; check your PATH.\n")
        return 1

    node_bin = active_env.get("PDD_NODE_BIN", "").strip() or shutil.which("node", path=active_env.get("PATH"))
    if not node_bin or not Path(node_bin).is_file():
        sys.stderr.write(
            f"{command} requires Node.js >=22.16.0 on PATH to run {PACKAGE_NAME} {__version__}. "
            f"Install Node.js from https://nodejs.org and run {command} again.\n"
        )
        return 127

    entry_mjs, detail = resolve_cli_entry(__version__, active_env, argv0=effective_argv0, command=command)
    if entry_mjs is None:
        npx_bin = active_env.get("PDD_NPX_BIN", "").strip() or shutil.which("npx", path=active_env.get("PATH"))
        if npx_bin and active_env.get("PDD_CLI_OFFLINE") != "1":
            child_env = dict(active_env)
            child_env["PDD_PYTHON_WRAPPER_DEPTH"] = str(depth + 1)
            return _run_interruptible(
                [npx_bin, "--yes", "--package", f"{PACKAGE_NAME}@{__version__}", command, *args],
                child_env,
            )
        msg = f"Unable to locate or install {PACKAGE_NAME}@{__version__} ({command})."
        if detail:
            msg = f"{msg}\n{detail}"
        sys.stderr.write(f"{msg}\n")
        return 1

    child_env = _prepare_child_env(entry_mjs, active_env, depth, argv0=effective_argv0, command=command)
    cmd = [node_bin, str(entry_mjs), *args]
    if argv is None and env is None and os.name == "posix" and active_env.get("PDD_CLI_NO_EXEC") != "1":
        os.execve(node_bin, cmd, child_env)

    return _run_interruptible(cmd, child_env)


def main(
    argv: Sequence[str] | None = None,
    env: Mapping[str, str] | None = None,
    argv0: str | None = None,
) -> int:
    return _run_command("pdd", argv=argv, env=env, argv0=argv0)


def main_codex(
    argv: Sequence[str] | None = None,
    env: Mapping[str, str] | None = None,
    argv0: str | None = None,
) -> int:
    return _run_command("pdd-codex", argv=argv, env=env, argv0=argv0)


def main_claude(
    argv: Sequence[str] | None = None,
    env: Mapping[str, str] | None = None,
    argv0: str | None = None,
) -> int:
    return _run_command("pdd-claude", argv=argv, env=env, argv0=argv0)
