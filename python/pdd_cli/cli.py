# Prompt: prompts/cli/python-launcher.prompt.md

"""Run the native pdd binary that ships inside this platform wheel."""

from __future__ import annotations

import os
from pathlib import Path
import platform
import re
import shlex
import signal
import subprocess
import sys
import threading
from typing import Mapping, Sequence

from . import __version__

PACKAGE_ROOT = Path(__file__).resolve().parent
EXE_SUFFIX = ".exe" if os.name == "nt" else ""


# OS and CPU pairs (from platform.system() and platform.machine()) that have a native pdd wheel.
NATIVE_TARGETS = {
    "darwin": {"arm64", "x86_64"},
    "linux": {"x86_64", "amd64", "aarch64", "arm64"},
    "windows": {"amd64", "x86_64"},
}


def _release_tag() -> str:
    # PEP 440 `0.1.65rc1` -> release tag `alpha-v0.1.65-rc.1` (every pdd release tag uses `alpha-v`).
    labels = {"a": "alpha", "b": "beta", "rc": "rc"}
    semver = re.sub(r"(a|b|rc)(\d+)$", lambda m: f"-{labels[m.group(1)]}.{m.group(2)}", __version__)
    return f"alpha-v{semver}"


def _reinstall_command() -> str:
    prefix = Path(sys.prefix)
    if (prefix / "uv-receipt.toml").exists():
        return "uv tool install --reinstall pdd-cli"
    if "pipx/venvs/" in prefix.as_posix():
        return "pipx upgrade-shared && pipx reinstall pdd-cli"
    executable = sys.executable or ("python" if os.name == "nt" else "python3")
    python = subprocess.list2cmdline([executable]) if os.name == "nt" else shlex.quote(executable)
    return f"{python} -m pip install -U pip && {python} -m pip install --force-reinstall pdd-cli"


def _no_native_build(command: str) -> int:
    system, machine = platform.system(), platform.machine()
    if machine.lower() in NATIVE_TARGETS.get(system.lower(), set()):
        # A supported OS and CPU: an old pip or a 32-bit Python chose the generic fallback wheel.
        bits = "64-bit" if sys.maxsize > 2**32 else "32-bit"
        sys.stderr.write(
            f"{command}: pip installed the generic pdd-cli package, which has no native pdd, but {system} {machine} "
            f"has a native build ({bits} Python here). Upgrade pip (and use 64-bit Python) and reinstall: "
            f"{_reinstall_command()}\n"
        )
        return 1
    sys.stderr.write(
        f"{command}: pdd has no native build for this platform ({system} {machine}); "
        "build it with cargo: cargo install --locked --git https://github.com/promptdriven/pdd "
        f"--tag {_release_tag()} pdd-cli pdd-accounts\n"
        "Then run `pip uninstall pdd-cli` so the cargo build (~/.cargo/bin) is the pdd on your PATH.\n"
    )
    return 1


def _end_child_with_launcher(proc: subprocess.Popen) -> None:
    """On Windows, put the child in a job that closes, and so ends the child, when this launcher ends."""
    try:
        import ctypes

        class Basic(ctypes.Structure):
            _fields_ = [("user_time", ctypes.c_int64), ("job_time", ctypes.c_int64), ("flags", ctypes.c_uint32),
                        ("min_ws", ctypes.c_size_t), ("max_ws", ctypes.c_size_t), ("procs", ctypes.c_uint32),
                        ("affinity", ctypes.c_size_t), ("priority", ctypes.c_uint32), ("scheduling", ctypes.c_uint32)]

        class Extended(ctypes.Structure):
            _fields_ = [("basic", Basic), ("io", ctypes.c_uint64 * 6), ("sizes", ctypes.c_size_t * 4)]

        kernel32 = ctypes.WinDLL("kernel32")
        kernel32.CreateJobObjectW.restype = ctypes.c_void_p
        job = kernel32.CreateJobObjectW(None, None)
        info = Extended()
        info.basic.flags = 0x2000  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        kernel32.SetInformationJobObject(ctypes.c_void_p(job), 9, ctypes.byref(info), ctypes.sizeof(info))
        kernel32.AssignProcessToJobObject(ctypes.c_void_p(job), ctypes.c_void_p(int(proc._handle)))
    except Exception:  # Best effort: the child still runs without the job.
        pass


def _run(command: str, argv: Sequence[str] | None, env: Mapping[str, str] | None) -> int:
    binary = PACKAGE_ROOT / "_bin" / f"{command}{EXE_SUFFIX}"
    if not binary.is_file():
        return _no_native_build(command)
    args = [str(binary), *(sys.argv[1:] if argv is None else argv)]
    child_env = dict(os.environ if env is None else env)
    child_env["PDD_LAUNCHER"] = "pypi-native"
    child_env["PDD_PACKAGE_ROOT"] = str(PACKAGE_ROOT)
    try:
        if os.name != "nt" and argv is None and env is None:
            os.execve(binary, args, child_env)
        # The child receives Ctrl+C directly and decides how to stop. Ignore SIGINT in this
        # launcher while waiting: on Windows use SIG_IGN; on POSIX use a Python no-op handler so
        # exec resets SIGINT to SIG_DFL in the child (SIG_IGN would be inherited) while avoiding
        # CPython's KeyboardInterrupt/waitpid race that can turn a reaped child's status into 0.
        on_main = threading.current_thread() is threading.main_thread()
        previous = signal.getsignal(signal.SIGINT) if on_main else None
        swap_sigint = on_main and previous not in (signal.SIG_IGN, None)
        if swap_sigint:
            handler = signal.SIG_IGN if os.name == "nt" else (lambda _sig, _frame: None)
            signal.signal(signal.SIGINT, handler)
        try:
            proc = subprocess.Popen(args, env=child_env)
            if os.name == "nt":
                _end_child_with_launcher(proc)
            try:
                code = proc.wait()
            except KeyboardInterrupt:  # Non-main-thread fallback: report how the child ended.
                code = proc.wait()
        finally:
            if swap_sigint:
                signal.signal(signal.SIGINT, previous)
    except OSError as exc:
        sys.stderr.write(f"{command}: cannot run {binary}: {exc.strerror}. Fix: pip install --force-reinstall pdd-cli\n")
        return 1
    return 128 - code if code < 0 else code


def main(argv: Sequence[str] | None = None, env: Mapping[str, str] | None = None) -> int:
    return _run("pdd", argv, env)


def main_codex(argv: Sequence[str] | None = None, env: Mapping[str, str] | None = None) -> int:
    return _run("pdd-codex", argv, env)


def main_claude(argv: Sequence[str] | None = None, env: Mapping[str, str] | None = None) -> int:
    return _run("pdd-claude", argv, env)


def main_agy(argv: Sequence[str] | None = None, env: Mapping[str, str] | None = None) -> int:
    return _run("pdd-agy", argv, env)
