"""Run the native pdd binary that ships inside this platform wheel."""

from __future__ import annotations

import os
from pathlib import Path
import signal
import subprocess
import sys
from typing import Mapping, Sequence

PACKAGE_ROOT = Path(__file__).resolve().parent
EXE_SUFFIX = ".exe" if os.name == "nt" else ""


def _run(command: str, argv: Sequence[str] | None, env: Mapping[str, str] | None) -> int:
    binary = PACKAGE_ROOT / "_bin" / f"{command}{EXE_SUFFIX}"
    if not binary.is_file():
        sys.stderr.write(
            f"{command}: this pdd-cli install has no native binary ({binary} is missing).\n"
            "pdd-cli ships wheels for macOS (arm64, x64), Linux (x64, arm64) and Windows x64.\n"
            "Fix: reinstall on one of these platforms (for example `pip install --force-reinstall pdd-cli`),"
            " or use `npm install -g @promptdriven/pdd`.\n"
        )
        return 1
    args = [str(binary), *(sys.argv[1:] if argv is None else argv)]
    child_env = dict(os.environ if env is None else env)
    child_env["PDD_LAUNCHER"] = "pypi-native"
    child_env["PDD_PACKAGE_ROOT"] = str(PACKAGE_ROOT)
    try:
        if os.name != "nt" and argv is None and env is None:
            os.execve(binary, args, child_env)
        # The child gets Ctrl+C itself and decides how to stop.
        previous = signal.signal(signal.SIGINT, signal.SIG_IGN)
        try:
            code = subprocess.run(args, env=child_env).returncode
        finally:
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
