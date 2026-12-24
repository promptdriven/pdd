# Prompt: prompts/cli/python-launcher-fallback.prompt.md

"""Release-tag and missing-binary recovery guidance for the PyPI launcher."""

from __future__ import annotations

import re
import shlex
import subprocess

# OS and CPU pairs (from platform.system() and platform.machine()) that have a native pdd wheel.
NATIVE_TARGETS = {
    "darwin": {"arm64", "x86_64"},
    "linux": {"x86_64", "amd64", "aarch64", "arm64"},
    "windows": {"amd64", "x86_64"},
}

_PEP440_PRERELEASE_LABELS = {"a": "alpha", "b": "beta", "rc": "rc"}


def release_tag(version: str) -> str:
    """Map a PEP 440 package version to its `v`-prefixed GitHub release tag."""
    semver = re.sub(
        r"(a|b|rc)(\d+)$",
        lambda m: f"-{_PEP440_PRERELEASE_LABELS[m.group(1)]}.{m.group(2)}",
        version,
    )
    return f"v{semver}"


def reinstall_command(
    prefix: str,
    has_uv_receipt: bool,
    executable: str | None = None,
    is_windows: bool = False,
) -> str:
    """Format the environment-specific reinstall command for a supported platform."""
    if has_uv_receipt:
        return "uv tool install --reinstall pdd-cli"
    if "pipx/venvs/" in prefix.replace("\\", "/"):
        return "pipx upgrade-shared && pipx reinstall pdd-cli"
    exe = executable or ("python" if is_windows else "python3")
    python = subprocess.list2cmdline([exe]) if is_windows else shlex.quote(exe)
    return f"{python} -m pip install -U pip && {python} -m pip install --force-reinstall pdd-cli"


def uninstall_command(prefix: str, has_uv_receipt: bool) -> str:
    """Format the environment-specific uninstall command for an unsupported platform."""
    if has_uv_receipt:
        return "uv tool uninstall pdd-cli"
    if "pipx/venvs/" in prefix.replace("\\", "/"):
        return "pipx uninstall pdd-cli"
    return "pip uninstall pdd-cli"


def missing_binary_guidance(
    command: str,
    version: str,
    system: str,
    machine: str,
    is_64bit: bool,
    prefix: str,
    has_uv_receipt: bool,
    executable: str | None = None,
    is_windows: bool = False,
) -> tuple[int, str]:
    """Return `(exit_code, stderr)` guidance when the packaged native binary is absent."""
    if machine.lower() in NATIVE_TARGETS.get(system.lower(), set()):
        bits = "64-bit" if is_64bit else "32-bit"
        reinstall = reinstall_command(prefix, has_uv_receipt, executable, is_windows)
        return (
            1,
            f"{command}: pip installed the generic pdd-cli package, which has no native pdd, but {system} {machine} "
            f"has a native build ({bits} Python here). Upgrade pip (and use 64-bit Python) and reinstall: "
            f"{reinstall}\n",
        )
    uninstall = uninstall_command(prefix, has_uv_receipt)
    return (
        1,
        f"{command}: pdd has no native build for this platform ({system} {machine}); "
        "build it with cargo: cargo install --locked --git https://github.com/promptdriven/pdd "
        f"--tag {release_tag(version)} pdd-cli pdd-accounts\n"
        f"Then run `{uninstall}` so the cargo build (~/.cargo/bin) is the pdd on your PATH.\n",
    )
