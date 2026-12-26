---
kind: native-only
reason: Execs or spawns a packaged native binary and handles operating-system process lifetime and signals.
---

# PyPI native command launcher

Launches the native executables packaged in the platform wheel for `pdd-cli`.

Python installations use the same native CLI and agent wrappers as other distributions. A missing executable gives the person a recovery path for their installation.

**In short**
- Starts at one of four installed command entry points.
- Launches the matching executable beneath the installed package’s `_bin` directory.
- A missing or unlaunchable binary prints recovery guidance and exits `1`.

![Inputs, outputs and dependencies of cli/python-launcher](../../.pdd/cards/cli/python-launcher.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Function | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `main` | Optional argv and environment | Exit code or native process replacement | Launcher diagnostic | `missing_binary_guidance`, OS process |
| `main_codex` | Optional argv and environment | Exit code or native process replacement | Launcher diagnostic | `missing_binary_guidance`, OS process |
| `main_claude` | Optional argv and environment | Exit code or native process replacement | Launcher diagnostic | `missing_binary_guidance`, OS process |
| `main_agy` | Optional argv and environment | Exit code or native process replacement | Launcher diagnostic | `missing_binary_guidance`, OS process |

## Dependencies

- [PyPI launcher missing-binary guidance](python-launcher-fallback.prompt.md#missing_binary_guidance)

</details>

## Running PDD from a wheel

Maya runs `pdd --version` after installing the platform wheel. The launcher finds the packaged `_bin/pdd` on Linux. It passes `--version` and the current environment with the two launcher settings. The same terminal receives the native program’s output. **Each entry point runs its matching packaged binary and preserves the native exit status.**

The four entry points select `pdd`, `pdd-codex`, `pdd-claude` and `pdd-agy`; Windows adds `.exe`. Optional arguments and environment replace their corresponding process defaults, including when supplied empty. Set `PDD_LAUNCHER=pypi-native` and `PDD_PACKAGE_ROOT` to the Python package directory. On non-Windows with both inputs omitted, replace the Python process. Otherwise launch a child with inherited stdio and wait. Return `128 + signal number` for negative child status. On Windows, best-effort job assignment ends the child when the launcher ends. While waiting on the main thread, the launcher temporarily suppresses its own SIGINT handling and restores it afterwards, preserving an already ignored disposition. If the first child wait raises KeyboardInterrupt, wait again for the child’s status.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| No executable on a supported platform | Generic wheel diagnostic with OS, CPU and Python bitness | Exits `1` and gives a reinstall command. |
| No executable on an unsupported platform | Cargo build instructions with the matching `v` release tag and matching uninstall command (`uv tool uninstall pdd-cli`, `pipx uninstall pdd-cli`, or `pip uninstall pdd-cli`) | Exits `1`. |
| OS error launching the executable | `<command>: cannot run <binary>: <reason>. Fix: pip install --force-reinstall pdd-cli` | Exits `1`. |

When `_bin/<command>` is missing, gather host OS, CPU, Python bitness, `sys.prefix`, whether `<prefix>/uv-receipt.toml` exists (treating any `OSError`, such as `PermissionError`, as `false` so an unreadable prefix never suppresses recovery guidance), `sys.executable`, and Windows platform flag, then delegate the diagnostic and exit code to [PyPI launcher missing-binary guidance](python-launcher-fallback.prompt.md#missing_binary_guidance) (using the `v`-prefixed Cargo release tag on unsupported platforms). Write its returned `stderr` text and return its exit code `1`.

## Launcher checks

1. Run `npm run test:tooling` and check the PyPI executable, missing-wheel guidance and exit-status cases.
2. On a supported Windows wheel, run the packaged command and verify its exit code reaches the parent process.
