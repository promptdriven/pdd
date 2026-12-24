# Suggest the real release tag when PyPI has no native wheel

As a developer who installed `pdd-cli` from PyPI on a platform without a prebuilt native wheel, I want the fallback message to give the real `v`-prefixed GitHub release tag, so that the suggested `cargo install` command succeeds instead of failing on a nonexistent `alpha-v` tag.

## Acceptance criteria

1. **stable-release-tag** Running `pdd` from the PyPI fallback wheel on "FreeBSD" "amd64" with version "0.2.10" exits with code 1 and writes Cargo build instructions with "--tag v0.2.10" (never "alpha-v") and "pip uninstall pdd-cli" to stderr.
2. **prerelease-tags** PEP 440 prerelease versions "0.1.66rc2", "0.2.0b1", and "0.2.0a1" produce Cargo tags "v0.1.66-rc.2", "v0.2.0-beta.1", and "v0.2.0-alpha.1", and running `pdd-codex` on "Linux" "riscv64" with version "0.1.66rc2" prints "--tag v0.1.66-rc.2".
3. **supported-platform-pip** Running `pdd` from the generic fallback wheel on a supported 64-bit "Linux" "x86_64" host with executable "/usr/bin/python3" exits with code 1 and prints the pip upgrade and force-reinstall command without suggesting "cargo install".
4. **supported-platform-uv-and-pipx** Running `pdd` from the generic fallback wheel on supported platforms inside a `uv` tool environment prints "uv tool install --reinstall pdd-cli", and inside a `pipx` virtualenv prints "pipx upgrade-shared && pipx reinstall pdd-cli".
5. **supported-32bit-windows** Running `pdd` from the generic fallback wheel on "Windows" "AMD64" with 32-bit Python and an empty executable path reports "32-bit Python here" and suggests "python -m pip install -U pip && python -m pip install --force-reinstall pdd-cli".
6. **unsupported-platform-uv-and-pipx** Running `pdd` on unsupported "FreeBSD" "amd64" with version "0.2.10" inside a `uv` tool environment prints "--tag v0.2.10" and "uv tool uninstall pdd-cli", and inside a `pipx` virtualenv prints "--tag v0.2.10" and "pipx uninstall pdd-cli".
