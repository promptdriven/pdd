# PyPI launcher missing-binary guidance

Formats the GitHub release tag and recovery message when the `pdd-cli` PyPI wheel does not contain a native binary for the current machine.

An outdated tag prefix sends people on unsupported platforms to a nonexistent Cargo tag, and a vague error leaves people on supported platforms stuck on the generic wheel instead of reinstalling the native wheel. Exact release tags and environment-specific reinstall commands give every failed launch a working next step.

**In short**
- Starts when the PyPI launcher cannot find its packaged native executable under `_bin`.
- Covers `3` supported operating systems (`darwin`, `linux`, `windows`) and `3` PEP 440 prerelease suffixes (`a`, `b`, `rc`), always returning exit code `1`.
- Never throws or launches a subprocess; every input produces a deterministic `stderr` message ending with a newline.

![Inputs, outputs and dependencies of cli/python-launcher-fallback](../../.pdd/cards/cli/python-launcher-fallback.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `release_tag` | `{ version: text }` | `{ tag: text }` | — | — |
| `missing_binary_guidance` | `{ command: text, version: text, system: text, machine: text, is_64bit: bool, prefix: text, has_uv_receipt: bool, executable?: text, is_windows: bool }` | `{ exit_code: int, stderr: text }` | — | `release_tag` |

</details>

## Recovering from a missing native wheel

Maya installs `pdd-cli` `0.2.10` on `FreeBSD` `amd64`, where no prebuilt native wheel exists, and runs `pdd --version`. The launcher checks the supported platform table and sees `FreeBSD` `amd64` is not listed. It converts `0.2.10` to the GitHub release tag `v0.2.10`. It returns exit code `1` and a two-line `stderr` message telling Maya to build `pdd-cli` and `pdd-accounts` from Git with `cargo install --locked --git https://github.com/promptdriven/pdd --tag v0.2.10 pdd-cli pdd-accounts` and then run `pip uninstall pdd-cli`.

### `release_tag`

Given a `pdd-cli` package version string, returns the matching GitHub release tag for Cargo source installs.

**Every release tag uses the `v` prefix (never `alpha-v`), converting trailing PEP 440 prerelease markers to SemVer labels.**

- If `version` ends with `a<digits>`, replace that suffix with `-alpha.<digits>`.
- If `version` ends with `b<digits>`, replace that suffix with `-beta.<digits>`.
- If `version` ends with `rc<digits>`, replace that suffix with `-rc.<digits>`.
- Leave any version without a trailing `a`, `b`, or `rc` plus digits unchanged, then prepend `v`.

For example: `0.2.10` returns `v0.2.10`, `0.1.66rc2` returns `v0.1.66-rc.2`, `0.2.0b1` returns `v0.2.0-beta.1`, and `0.2.0a1` returns `v0.2.0-alpha.1`.

### `missing_binary_guidance`

Given the invoked command name, package version, host platform details, and Python environment details, returns the exit code and exact `stderr` recovery guidance.

**Supported platforms receive a wheel reinstall command for their Python tool manager, while unsupported platforms receive a Cargo install command pinned to the `v` release tag.**

```mermaid
flowchart TD
  start["Missing packaged binary"] --> supported{"Supported OS and CPU?"}
  supported -->|No| cargo["Format Cargo build guidance"]
  supported -->|Yes| uv{"Environment has uv receipt?"}
  uv -->|Yes| uvCmd["Suggest uv tool reinstall"]
  uv -->|No| pipx{"Prefix is a pipx venv?"}
  pipx -->|Yes| pipxCmd["Suggest pipx reinstall"]
  pipx -->|No| pipCmd["Suggest pip upgrade and reinstall"]
```

Always return `exit_code` `1` and end `stderr` with `\n`.

Compare `system` and `machine` case-insensitively against the supported native wheel pairs:

- `darwin`: `arm64`, `x86_64`
- `linux`: `x86_64`, `amd64`, `aarch64`, `arm64`
- `windows`: `amd64`, `x86_64`

When `(system, machine)` is **supported**:

1. Set `<bits>` to `64-bit` when `is_64bit` is `true`, or `32-bit` when `is_64bit` is `false`.
2. Choose `<reinstall>` in this top-to-bottom order:
   - `has_uv_receipt` is `true` → `uv tool install --reinstall pdd-cli`
   - `prefix` (treating `\` as `/`) contains `pipx/venvs/` → `pipx upgrade-shared && pipx reinstall pdd-cli`
   - Otherwise, let `<exe>` be `executable` when present and non-empty, or `python` when `is_windows` is `true`, or `python3` when `is_windows` is `false`. Quote `<exe>` for the platform shell (leave simple paths like `/usr/bin/python3` or `python` unquoted; wrap paths with spaces in double quotes on Windows or single quotes on non-Windows) as `<python>`, and use `<python> -m pip install -U pip && <python> -m pip install --force-reinstall pdd-cli`.
3. Return `stderr` equal to:
   `<command>: pip installed the generic pdd-cli package, which has no native pdd, but <system> <machine> has a native build (<bits> Python here). Upgrade pip (and use 64-bit Python) and reinstall: <reinstall>\n`

When `(system, machine)` is **unsupported**:

1. Compute `<tag>` from `release_tag({ version })`.
2. Choose `<uninstall>` in this top-to-bottom order:
   - `has_uv_receipt` is `true` → `uv tool uninstall pdd-cli`
   - `prefix` (treating `\` as `/`) contains `pipx/venvs/` → `pipx uninstall pdd-cli`
   - Otherwise → `pip uninstall pdd-cli`
3. Return `stderr` equal to:
   `<command>: pdd has no native build for this platform (<system> <machine>); build it with cargo: cargo install --locked --git https://github.com/promptdriven/pdd --tag <tag> pdd-cli pdd-accounts\nThen run \`<uninstall>\` so the cargo build (~/.cargo/bin) is the pdd on your PATH.\n`

For example: on `Linux` `x86_64` with `is_64bit: true`, `has_uv_receipt: false`, `prefix: "/usr"`, `executable: "/usr/bin/python3"`, and `is_windows: false`, `stderr` is `pdd: pip installed the generic pdd-cli package, which has no native pdd, but Linux x86_64 has a native build (64-bit Python here). Upgrade pip (and use 64-bit Python) and reinstall: /usr/bin/python3 -m pip install -U pip && /usr/bin/python3 -m pip install --force-reinstall pdd-cli\n`.
