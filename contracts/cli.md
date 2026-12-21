# CLI, command catalog, and runtime bindings

Owner: cli

## Entity map

```mermaid
erDiagram
    CliConfig {
        string runtime_url PK "https or loopback http origin"
        string state_dir "local PDD state directory"
        string default_agent "nullable default agent"
    }
    CliCommandSpec {
        string command_id PK "canonical route id"
        string group "setup interpreter autopilot mcp other accounts"
        bool removed "retired command word"
    }
    PathDiagnostic {
        string current_bin PK "running pdd executable"
        string install_kind "npm volta uv pipx pip cargo standalone unknown"
        bool path_split "login shell PATH mismatch"
    }
    RuntimeBinding {
        string workspace_id PK "repo-16hex id"
        string runtime_url FK "origin from CliConfig"
        string target_mode "interpreter code both blind-build jit jit-offline"
    }
    CliInvocation {
        string command_id FK "resolved CliCommandSpec route"
        bool json "JSON output flag"
        bool is_tty "interactive terminal flag"
    }
    CliOutput {
        int exit_code "0 ok 1 fail 2 usage 3 unresolved 4 refused 5 unavailable"
        string schema_version "nullable JSON schema id"
    }
    HelpTopic {
        string topic PK "default prompting all or command_id"
        string heading "plain-English title"
    }
    InterpreterVersionInfo {
        string cli_version "local pdd semver"
        string interpreter_sha "nullable 40-char hex"
        string service_sha "nullable 40-char hex"
    }

    CliConfig ||..o{ RuntimeBinding : "configures origin"
    CliConfig ||..o{ CliInvocation : "supplies settings"
    CliConfig ||..o{ PathDiagnostic : "scopes probe"
    CliCommandSpec ||..o{ CliInvocation : "parses route"
    CliCommandSpec ||..o{ HelpTopic : "renders forms"
    CliInvocation ||..|| CliOutput : "returns result"
    RuntimeBinding ||..o{ InterpreterVersionInfo : "queries /v1/version"
```

## Records

### CliConfig
Writer: prompts/cli/agent-config.prompt.md. Local CLI settings and named agents from `~/.config/pdd/agents.json` and environment variables.

| Field | Type | Req | Rules |
|---|---|---|---|
| runtime_url | text | yes | HTTPS or loopback HTTP `PDD_RUNTIME_URL` (default `https://runtime.promptdriven.ai`); no credentials, query, fragment, or path. |
| state_dir | text | yes | Local PDD state root from `PDD_STATE_DIR` or `~/.local/state/pdd`. |
| default_agent | text | no | Named agent ID or `codex`, `claude`, `gemini`, `agy`. |
| agents | array | yes | Named agent entries `{ id, kind, command, env }` (`agents.json <= 64 KiB`, no control chars). |
| release_notice_enabled | bool | yes | True on TTY non-JSON runs (excluding `setup`, `init`, `status`, `lint`, `prove`, `update`, `autopilot`); false when `PDD_NO_UPDATE_CHECK=1`. |
| node_min_version | text | yes | `Node.js >= 22.16.0` required by the npm launcher (`bin/`), all hosted Prompt Interpreter commands (`pdd <PROMPT.md\|STORY\|.>`, `pdd test`, `pdd mcp`, `pdd jobs`, `pdd lint --remote`), and Client JIT commands (`pdd jit`, `pdd test --jit`). |

### CliCommandSpec
Writer: prompts/cli/command-catalog.prompt.md. One public route in the CLI catalog driving parsing, help, `docs/cli.md`, and completion.

| Field | Type | Req | Rules |
|---|---|---|---|
| command_id | text | yes | Canonical route ID matched by [CliInvocation](#cliinvocation). |
| group | text | yes | `setup`, `interpreter`, `autopilot`, `mcp`, `other`, or `accounts`. |
| forms | array | yes | Ordered `{ form, description }` rows rendered in help and `docs/cli.md`. |
| options | array | yes | Flag, text, repeatable, enum, bounded integer, or UUID option specs. |
| operands | text | yes | `none`, `optional`, `required`, `variadic`, or `passthrough`. |
| removed | bool | yes | True for retired words rejected with exit `2`, guidance, and zero side effects. |
| hidden | bool | no | Omitted from default `pdd --help`; shown in `pdd help all`. |

### PathDiagnostic
Writer: prompts/cli/path-diagnostic.prompt.md. Read-only snapshot of active `pdd` binary, manager kind, competing installs, and login-shell `PATH`.

| Field | Type | Req | Rules |
|---|---|---|---|
| current_bin | text | yes | Running `pdd` executable path scoped by [CliConfig](#cliconfig) environment. |
| real_path | text | yes | Canonicalized target executable on disk. |
| install_kind | text | yes | `npm`, `volta`, `uv`, `pipx`, `pip`, `cargo`, `standalone`, or `unknown`. |
| package_root | text | yes | Package root folder or standalone binary directory. |
| cli_version | text | no | Semver from `--version`, or null on bounded probe timeout. |
| competing_installs | array | yes | Other `pdd` binaries on `PATH` or manager bins with remediations. |
| login_shell_path | text | no | `pdd` path resolved by the user's login shell when available. |
| path_split | bool | yes | True when `login_shell_path` resolves to a different binary than `real_path`. |

### RuntimeBinding
Writer: prompts/cli/runtime-seam.prompt.md. Repository binding for hosted Prompt Interpreter direct execution (`pdd <PROMPT.md|STORY|.>` or bare `pdd` via `pdd.json` `"entry"`), `pdd test` sessions, and Client JIT runs.

| Field | Type | Req | Rules |
|---|---|---|---|
| workspace_id | text | yes | Deterministic `repo-<16hex>` ID hashed from canonical repo root. |
| runtime_url | text | yes | Validated Prompt Interpreter origin from [CliConfig](#cliconfig). |
| target_mode | text | yes | `interpreter`, `code`, `both`, `blind-build`, `jit`, or `jit-offline`. |
| session_id | text | no | Active interactive Prompt Interpreter session ID; expires after 24 hours. |
| entry_path | text | no | Repo-relative `.prompt.md`, `user_stories/*.md` Story path, or `.`; resolved from root `pdd.json` `"entry"` on bare `pdd` or `pdd .` when configured. |
| max_calls | integer | yes | Call cap in `1..1000` (default `400` for direct execution; `12/step`, `18..1000`, for `pdd test`). |
| jit_bridge_path | text | no | Packaged `runtime-jit/bridge.mjs` or `PDD_JIT_BRIDGE_PATH`; never loads target-repo `runtime-jit/`. |
| state_path | text | yes | Cache or SQLite inventory path under [CliConfig](#cliconfig) `state_dir`. |

## Messages

### CliInvocation
Sent by the terminal caller or npm launcher (`bin/pdd.mjs`) to the parser and dispatcher; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| argv | array | yes | Raw UTF-8 argument tokens after executable name. |
| cwd | text | yes | Caller working directory path. |
| command_id | text | yes | Route resolved from [CliCommandSpec](#clicommandspec). |
| operands | array | yes | Positional operands matching route rules. |
| options | object | yes | Parsed flags, values, or lists keyed by canonical option name. |
| json | bool | yes | True when `--json` requests one JSON object on stdout. |
| is_tty | bool | yes | True when stdin and stdout are interactive terminals. |
| config | object | no | Effective [CliConfig](#cliconfig) projection for this run. |
| project_entry | object | no | Optional resolved root `pdd.json` `"entry"` projection `{ present: bool, valid: bool, entry?: text, error?: text }`; omitted means no declared entry. |

### CliOutput
Returned by every CLI subcommand handler to the process exit boundary for [CliInvocation](#cliinvocation); never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| exit_code | integer | yes | `0` ok, `1` fail/finding, `2` usage, `3` not proved/unresolved, `4` refused, `5` unavailable/auth. |
| stdout | text | yes | Redacted primary output or single JSON object ending with one newline. |
| stderr | text | yes | Redacted diagnostics, stale-skill notices, or release notice; empty on clean JSON success. |
| schema_version | text | no | JSON envelope ID (`pdd.local-lint.v1`, `pdd.doctor.v1`, `pdd.prove.v2`, `pdd.client-jit.v1`). |

### HelpTopic
Sent from the command catalog for `pdd --help`, `pdd help prompting`, `pdd help all`, or `pdd <command> --help`; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| topic | text | yes | `default`, `prompting`, `all`, or a [CliCommandSpec](#clicommandspec) `command_id`. |
| heading | text | yes | Plain-English topic title. |
| usage_line | text | yes | Primary invocation syntax. |
| forms | array | yes | Ordered command forms from [CliCommandSpec](#clicommandspec). |
| notes | array | yes | Plain-English guidance naming `Prompt Interpreter`, `pdd <PROMPT.md\|STORY\|.>`, `/pdd`, and `/autopilot`. |

### InterpreterVersionInfo
Returned by `pdd -VV [--verbose] [--json]` after one bounded `GET /v1/version` to [RuntimeBinding](#runtimebinding) with `gh` token; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| cli_version | text | yes | Local `pdd` package semver string. |
| interpreter_sha | text | no | 40 lowercase hex `engine_sha` or null; human text shows 8 chars unless `--verbose`. |
| service_sha | text | no | 40 lowercase hex service SHA when present, else null. |
| formats | object | no | Supported `interface`, `test`, `app_map` lists (`<= 32` IDs matching `^prompt-runtime\.[a-z0-9][a-z0-9._-]{0,127}$`), or null. |
| runtime_url | text | no | Origin from [RuntimeBinding](#runtimebinding); no redirects, retries, or raw server prose. |
