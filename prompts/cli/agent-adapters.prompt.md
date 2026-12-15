# Read-only AI review arguments and replies

Prepares local AI agent invocations for advisory review and finds the requested JSON object in their output.

Each agent needs its own read-only settings. A review should receive only the environment it needs and tolerate wrappers around its result.

**In short**
- Starts when an AI review selects a provider, prepares its environment or reads its reply.
- Accepts four providers and considers up to 16 fenced blocks and 16 balanced objects per scan.
- Unsupported providers or invalid models return diagnostics. A reply with no accepted object returns no value.

![Inputs, outputs and dependencies of cli/agent-adapters](../../.pdd/cards/cli/agent-adapters.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `normalize_readonly_provider` | Provider | Canonical provider | Unsupported provider diagnostic | — |
| `scrub_readonly_env` | Environment map and provider | Filtered environment map | — | — |
| `build_readonly_agent_args` | Provider, optional model, disable-tools flag, optional output file and admin policy | Provider and argument array | Provider or model diagnostic | — |
| `extract_json_object` | Reply text and caller acceptance predicate | Optional JSON object | — | — |

</details>

## Preparing a review

Sam selects ` Claude ` for an advisory lint review. It resolves to `claude`. The review removes `GH_TOKEN` from the child environment. Claude returns a JSON wrapper whose `result` contains the findings. **The caller’s acceptance rule decides which JSON object is the review result.**

### `normalize_readonly_provider`

**Trim whitespace and compare in ASCII lowercase.** Blank input gives `codex`. The choices are `codex`, `claude`, `gemini` and `agy`. Any other input returns `Unsupported read-only agent provider "<input>". Choose one of: codex, claude, gemini, agy.`, quoting the original input.

### `scrub_readonly_env`

**Filtering matches environment names case-insensitively with Unicode case folding and preserves the other names and values.** Remove `GH_*`, `GITHUB_*TOKEN*`, `GITHUB_PAT`, `GITHUB_APP_*`, `PDD_*TOKEN*`, `NPM_TOKEN`, `NODE_AUTH_TOKEN`, `HF_TOKEN`, `SLACK_*TOKEN*`, `AWS_SECRET*`, `AWS_SESSION_TOKEN`, `AWS_ACCESS_KEY_ID`, `OPENAI_API_KEY`, `AZURE_OPENAI_API_KEY`, `CODEX_API_KEY`, `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `GOOGLE_APPLICATION_CREDENTIALS`, `SSH_AUTH_SOCK`, and `DATABASE_PASSWORD`.

Remove `PDD_AUTOPILOT_CONTEXT`, `PDD_AGENT_SESSION`, `HERDR_*`, `CLAUDECODE`, `CLAUDE_CODE_*`, `CLAUDE_PID`, `CODEX_THREAD_ID`, `CODEX_SANDBOX*`, `GEMINI_CLI_SESSION*`, `AGY_SESSION*` and `BASH_ENV`. Keep `GEMINI_API_KEY` and `GOOGLE_API_KEY` only when the provider argument equals `gemini` ignoring ASCII case, without trimming the argument.

### `build_readonly_agent_args`

**The argument array selects the provider’s read-only controls and leaves invocation to the caller.** Normalize the provider first. A missing or empty model adds no argument. A model with surrounding whitespace, a leading dash, an ASCII control character or DEL returns `Invalid model name: must be nonblank without control characters or a leading dash.`

| Provider | Arguments in order |
|---|---|
| `codex` | `exec --sandbox read-only --skip-git-repo-check --ephemeral --color never --ignore-rules`, then `-c` overrides for approval policy `"never"`, web search `"disabled"`, empty MCP servers, and the disabled features below. Follow with optional `--model` and `--output-last-message`, then `-- -`. |
| `claude` | `-p --safe-mode --permission-mode plan --tools` with an empty value when tools are disabled or `Read,Glob,Grep` otherwise, then `--permission-prompts none --strict-mcp-config --no-chrome --no-session-persistence --output-format json` and optional `--model`. |
| `gemini` | `-p` with an empty value, then `--output-format json --sandbox --approval-mode plan --extensions none --allowed-mcp-server-names pdd-disabled-none`, optional `--admin-policy`, and optional `--model`. |
| `agy` | `--input-format stream-json --output-format stream-json --mode plan --sandbox --disable-slash-commands --settings {"permissions":{"deny":["mcp(*)","write_file(*)","command(*)"]}}`, optional `--model`, then `--print` with an empty value. |

Codex disables `hooks`, `plugins`, `apps`, `browser_use`, `browser_use_external`, `browser_use_full_cdp_access`, `computer_use`, `multi_agent`, `multi_agent_v2`, `shell_tool`, `unified_exec`, `code_mode` and `code_mode_host`, in that order. The Codex output file and Gemini admin policy convert paths lossily to text.

### `extract_json_object`

**Return the first parsed JSON object accepted by the caller.** Trim the reply. Try up to `16` complete triple-backtick blocks in order, allowing an immediate case-insensitive `json` marker. Then try the whole reply, up to `16` balanced brace objects in order, and the text from the first opening to the last closing brace. Balanced scans respect quoted strings and escapes inside an object.

For each parsed object, try it first. Then examine `structured_output`, `output`, `result`, `response`, `text` and `message` in order. Try a nested object directly. For a nonblank string, try the whole string as an object and then its balanced objects. Empty replies and replies without an accepted object give no value.
