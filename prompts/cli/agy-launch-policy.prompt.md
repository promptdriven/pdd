# AGY launcher fast-path, idle polling, and hygiene policy

Decides when `pdd agy` bypasses session setup for offline commands, skips redundant resume-index disk reads, reuses a locally warm shared lease without blocking network calls, sweeps metadata-less orphan directories, and extracts resume conversation IDs.

Without these launcher policies, `pdd agy` burns CPU continuously while idle by re-parsing `last_conversations.json` every `100` ms, creates a full session home and Cloud lease just to print `--version`, blocks every sibling window on startup network probes, leaves metadata-less legacy directories on disk forever, and misses `-r` or `--resume` for Herdr restoration.

**In short**
- Starts on every `pdd agy` launch, every resume-index poll tick, every shared-lease lookup, and every startup orphan sweep.
- Limits: warm shared-lease fast-path window is `60000` ms (`60` seconds), metadata-less orphan sweep grace window is `600000` ms (`10` minutes), and offline passthrough runs only when no inference or wrapper session flags are set.
- When it says no: inference flags block offline passthrough, unchanged file metadata skips disk reads, stale heartbeats or pool mismatches fall back to Cloud probes, and symlinks or recent directories are never swept.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/agy-launch-policy](../../.pdd/cards/cli/agy-launch-policy.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `classify_agy_offline_passthrough` | `{ rest_args: text[], has_wrapper_session_flag?: bool }` | `{ offline_passthrough: bool, matched_token: text \| null, reason: text \| null }` | — | — |
| `should_read_resume_index` | `{ previous_fingerprint?: object \| null, current_fingerprint?: object \| null, force_final_check?: bool }` | `{ should_read: bool, reason: "forced_final" \| "file_absent" \| "unchanged" \| "changed" }` | — | — |
| `decide_shared_lease_fast_path` | `{ invalidated: bool, account_id?: text \| null, has_live_pids: bool, remaining_ms: int, min_remaining_ms: int, heartbeat_age_ms?: int \| null, warm_window_ms: int, requested_pool?: text \| null, cached_pool?: text \| null, cached_gemini_depleted?: bool \| null, cached_claude_gpt_depleted?: bool \| null, cached_used_gemini_fallback?: bool, pinned_default_id?: text \| null }` | `{ decision: "fast_reuse" \| "probe_cloud" \| "invalid_local", reason: text }` | — | — |
| `should_sweep_session_dir` | `{ valid_session_name: bool, is_current_session: bool, is_safe_dir: bool, recorded_pids_count: int, any_pid_alive: bool, dir_age_ms?: int \| null, grace_window_ms: int }` | `{ sweep: bool, reason: text }` | — | — |
| `extract_agy_conversation_id` | `{ rest_args: text[] }` | `{ conversation_id: text \| null }` | — | — |
| `classify_agy_herdr_resume` | `{ rest_args: text[] }` | `{ mode: "disabled_ephemeral" \| "explicit_id" \| "continue_workspace" \| "watch_index", conversation_id: text \| null, continue_latest: bool }` | — | — |

## Dependencies

- [SeatLease](../../contracts/accounts.md#seatlease)

</details>

## One fast launch and idle session with Sam

At `10:00` Sam runs `pdd agy --version`; `classify_agy_offline_passthrough` sees `--version` with no inference or wrapper session flags and routes directly to stock `agy` against her real `$HOME` with zero Cloud calls and zero symlinks. At `10:01` Sam opens a second `pdd agy` window while her first window already holds a live Gemini lease whose last heartbeat ran `12000` ms ago; `decide_shared_lease_fast_path` confirms the lease is unexpired, locally warm within `60000` ms, and matches the requested Gemini pool, so it returns `fast_reuse` without blocking on `heartbeat` or `GET /v1/accounts`. While Sam's terminal sits idle, `should_read_resume_index` compares the `stat()` fingerprint of `last_conversations.json` against the previous tick and returns `should_read: false` (`unchanged`) so zero bytes are read or JSON-parsed. At startup, `should_sweep_session_dir` clears a `720000`-ms-old metadata-less legacy `session-*` folder while preserving live sessions and recent folders under `600000` ms, and `extract_agy_conversation_id` recognizes `-r conv-7` and `--resume=conv-8` alongside `--conversation`. **Offline commands skip wrapper setup completely, unchanged resume metadata skips disk parsing, and warm matching shared leases join locally without blocking Cloud probes.**

## Routing offline commands directly to stock `agy`

### `classify_agy_offline_passthrough`

Before creating a session directory, acquiring a Cloud lease, or starting the loopback proxy, the launcher inspects the forwarded arguments to decide whether the invocation is a purely local offline command.

**Only allowlisted offline flags and subcommands with zero inference or wrapper session flags bypass session setup and run stock `agy` directly against the real personal home.**

Default omitted or `null` `has_wrapper_session_flag` to `false` (the launcher sets it to `true` whenever leading `--account`, `--allow-credits`, or `--no-credits` was supplied).

The offline allowlist matches `rest_args[0]` verbatim (exact case-sensitive token):
- Flags: `--version`, `-v`, `--help`, `-h`
- Subcommands: `help`, `changelog`, `mcp`, `plugin`, `plugins`, `conversations`, `agent`, `agents`

Inference and session flags checked in `rest_args` before the first `--` (matching either exact token or `<flag>=...` prefix): `-p`, `--print`, `--prompt`, `-i`, `--prompt-interactive`, `-m`, `--model`, `--conversation`, `-r`, `--resume`, `-c`, `--continue`, `--hub`, `--remote-agent`, `--remote-control`.

Check these rules from top to bottom and return the first match:

| # | Condition | `offline_passthrough` | `matched_token` | `reason` |
|---|---|---|---|---|
| 1 | `rest_args` is empty | `false` | `null` | `empty_args` |
| 2 | `has_wrapper_session_flag` is `true` | `false` | `null` | `wrapper_session_flag` |
| 3 | Any token in `rest_args` before `--` matches an inference/session flag above | `false` | `null` | `inference_flag_present` |
| 4 | `rest_args[0]` is in the offline allowlist above | `true` | `rest_args[0]` | `null` |
| 5 | Otherwise | `false` | `null` | `not_offline_command` |

For example: `["mcp", "list"]` returns `offline_passthrough: true`, `matched_token: "mcp"`, and `reason: null`, while `["--help", "--model", "gemini-2.5-pro"]` returns `offline_passthrough: false` and `reason: "inference_flag_present"`.

## Skipping idle `last_conversations.json` disk reads

### `should_read_resume_index`

On every poll tick of the resume-index watcher, the launcher calls `stat()` on `last_conversations.json` and compares its 7-field metadata fingerprint (`dev`, `ino`, `mtime_sec`, `mtime_nsec`, `ctime_sec`, `ctime_nsec`, `len`) before opening or JSON-parsing the file.

**When `last_conversations.json` is absent or its `stat()` fingerprint is unchanged, the watcher skips opening and parsing the file so idle wrapper CPU stays near `0%`.**

Default omitted or `null` `force_final_check` to `false`. Check these rules from top to bottom and return the first match:

| # | Condition | `should_read` | `reason` |
|---|---|---|---|
| 1 | `current_fingerprint` is omitted or `null` | `false` | `file_absent` |
| 2 | `force_final_check` is `true` | `true` | `forced_final` |
| 3 | `previous_fingerprint` is non-null and all seven fields (`dev`, `ino`, `mtime_sec`, `mtime_nsec`, `ctime_sec`, `ctime_nsec`, `len`) equal `current_fingerprint` | `false` | `unchanged` |
| 4 | Otherwise | `true` | `changed` |

Passing `force_final_check: true` once when `agy` exits ensures a final write within the same nanosecond tick is never missed without costing any idle reads. For example: two consecutive ticks seeing identical `(dev, ino, mtime_sec, mtime_nsec, ctime_sec, ctime_nsec, len)` return `should_read: false` and `reason: "unchanged"`, while an atomic rename changing `ino` returns `should_read: true` and `reason: "changed"`.

## Reusing locally warm shared leases without blocking Cloud probes

### `decide_shared_lease_fast_path`

When an unpinned launch discovers an existing shared lease with live holder PIDs, this check decides whether to join immediately with zero blocking Cloud calls or fall back to the `2500` ms `heartbeat` and `GET /v1/accounts` probe.

**A shared lease joins locally with zero blocking network calls only when it is live, unexpired, locally warm within `warm_window_ms`, and matches both the active default pin and cached model-group pool state.**

```mermaid
flowchart TD
  A["Shared lease candidate found"] --> B{"Unexpired and live PIDs?"}
  B -- No --> N1["Reject local candidate"]
  B -- Yes --> C{"Account ID and default pin ok?"}
  C -- No --> P["Run Cloud probe"]
  C -- Yes --> D{"Heartbeat fresh within window?"}
  D -- No --> P
  D -- Yes --> E{"Cached pool matches request?"}
  E -- No --> P
  E -- Yes --> F["Join locally without network calls"]
```

Default omitted or `null` `cached_used_gemini_fallback` to `false`. Treat blank whitespace strings for `account_id`, `requested_pool`, `cached_pool`, and `pinned_default_id` as absent (`null`). Check these rules from top to bottom and return the first match:

| # | Condition | `decision` | `reason` |
|---|---|---|---|
| 1 | `invalidated` is `true`, `has_live_pids` is `false`, or `remaining_ms <= min_remaining_ms` | `invalid_local` | `not_reusable_locally` |
| 2 | `account_id` is absent (`null` or blank) | `probe_cloud` | `missing_account_id` |
| 3 | `pinned_default_id` is present and `pinned_default_id != account_id` | `probe_cloud` | `pinned_default_mismatch` |
| 4 | `heartbeat_age_ms` is omitted, `null`, `< 0`, or `> warm_window_ms` | `probe_cloud` | `heartbeat_stale` |
| 5 | `cached_pool` is absent (`null` or blank) | `probe_cloud` | `missing_cached_pool` |
| 6 | `requested_pool` is `"gemini"` and `cached_gemini_depleted` is not `false` | `probe_cloud` | `pool_mismatch` |
| 7 | `requested_pool` is `"claude_gpt"` and either `cached_pool != "claude_gpt"` or `cached_claude_gpt_depleted` is not `false` | `probe_cloud` | `pool_mismatch` |
| 8 | `requested_pool` is absent (`null`) and neither (`cached_gemini_depleted` is `false`) nor (`cached_used_gemini_fallback` is `true` and `cached_claude_gpt_depleted` is `false`) | `probe_cloud` | `pool_mismatch` |
| 9 | Otherwise | `fast_reuse` | `warm_local_match` |

The default `warm_window_ms` is `60000` ms (`60` seconds). Requiring `cached_pool == "claude_gpt"` on `--model claude-*` launches ensures a healthy Gemini lease still probes Cloud so Gemini-depleted Claude seats are preferred to save Gemini quota. For example: a shared Gemini lease with `heartbeat_age_ms: 15000`, `warm_window_ms: 60000`, `cached_pool: "gemini"`, and `cached_gemini_depleted: false` returns `decision: "fast_reuse"` for a plain launch, while `heartbeat_age_ms: 75000` returns `decision: "probe_cloud"` with `reason: "heartbeat_stale"`.

## Sweeping dead and metadata-less orphan session folders

### `should_sweep_session_dir`

During startup garbage collection under the runtime lock, the launcher decides whether a session folder under `agy-rt` or `agy-runtime` is safe to delete, including legacy metadata-less folders whose `session.json` and `membership.json` are missing.

**Symlinks, foreign-owned folders, the current session, live PIDs, and recent metadata-less folders inside the grace window are never deleted, while dead sessions and stale metadata-less orphans past `grace_window_ms` are swept cleanly.**

Check these rules from top to bottom and return the first match:

| # | Condition | `sweep` | `reason` |
|---|---|---|---|
| 1 | `valid_session_name` is `false` | `false` | `invalid_name` |
| 2 | `is_current_session` is `true` | `false` | `current_session` |
| 3 | `is_safe_dir` is `false` (symlink or foreign-owned) | `false` | `unsafe_dir` |
| 4 | `recorded_pids_count > 0` and `any_pid_alive` is `true` | `false` | `pid_alive` |
| 5 | `recorded_pids_count > 0` and `any_pid_alive` is `false` | `true` | `dead_recorded_pids` |
| 6 | `recorded_pids_count == 0` and `dir_age_ms` is present (non-null) and `dir_age_ms >= grace_window_ms` | `true` | `stale_metadata_less_orphan` |
| 7 | Otherwise | `false` | `within_grace_window` |

The default `grace_window_ms` is `600000` ms (`10` minutes) so an initializing sibling that has not yet written `session.json` is never raced. For example: a metadata-less legacy `session-*` folder with `dir_age_ms: 600000` and `grace_window_ms: 600000` returns `sweep: true` (`stale_metadata_less_orphan`), while `dir_age_ms: 30000` returns `sweep: false` (`within_grace_window`).

## Capturing explicit resume IDs for Herdr

### `extract_agy_conversation_id`

Before spawning `agy`, the launcher scans forwarded arguments before the first `--` to detect an explicit conversation ID passed via `--conversation`, `--resume`, or `-r`.

**Any non-empty conversation ID passed via `--conversation`, `--resume`, or `-r` (in either space-separated or `=` form before `--`) is captured for Herdr pane restoration.**

Because `agy` uses Go-style flag parsing, long flags accept either `--name` or single-dash `-name` (both space-separated and `=` forms). Walk `rest_args` from index `0` and stop immediately upon encountering `"--"`, skipping the value operand of unrelated bare value-taking `agy` flags (`--model`/`-model`, `-m`, `--effort`/`-effort`, `--agent`/`-agent`, `--mode`/`-mode`, `--project`/`-project`, `--settings`/`-settings`, `--log-file`/`-log-file`, `--add-dir`/`-add-dir`, `--input-format`/`-input-format`, `--output-format`/`-output-format`, `--json-schema`/`-json-schema`, `--hub-port`/`-hub-port`, `--print-timeout`/`-print-timeout`, `-i`, `--prompt-interactive`/`-prompt-interactive`, `-p`, `--print`/`-print`, `--prompt`/`-prompt`) so prompt or option values such as `["-i", "--resume=fake"]` are never mistaken for resume flags:
- If a token equals `"--conversation"`, `"-conversation"`, `"--resume"`, `"-resume"`, or `"-r"`, inspect the next token: if it exists, is not `"--"`, and is non-empty after checking raw length (`> 0`), return `{ conversation_id: next_token }`.
- Otherwise, if a token starts with `"--conversation="`, `"-conversation="`, `"--resume="`, `"-resume="`, or `"-r="`, take the substring after `"="`: if it is non-empty, return `{ conversation_id: value }`.
- If an unrelated bare value-taking flag above appears without `"="`, consume its next token as that flag's value (stopping if the next token is `"--"`).
- If no matching non-empty ID appears before `"--"`, return `{ conversation_id: null }`.

For example: `["-r", "conv-42"]` returns `conversation_id: "conv-42"`, `["--resume=conv-99"]` returns `conversation_id: "conv-99"`, and `["-i", "--resume=fake"]` or `["--", "-r", "ignored"]` returns `conversation_id: null`.

### `classify_agy_herdr_resume`

Before launching `agy` inside a Herdr pane, the launcher classifies forwarded arguments before the first `--` to decide whether Herdr `pane.report_agent_session` reporting is disabled (non-interactive or ephemeral run), uses an explicit conversation ID, continues the workspace's existing conversation (`--continue` / `-c`), or watches `last_conversations.json` for a new conversation.

**Non-interactive and ephemeral `agy` invocations (non-interactive subcommands `acp`, `models`, `mic-serve`, `remote-control`, `server`, `install`, or `-p`, `--print`/`-print`, `--prompt`/`-prompt`, `--input-format`/`-input-format`, `--output-format`/`-output-format`, `--print-timeout`/`-print-timeout`, `--no-session-persistence`/`-no-session-persistence`) never report to Herdr; interactive `--continue`/`-continue` and `-c` continue the workspace's recorded conversation.**

Walk `rest_args` from index `0` and stop immediately upon encountering `"--"`. Because `agy` uses Go-style flag parsing, long flags accept either `--name` or single-dash `-name` (both space-separated and `=` forms). First check whether the current flag token matches a non-interactive or ephemeral flag (before consuming values of other flags). When another bare value-taking `agy` flag (`--model`/`-model`, `-m`, `--effort`/`-effort`, `--agent`/`-agent`, `--mode`/`-mode`, `--project`/`-project`, `--settings`/`-settings`, `--log-file`/`-log-file`, `--add-dir`/`-add-dir`, `--json-schema`/`-json-schema`, `--hub-port`/`-hub-port`, `-i`, `--prompt-interactive`/`-prompt-interactive`, `--conversation`/`-conversation`, `--resume`/`-resume`, `-r`) appears without `=`, consume its next token as that flag's value (stopping if the next token is `"--"`) so prompt or option values such as `["-i", "-p"]` are not misclassified as flags. Apply these rules from top to bottom and return the first match:

| # | Condition (before `"--"`) | `mode` | `conversation_id` | `continue_latest` |
|---|---|---|---|---|
| 1 | The first non-flag positional token before `"--"` is one of `"acp"`, `"models"`, `"mic-serve"`, `"remote-control"`, `"server"`, or `"install"`, OR any flag token is `"-p"` (single dash only, never `"--p"`) or (with `--` or single `-`) `print`, `prompt`, `input-format`, `output-format`, `print-timeout`, or `no-session-persistence`, in bare or `=` form (except literal `"--no-session-persistence=false"` / `"-no-session-persistence=false"`) | `"disabled_ephemeral"` | `null` | `false` |
| 2 | `extract_agy_conversation_id` finds a non-empty `id` via `--conversation`/`-conversation`, `--resume`/`-resume`, or `-r` (single dash only, never `"--r"`) | `"explicit_id"` | `id` | `false` |
| 3 | The last continue flag before `"--"` (`"--continue"`, `"-continue"`, `"-c"` — never `"--c"` — or `=true`/`=false` form) is enabled (bare or `=true`, not cancelled by a later `=false`) | `"continue_workspace"` | `null` | `true` |
| 4 | Otherwise | `"watch_index"` | `null` | `false` |

For example: `["-p", "review this"]` and `["--conversation", "c-1", "--no-session-persistence"]` return `mode: "disabled_ephemeral"`, `["--continue"]` and `["-c"]` return `mode: "continue_workspace"` with `continue_latest: true`, `["-i", "-p"]` and `["--", "-p"]` return `mode: "watch_index"`, and `["-r", "conv-7"]` returns `mode: "explicit_id"` with `conversation_id: "conv-7"`.
