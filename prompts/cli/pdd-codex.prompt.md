# PDD Codex launcher

Launches the user's installed `codex` binary through the PDD Cloud gateway without modifying stock `codex` or `~/.codex/auth.json`.

Sharing Codex seats across a team must never overwrite personal sign-in files or abandon a run when one seat hits a quota limit. An isolated runtime folder with PID reference counting, safe seat notices, and bounded failover keeps personal credentials untouched and non-interactive runs dependable.

**In short**
- Starts when a person or script runs `pdd codex` or `pdd-codex`.
- Limits: runtime and cache folders use mode `0700` with `0600` files, shared lease reuse needs more than `5` minutes left, locks recover after `30` seconds, the catalog cache caps at `32` entries (`16 MiB` total, `2 MiB` per entry, `300` s fresh for `/codex/models`, `120` s fresh for `/ps/plugins/installed`, `86400` s max ETag window), and unpinned `exec` retries up to `3` fresh leases (`4 MiB` stdin cap).
- When it says no: invalid arguments exit `2`, missing `codex` exits `127`, unauthenticated local proxy callers get HTTP `403`, upstream `401`/`403` purges the account cache, and exhausted or pinned `exec` failures print one redacted `pdd-codex: [<code>] <message>` line to `stderr`.

![Inputs, outputs and dependencies of cli/pdd-codex](../../.pdd/cards/cli/pdd-codex.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_pdd_codex_args` | `{ argv: text[], subcommand_mode: bool }` | [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig) | `invalid_args` | — |
| `resolve_wrapper_flag_hint` | `{ tool: text, argv: text[], exit_code: int, subcommand_mode?: bool }` | `{ hint: text \| null }` | — | — |
| `acquire_shared_runtime_session` | `{ env, cwd, skip_account_ids?, force_fresh?, now?, cached_lease?, live_lease_ids?, selected_account_id?, revoked_account_ids?, allow_paid_credits? }` | [SeatLease](../../contracts/accounts.md#seatlease) | `unsafe_runtime_dir`, `symlink_refused`, `all_cooling`, `reauth_required` | `login-pool.lease_cloud_account`, `login-pool.materialize_local_codex_auth`, `fs.lock`, `fs.read_shared_lease`, `fs.unlink`, `fs.write_shared_lease`, `fs.write` |
| `release_shared_runtime_session` | `{ env, lease_id, cached_lease?, live_lease_ids? }` | Lease ID sent for release or `null` | `unsafe_runtime_dir`, `symlink_refused` | `fs.lock`, `fs.read_shared_lease`, `fs.unlink`, `cloud.release_lease` |
| `read_live_codex_runtime_leases` | `{ env }` | `{ leases: SeatLease[] }` | — | `fs.read` |
| `plan_codex_catalog_request` | `{ method: text, path: text, query?: text \| null, account_id?: text \| null, plan_type?: text \| null, owner_solo_mode: bool, gateway_origin: text, client_version?: text \| null, openai_beta?: text \| null, proxy_nonce_valid: bool, bearer_grant_valid: bool, host_is_loopback: bool, has_origin_header: bool, lease_valid: bool, cache_enabled: bool, has_request_body?: bool, has_upgrade_header?: bool, has_disallowed_request_headers?: bool, client_if_none_match?: text \| null, force_revalidate?: bool, in_flight_match?: bool, now_unix_s: int, cached_entry?: object \| null }` | `{ action: text, http_status: int \| null, canonical_path: text \| null, cache_eligible: bool, cache_key: text \| null, upstream_if_none_match: text \| null, purge_plugins_cache: bool }` | — | — |
| `apply_codex_catalog_response` | `{ upstream_status: int, cache_eligible: bool, has_cached_entry: bool, client_sent_if_none_match?: bool, client_if_none_match_matches_cached?: bool, is_streaming?: bool, is_json_content_type?: bool, body_bytes?: int, has_error_field?: bool, has_valid_shape?: bool, has_signed_download_urls?: bool, has_secret_content?: bool, upstream_x_models_etag?: text \| null, cached_models_etag?: text \| null }` | `{ client_status: int, serve_cached_body: bool, store_cache: bool, refresh_cached_at: bool, purge_account_cache: bool, mark_models_stale: bool, reject_reason: text \| null }` | — | — |
| `resolve_codex_analytics_flag` | `{ codex_args: text[], env_analytics?: text \| null, config_analytics_enabled?: bool \| null }` | `{ cli_override: text \| null, effective_source: text, analytics_disabled: bool }` | — | — |
| `run_pdd_codex` | `{ argv: text[], cwd, env, is_tty: bool }` | `{ exit_code: int }` | `codex_not_found`, `invalid_args` | `codex-seat-visibility.resolveCodexSeatNotice`, `wrapper-native-parity.resolve_codex_launch_policy`, `login-pool.lease_cloud_account`, `secret-redaction.redactSecrets`, `process.spawn` |

## External ports

- `cloud.release_lease` — `{ lease_id }` → `{ ok: bool }`
- `fs.lock`
- `fs.read`
- `fs.read_shared_lease` — `{ provider }` → `{ value: SeatLease | null }`
- `fs.unlink` — `{ path }` → `{ ok: bool }`
- `fs.write`
- `fs.write_shared_lease` — `{ provider, value: SeatLease }` → `{ ok: bool }`
- `process.spawn`

## Dependencies

- [Codex active seat visibility](codex-seat-visibility.prompt.md)
- [Codex rollout path repair](codex-rollout-repair.prompt.md)
- [Wrapper native-parity launch and enrollment policies](wrapper-native-parity.prompt.md#resolve_codex_launch_policy)
- [Cloud accounts and login pool](login-pool.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [SeatVisibilityReport](../../contracts/accounts.md#seatvisibilityreport)
- [LeaseRequest](../../contracts/accounts.md#leaserequest)
- [LeaseResponse](../../contracts/accounts.md#leaseresponse)

</details>

## One Codex session with Alex

Alex runs `pdd codex` in `~/work/api`. The launcher parses his arguments, acquires or joins the user-owned `0700` shared runtime folder under `<stateDir>/codex-runtime/pdd-codex-<uid>`, and links `<runtime>/config.toml` to `~/.codex/config.toml` without touching `~/.codex/auth.json`. It asks `resolveCodexSeatNotice` for the startup notice and writes `pdd-codex: using PDD Cloud seat "cx4" (owner, auto-rotate on)` to `stderr`. Next it starts an ephemeral loopback catalog proxy bound strictly to `127.0.0.1` for the active lease, ensures `127.0.0.1` and `localhost` are in `NO_PROXY`/`no_proxy`, applies any explicit `PDD_CODEX_ANALYTICS` setting without overriding user CLI flags or faking telemetry replies, strips `PDD_*` and ambient OpenAI or Codex tokens from the child environment, sets `CODEX_HOME=<runtimeDir>` and `CODEX_CONNECTORS_TOKEN`, and runs stock `codex` with a jittered background heartbeat. When `codex` fires duplicate startup `/codex/models` and safe `/ps/plugins/installed` requests without `If-None-Match`, the loopback proxy coalesces concurrent duplicates, serves fresh per-account cached entries locally, and revalidates stale entries with conditional `If-None-Match` so `pdd_cloud` returns `304 Not Modified`. **Personal `~/.codex/auth.json` stays untouched from launch to exit, and every temporary auth file, proxy socket, and released lease cleans up automatically.** When Alex exits, because no other live PID remains, the launcher shuts down the loopback proxy, unlinks `<runtime>/auth.json` and `lease.json`, stops any runtime app-server daemon, normalizes saved runtime paths back to `~/.codex`, and releases the Cloud lease.

## Arguments, sessions, and live leases

### `parse_pdd_codex_args`

**Separates leading PDD wrapper flags from Codex arguments and routes local offline commands without acquiring a Cloud lease.**

It accepts leading `--account LABEL`, `--allow-credits`, `--no-credits`, and `--pdd-help` only before the first non-option token or `--`, forwarding `allow_paid_credits` on lease requests when specified. In `pdd codex` subcommand mode, it keeps the entire remainder verbatim after leading PDD flags, including `--`.

- Local `--version`, `-V`, `--help`, `-h`, `help`, `completion`, `update`, `sandbox`, `app`, and bare `mcp` pass straight to stock `codex` without a Cloud lease.
- `logout` revokes and clears only the PDD shared runtime lease without touching `~/.codex/auth.json`. `login` prints enrollment guidance without touching `~/.codex/auth.json`.
- Offline-safe local subcommands (`mcp add|remove|list|get`, `plugin marketplace`, `features`, `apply`, `a`, `archive`, `unarchive`, `delete`, `migrate-rollouts`, `migrate-nfs-db`) run in a temporary directory mirrored to `~/.codex/config.toml` with comment-preserving writeback normalization.
- Modern `0.178.0` flags and subcommands (`--cloud`, `--env`, `-C=dir`, `-m=model`, `remote-control`, `plugin`, and `review` routed as `leased_exec`) follow [Wrapper native-parity launch and enrollment policies](wrapper-native-parity.prompt.md#resolve_codex_launch_policy).

For example: `pdd codex --account -bad` says no with `invalid_args` and exit `2` because labels starting with `-` or blank labels are disallowed.

It says no when:

- `--account` has a blank or dash-prefixed label, or a leading wrapper flag is malformed → `invalid_args`

### `resolve_wrapper_flag_hint`

**Returns a single-line flag-ordering hint only when the wrapped tool exits non-zero and a PDD wrapper flag appeared in forwarded arguments before `--`.**

Given `tool` (`"codex"`, `"claude"`, or `"agy"`), the raw wrapper `argv`, the wrapped process `exit_code`, and optional `subcommand_mode` (default `true`), it parses leading PDD wrapper flags (`--account LABEL`, `--account=LABEL`, `--allow-credits`, `--no-credits`, `--pdd-help`) until `--` or the first non-wrapper token.

- If `exit_code` is `0`, return `{ "hint": null }`.
- If leading parsing stopped at `--` (whether `--` stays in forwarded arguments in subcommand mode or is consumed after leading flags in standalone mode), every remaining token is after `--`, so return `{ "hint": null }`.
- Otherwise, scan the forwarded arguments in order and stop at `--`. On the first token matching `--account`, `--account=*` (prefix `--account=`), `--allow-credits`, `--no-credits`, or `--pdd-help`, map `--account` or `--account=*` to `--account <label>` (never echoing the supplied value so secrets cannot leak) and keep `--allow-credits`, `--no-credits`, or `--pdd-help` verbatim. Return `{ "hint": "Hint: put <flag> right after pdd <tool>, before <tool> flags." }`.
- If no PDD wrapper flag appears before `--` (including when all PDD flags were already parsed in leading position, or when a token only shares a prefix such as `--account-id`), return `{ "hint": null }`.

For example: for `tool: "codex"`, `argv: ["--dangerously-bypass-approvals-and-sandbox", "--account", "team-a"]`, and `exit_code: 2`, it returns `{ "hint": "Hint: put --account <label> right after pdd codex, before codex flags." }`; for `exit_code: 0` or `argv: ["--", "--account", "team-a"]`, it returns `{ "hint": null }`.

### `acquire_shared_runtime_session`

Acquires or reuses a PID-ref-counted `0700` shared runtime folder under `<stateDir>/codex-runtime/pdd-codex-<uid>` (never `/tmp`), or creates an isolated pinned folder.

**An unpinned launch asks PDD Cloud for a fresh lease unless another live Codex wrapper still holds a usable shared lease.** For unpinned launches, an atomic lock directory serializes access with dead-owner and `30`-second stale recovery. It ensures baseline `~/.codex` folders exist, mirrors safe entries, and atomically symlinks `<runtime>/config.toml` to `~/.codex/config.toml`. Each holder writes a PID record under `pids/` that records the `lease_id` it holds, and every newly written shared `lease.json` records `selected_account_id` from the saved Codex selection at acquisition time. Runtime directories and target files must be private and user-owned; symlinks are refused before reading or changing the cache. When these effects are simulated, the injected snapshot supplies the UTC time as `now`, each verified sibling holder's lease ID in `live_lease_ids`, the saved Codex choice in `selected_account_id`, and known unusable account IDs in `revoked_account_ids`. A supplied `cached_lease` is a snapshot of the shared file; when omitted, the launcher reads the file through `fs.read_shared_lease`.

| What the launcher finds | What the next unpinned launch does |
|---|---|
| No other live `pdd codex` or `pdd-codex` holder holds the cached `lease_id`, or `force_fresh` is `true`. A sibling holding a different `lease_id` is insufficient. | Unlinks the stale shared `lease.json` through `fs.unlink` (and clears `auth.json` when no live sibling remains or `force_fresh` is set) before requesting a fresh Cloud lease, even when expiry is still in the future. |
| A live sibling holds the cached lease, but the lease is marked `invalidated`, the seat is in `skip_account_ids` or known to have been paused, left, removed, or revoked, saved state shows the Codex selection changed since acquisition, or the cached `account_id` has an unresolved local sign-in mark. | Unlinks the stale shared `lease.json` through `fs.unlink` before requesting a fresh Cloud lease, while preserving `auth.json` for a running sibling until the fresh lease atomically replaces it. The old `lease.json` stays absent if the fresh request fails. A missing saved selection or a saved preference that Cloud already fell back from does not by itself invalidate a live lease. |
| A live sibling holds the cached lease and the seat is still usable. The lease has `auto_rotate: true`, a nonblank `lease_id` and `pddg_` gateway grant, and strictly more than `5` minutes before expiry. | Reuses the shared lease without a new lease request, except that `--no-credits` requires a fresh request with `allow_paid_credits: false` when Cloud leased the cached seat as `paid_credits` in `billing_mode` or `funding.tier`. |
| The cache is missing, unreadable, or otherwise ineligible for reuse. | Requests a fresh Cloud lease using the current selection and credits rules, writes `auth.json` and `lease.json` atomically through `fs.write_shared_lease`, and records the holder PID with the new `lease_id`. |

Reuse relies on locally known seat state and existing heartbeat results. Pinned launches (`--account LABEL`, or an unpinned launch when `accounts-state.json` records `state: "cooling"`, `auto_rotate: false`, boolean `pinned_while_cooling: true`, and a non-empty label) run in an isolated `0700` `pdd-codex-pin-*` folder with `auto_rotate: false` and `allow_cooling: true` that is revoked and removed on exit without reading or writing the shared cache. An explicit `--account LABEL` always wins over a saved pin, and a cooling seat without boolean `pinned_while_cooling: true` uses normal ready-account selection.

For example: if one terminal already holds a usable shared lease with `22` minutes left, a second unpinned `pdd codex` reuses that lease; if `pdd accounts pause` cleared the cache or only `3` minutes remain, it acquires a fresh lease instead.

It says no when:

- the runtime folder is foreign-owned or fails permission checks → `unsafe_runtime_dir`
- an unsafe symlink is found in the runtime folder → `symlink_refused`
- every enrolled Codex seat is cooling → `all_cooling`
- the leased seat requires re-authentication → `reauth_required`

### `release_shared_runtime_session`

**Each exiting wrapper drops its own PID reference and releases its Cloud lease only when no other live holder uses that same `lease_id`.**

If another live holder still holds the same `lease_id`, the launcher returns `null` and leaves `lease.json`, `auth.json`, and the Cloud lease untouched. When the last holder of that `lease_id` exits, the launcher sends a best-effort release request for its Cloud `lease_id` and returns that ID even if `lease.json` already holds a newer replacement lease. It unlinks `lease.json` only when the file's `lease_id` matches the exiting holder's `lease_id`, and it unlinks `auth.json` and stops the runtime app-server daemon only when no live holder remains at all. For example, when `fixture-lease-a` exits after `fixture-lease-b` took over the shared cache, Cloud receives a release for `fixture-lease-a`, while `fixture-lease-b` and the shared `auth.json` stay intact for `fixture-lease-b`'s live holders. The same safe-path rules apply.

It says no when:

- the runtime folder is foreign-owned or fails permission checks → `unsafe_runtime_dir`
- an unsafe symlink is found in the runtime folder → `symlink_refused`

### `read_live_codex_runtime_leases`

Inspects shared and pinned `lease.json` files strictly read-only and returns every currently live Codex seat lease.

**It never creates directories, acquires locks, follows symlinks, or opens `auth.json`.**

## Catalog caching, plugin deduplication, and analytics opt-out

Native Codex `0.179.0` never sends `If-None-Match` on `/codex/models` or `/ps/plugins/installed`, fires duplicate startup requests within milliseconds, and re-downloads the full catalog even while `models_cache.json` is fresh. A per-session loopback HTTP proxy bound to `127.0.0.1` sits in front of the active PDD Cloud gateway, coalesces concurrent startup duplicates, reuses safe per-account disk entries under `<stateDir>/codex-cache/`, and revalidates stale entries with conditional `If-None-Match` so `pdd_cloud` returns `304 Not Modified`.

Disk cache reads, writes, and purges serialize under an atomic lock directory inside `<stateDir>/codex-cache/` (`0700` user-owned directory, `0600` atomic files, dead-owner and `30`-second stale lock recovery, capped at `32` entries and `16777216` bytes / `16 MiB` LRU). A monotonic per-account purge epoch prevents an in-flight `200` write or `304` refresh from resurrecting entries after a purge; if a `304` arrives after its cached body was purged mid-flight, the proxy performs one fresh uncached origin `GET` without `If-None-Match`. If `<stateDir>/codex-cache/` fails private-directory or symlink safety checks, the launcher refuses to read or write the unsafe folder, prints one redacted warning to `stderr`, and continues with disk caching disabled.

### `plan_codex_catalog_request`

Decides whether an incoming loopback request is rejected, passed straight through upstream, coalesced into an active in-flight fetch, served from the per-account cache, revalidated with `If-None-Match`, or fetched fresh from origin.

**Only authenticated loopback `GET` requests for `/codex/models` or non-signed `/ps/plugins/installed` with an active lease and non-blank `account_id` may coalesce or use the per-account cache.**

```mermaid
flowchart TD
  A{"Local auth valid?"} -- No --> N1["Reject caller"]
  A -- Yes --> B{"Cacheable read?"}
  B -- No --> P["Pass straight through"]
  B -- Yes --> C{"Fresh entry ready?"}
  C -- Yes --> H["Serve local cache"]
  C -- No --> D{"Same fetch in flight?"}
  D -- Yes --> W["Wait for leader"]
  D -- No --> E["Fetch or revalidate upstream"]
```

Evaluate these rules from top to bottom and return the first matching outcome:

1. Local authentication and anti-rebinding check: `proxy_nonce_valid` and `bearer_grant_valid` use constant-time comparison against the session's random path nonce and bound lease grant (accepting `Authorization: Bearer <grant>` or legacy `x-pdd-gateway-grant: <grant>`), and `host_is_loopback` requires the exact `Host` header `127.0.0.1:<bound_port>`. If `proxy_nonce_valid` is `false`, `bearer_grant_valid` is `false`, `host_is_loopback` is `false`, or `has_origin_header` is `true`, return `{ action: "reject_unauthenticated", http_status: 403, canonical_path: null, cache_eligible: false, cache_key: null, upstream_if_none_match: null, purge_plugins_cache: false }`.
2. Normalize `method` by trimming and uppercasing. Reject `path` as cache-ineligible (`passthrough`) if it contains ASCII control characters, duplicate slashes (`//`), dot-segments (`/.` or `/..`), or malformed percent escapes. Otherwise strip any leading `/v1/codex-gateway/lse_[^/]+/backend-api`, `/v1/codex-gateway/backend-api`, or `/backend-api` prefix and any trailing `/` (keeping `/` if empty). Map `/codex/models`, `/models`, and `/v1/models` to `canonical_path` `"/codex/models"` (fresh TTL `300` seconds). Map `/ps/plugins/installed` to `canonical_path` `"/ps/plugins/installed"` (fresh TTL `120` seconds). Any other normalized path has no cacheable `canonical_path`.
3. Plugin mutation invalidation: if `method` is `POST`, `PUT`, `PATCH`, or `DELETE` and the normalized path is `/ps/plugins` or starts with `/ps/plugins/`, return `{ action: "passthrough", http_status: null, canonical_path: null, cache_eligible: false, cache_key: null, upstream_if_none_match: null, purge_plugins_cache: true }`.
4. Cache eligibility: require ALL of `cache_enabled` is `true`, `lease_valid` is `true`, `method` is `GET`, `canonical_path` is `"/codex/models"` or `"/ps/plugins/installed"`, `has_request_body` is not `true`, `has_upgrade_header` is not `true`, `has_disallowed_request_headers` (such as `Range`, `Cookie`, `Transfer-Encoding`, or any `If-*` header other than `If-None-Match`) is not `true`, `account_id` is non-empty after trimming, and `gateway_origin` is non-empty after trimming. Parse `query` by stripping any leading `?`, splitting on `&` (ignoring empty segments), splitting each segment on the first `=`, and percent-decoding and trimming each key and value; if any percent escape is malformed, treat the request as ineligible. For `"/ps/plugins/installed"`, if any decoded key matches `includedownloadurls` (case-insensitive) and its decoded trimmed lowercased value is anything other than `false` or `0` (including `true`, `1`, or a missing value), treat the request as ineligible so expiring signed download URLs are never cached. Also reject as ineligible if any key field (`account_id`, `plan_type`, `gateway_origin`, decoded query keys or values, `client_version`, or `openai_beta`) contains `|` or ASCII control characters. If any eligibility check fails, return `{ action: "passthrough", http_status: null, canonical_path: null, cache_eligible: false, cache_key: null, upstream_if_none_match: null, purge_plugins_cache: false }`.
5. Build the per-account isolation key `cache_key` as `<account_id>|<plan_type>|<mode>|<gateway_origin>|<canonical_path>|<sorted_query>|<client_version>|<openai_beta>`: trim `account_id`; trim and lowercase `plan_type` (default `""`); use `"solo"` when `owner_solo_mode` is `true` else `"shared"`; trim, lowercase, and strip trailing `/` from `gateway_origin`; sort decoded non-empty `key=value` query pairs lexicographically and join with `&` (default `""`); trim `client_version` (extracted from the `version` request header, else the `client_version` query parameter, default `""`); trim `openai_beta` (extracted from the `openai-beta` request header, default `""`). On disk, each entry is stored under `<stateDir>/codex-cache/<sha256(cache_key)>.json`.
6. Check `cached_entry` (`{ cache_key: text, etag?: text | null, fetched_at_unix_s: int, stale?: bool }`): let `entry_matches` be `true` when `cached_entry` is non-null, `cached_entry.cache_key` equals `cache_key`, and `cached_entry.fetched_at_unix_s` is an integer, with `age_s = now_unix_s - cached_entry.fetched_at_unix_s`.
   - Fresh local reuse: when `entry_matches` is `true`, `cached_entry.stale` is not `true`, `force_revalidate` is not `true`, and `0 <= age_s < fresh_ttl_s` (`300` for `/codex/models`, `120` for `/ps/plugins/installed`): if `client_if_none_match` is non-blank and matches `cached_entry` (trimmed value `*` matches any fresh entry, or any comma-separated entity-tag weak-matches a non-blank `cached_entry.etag` by comparing quoted opaque values after stripping optional leading `W/`), return `action: "serve_fresh_304"` and `http_status: 304`; otherwise return `action: "serve_fresh_cache"` and `http_status: 200`. Both return `canonical_path`, `cache_eligible: true`, `cache_key`, `upstream_if_none_match: null`, and `purge_plugins_cache: false`.
   - In-run singleflight coalescing: when `in_flight_match` is `true`, return `action: "coalesce_in_flight"`, `http_status: null`, `canonical_path`, `cache_eligible: true`, `cache_key`, `upstream_if_none_match: null`, and `purge_plugins_cache: false`. Waiters share a safe leader `200` (or `304`-refreshed `200`) reply, applying each waiter's own `If-None-Match` check independently; if the leader receives `401`/`403`, propagate the auth status and purge; if the leader receives an uncacheable `200`, streaming reply, or transport error, waiters forward directly once without looping.
   - Conditional ETag revalidation: when `entry_matches` is `true`, `cached_entry.etag` is non-empty after trimming, and `0 <= age_s < 86400` (`24` hours), return `action: "revalidate_if_none_match"`, `http_status: null`, `canonical_path`, `cache_eligible: true`, `cache_key`, `upstream_if_none_match` set to trimmed `cached_entry.etag`, and `purge_plugins_cache: false`.
   - Fresh origin fetch: otherwise (cold miss, cross-account mismatch, missing `fetched_at_unix_s`, clock skew `age_s < 0`, age `>= 86400` seconds, or stale entry with no `etag`), return `action: "fetch_origin"`, `http_status: null`, `canonical_path`, `cache_eligible: true`, `cache_key`, `upstream_if_none_match: null`, and `purge_plugins_cache: false`.

For example: on Run 2 `17` seconds after Run 1 cached `/codex/models?client_version=0.179.0` for `acc_alpha` (`pro`, `shared`), `plan_codex_catalog_request` returns `action: "serve_fresh_cache"` and `http_status: 200`; `360` seconds later it returns `action: "revalidate_if_none_match"` with `upstream_if_none_match` set to the cached `etag`; switching to `acc_beta` on the same `pro` plan returns `action: "fetch_origin"` with a distinct `cache_key`.

### `apply_codex_catalog_response`

Evaluates an upstream gateway reply to decide what status reaches `codex`, whether a `304` refreshes the cached body into a `200`, whether a `200` is safe to save, whether a `401`/`403` purges the account's cache, and whether a changed `X-Models-Etag` marks the models cache stale.

**An upstream `401` or `403` immediately purges every cached entry for the active account and never serves stale cached data, while signed download URLs and secrets are never stored.**

First determine the response row from top to bottom:

| # | Condition | `client_status` | `serve_cached_body` | `store_cache` | `refresh_cached_at` | `purge_account_cache` | `reject_reason` |
|---|---|---|---|---|---|---|---|
| 1 | `upstream_status` is `401` or `403` | `upstream_status` | `false` | `false` | `false` | `true` | `auth_invalidated` |
| 2 | `upstream_status` is `304`, `cache_eligible` is `true`, `has_cached_entry` is `true`, `client_sent_if_none_match` is `true`, and `client_if_none_match_matches_cached` is `true` | `304` | `false` | `false` | `true` | `false` | `null` |
| 3 | `upstream_status` is `304`, `cache_eligible` is `true`, and `has_cached_entry` is `true` | `200` | `true` | `false` | `true` | `false` | `null` |
| 4 | `cache_eligible` is `false` | `upstream_status` | `false` | `false` | `false` | `false` | `null` |
| 5 | `upstream_status` is not `200` (such as `304` without a cached entry, `429`, or `5xx`) | `upstream_status` | `false` | `false` | `false` | `false` | `uncacheable_status` |
| 6 | `is_streaming` is `true` | `200` | `false` | `false` | `false` | `false` | `streaming_response` |
| 7 | `is_json_content_type` is not `true` | `200` | `false` | `false` | `false` | `false` | `non_json_content_type` |
| 8 | `body_bytes` is missing, `<= 0`, or `> 2097152` (`2 MiB`) | `200` | `false` | `false` | `false` | `false` | `body_size_out_of_bounds` |
| 9 | `has_error_field` is `true` or `has_valid_shape` is not `true` | `200` | `false` | `false` | `false` | `false` | `invalid_payload_shape` |
| 10 | `has_signed_download_urls` is `true` | `200` | `false` | `false` | `false` | `false` | `signed_download_urls` |
| 11 | `has_secret_content` is `true` | `200` | `false` | `false` | `false` | `false` | `secret_content_detected` |
| 12 | Otherwise (safe buffered `200` JSON) | `200` | `false` | `true` | `false` | `false` | `null` |

Then compute `mark_models_stale`: set `mark_models_stale` to `true` ONLY when `store_cache` is `false`, `purge_account_cache` is `false`, `200 <= upstream_status < 300`, both `upstream_x_models_etag` and `cached_models_etag` are non-empty after trimming, and their normalized tags differ after trimming, stripping optional leading `W/`, and stripping optional outer double quotes (`"`); otherwise `false`. Saving a brand-new `200` catalog (`store_cache: true`) never marks itself stale. When `refresh_cached_at` is `true`, reset `stale` to `false`, update `fetched_at_unix_s` to `now_unix_s`, and update stored `etag`, `x-models-etag`, and `last-modified` if returned on the `304`.

For cache-eligible upstream fetches, request `Accept-Encoding: gzip` upstream, decompress gzip under the strict `2097152`-byte (`2 MiB`) decoded cap (bypassing cache storage and passing raw bytes through untouched on unsupported encodings or cap overflow), inspect the decoded UTF-8 JSON, and save/serve uncompressed UTF-8 JSON keeping only safe representation headers (`content-type`, `etag`, `x-models-etag`, `last-modified`) with no `content-encoding`, `set-cookie`, auth, or request-ID headers. Define the safety predicates on the decoded response as follows:

- `is_json_content_type`: media type before `;` is `application/json` or `application/*+json` (case-insensitive), excluding `application/problem+json`.
- `has_error_field`: parsed JSON root is an object with a non-null `"error"` key.
- `has_valid_shape`: for `/codex/models`, root is a JSON object with a non-empty `"models"` or `"data"` array of objects; for `/ps/plugins/installed`, root is a JSON array of objects, or a JSON object whose `"plugins"`, `"installed"`, `"items"`, or `"data"` field (when present and non-null) is an array of objects.
- `has_signed_download_urls`: inspecting parsed JSON string keys and values case-insensitively across any cacheable response, true when any key is `download_url`, `downloadUrl`, `signed_url`, `signedUrl`, `presigned_url`, or `presignedUrl` with a non-empty string value, or any URL string contains `X-Amz-Signature`, `X-Amz-Algorithm`, `X-Amz-Credential`, `X-Amz-Security-Token`, `X-Goog-Signature`, `X-Goog-Algorithm`, `Policy=`, `Key-Pair-Id=`, `Signature=`, `Expires=`, `sig=`, `se=`, `sv=`, `sp=`, `st=`, or `sr=`.
- `has_secret_content`: true when any parsed JSON key matches a credential field (`access_token`, `refresh_token`, `id_token`, `session_token`, `api_key`, `private_key`, `authorization`, `cookie`, `set-cookie`, `password`, `secret`, `credentials`) or any parsed string or stored header matches an anchored token pattern aligned with [Shared secret redaction](secret-redaction.prompt.md) (`\bpddg_[A-Za-z0-9._-]{8,}`, `\bsk-(?:proj-|live-|test-)?[A-Za-z0-9_-]{20,}`, `\bgh[pousr]_[A-Za-z0-9_]{20,}`, or `\bBearer\s+[A-Za-z0-9._~+/=-]{20,}`), so ordinary prose such as `ask-for-approval` or `disk-backed` inside model instructions never triggers false positives.

For example: when revalidation receives upstream HTTP `304` for native `codex` (`client_sent_if_none_match: false`), it returns `client_status: 200`, `serve_cached_body: true`, and `refresh_cached_at: true`; when a `/ps/plugins/installed` `200` reply contains signed download URLs, it returns `client_status: 200`, `store_cache: false`, and `reject_reason: "signed_download_urls"`.

### `resolve_codex_analytics_flag`

Resolves explicit user-controlled Codex telemetry configuration without overriding user CLI opt-in or faking upstream telemetry responses.

**Explicit CLI `-c analytics.enabled=...` flags always win over `PDD_CODEX_ANALYTICS`, an unset `PDD_CODEX_ANALYTICS` preserves `~/.codex/config.toml` and native defaults untouched, and `POST /codex/analytics-events/events` is never intercepted or faked.**

Evaluate these layers from top to bottom and return the first match:

1. User CLI override before `--`: scan `codex_args` in order and stop at `--`, skipping the value operand of unrelated Codex global value flags (`-m`, `--model`, `-C`, `--cd`, `-p`, `--profile`, `-s`, `--sandbox`, `-i`, `--image`, `-a`, `--ask-for-approval`, `--add-dir`, `--env`, `--color`, `--enable`, `--disable`, `--remote`, `--remote-auth-token-env`, `--local-provider`) so option values are never mistaken for `-c`. Parse every `-c <expr>`, `--config <expr>`, `-c=<expr>`, and `--config=<expr>` operand using TOML semantics (never matching string literals or nested sub-tables) for dotted `analytics.enabled = true|false` or top-level inline table `analytics = { ... enabled = true|false ... }`. If at least one matches, take the last matching boolean value `v` and return `{ cli_override: null, effective_source: "cli", analytics_disabled: !v }`.
2. Explicit environment override (`env_analytics`, read from `PDD_CODEX_ANALYTICS` before stripping `PDD_*`): trim and lowercase `env_analytics`:
   - `"0"`, `"false"`, or `"off"` → `{ cli_override: "analytics.enabled=false", effective_source: "env", analytics_disabled: true }`
   - `"1"`, `"true"`, or `"on"` → `{ cli_override: "analytics.enabled=true", effective_source: "env", analytics_disabled: false }`
   - Missing, `null`, blank, or any unrecognized value → ignore and continue.
3. Effective user/project Codex configuration (`config_analytics_enabled`, resolved from `~/.codex/config.toml`, active profile, and project `.codex/config.toml` layers):
   - `false` → `{ cli_override: null, effective_source: "config", analytics_disabled: true }`
   - `true` → `{ cli_override: null, effective_source: "config", analytics_disabled: false }`
4. Default (no explicit setting): return `{ cli_override: null, effective_source: "native_default", analytics_disabled: false }`.

For example: `PDD_CODEX_ANALYTICS=false` with no CLI override returns `cli_override: "analytics.enabled=false"`, `effective_source: "env"`, and `analytics_disabled: true` (suppressing all `7` per-run `/codex/analytics-events/events` POSTs natively inside `codex`); passing `-c analytics.enabled=true` alongside `PDD_CODEX_ANALYTICS=0` returns `cli_override: null`, `effective_source: "cli"`, and `analytics_disabled: false`.

## Running Codex, fail-open, and bounded failover

### `run_pdd_codex`

**Orchestrates argument parsing, leasing, startup seat visibility, loopback catalog caching, explicit analytics pass-through, gateway routing, heartbeat, non-interactive `exec` failover, and guaranteed cleanup even on `SIGINT`, `SIGTERM`, or `SIGHUP`.**

After acquiring a lease, if the server returned `preferred_unavailable_fallback` (`{ label, reason }`), it writes a redacted one-line rotation notice to `stderr`; if the lease uses `paid_credits` (`billing_mode` or `funding.tier`), it writes a redacted one-line extra-credits notice to `stderr`; and it calls `resolveCodexSeatNotice` and writes its redacted single line to `stderr` when `shouldPrint` is `true`. It consults `resolve_codex_launch_policy` so owner solo launches (`is_owner` true and `auto_rotate` false) enable `features.apps=true` while shared or auto-rotating seats keep `features.apps=false`, keeps `shell_snapshot=true`, preserves user `OPENAI_API_KEY` in subshells (excluding only PDD and gateway secrets via `shell_environment_policy`), sets `CODEX_REFRESH_TOKEN_URL_OVERRIDE` to the lease refresh endpoint so live TUIs self-heal on `401`, keeps SQLite files un-symlinked with lock siblings and `config.toml` comments preserved, suppresses seat notices on `plugin`, `remote-control`, `exec`, `review`, `mcp`, and `--json`, preserves TTY colors during `exec`/`review` failover capture, strips `PDD_*` from the child environment, sets `CODEX_HOME=<runtimeDir>`, passes the revocable `pddg_*` grant via `CODEX_CONNECTORS_TOKEN`, writes back newly created top-level files and normalizes saved runtime paths back to `~/.codex` on exit, and runs a jittered background heartbeat bound to the holder's own `lease_id`.

For leased launches when `PDD_CODEX_CATALOG_CACHE` is not `0`, `false`, or `off`:

- Bind an ephemeral loopback-only proxy on `127.0.0.1:0` with a random per-session path prefix (`/__pdd_cx/<nonce>`), register `<nonce>` with `secret-redaction`, route `chatgpt_base_url`, `openai_base_url`, `model_providers.pdd_pool.base_url`, and `model_providers.pdd_codex_gateway.base_url` through it (keeping redirects disabled and honoring upstream `HTTPS_PROXY`/`NO_PROXY`), and ensure `127.0.0.1` and `localhost` are present in both `NO_PROXY` and `no_proxy` in the child environment so ambient `HTTP_PROXY`/`ALL_PROXY` never intercepts loopback traffic or leaks the nonce or bearer grant. When the upstream gateway URL uses `https://`, terminate ephemeral per-session TLS (`https://127.0.0.1:<port>` with HTTP/1.1 ALPN so both HTTPS and `wss://` WebSocket upgrades work and `codex` workspace routing sees an `https://` origin) using a generated session CA + `127.0.0.1`/`localhost` leaf certificate, write a private `0600` PEM bundle (prepending any existing readable user `CODEX_CA_CERTIFICATE` or `SSL_CERT_FILE` PEM so custom enterprise CAs stay trusted alongside system roots), pass its path to `codex` via `CODEX_CA_CERTIFICATE` only (never modifying `SSL_CERT_FILE` or child shell tools), and delete the temporary PEM on proxy shutdown; when the upstream URL uses `http://` (local test fixtures), bind plain HTTP with no CA override. If binding `127.0.0.1:0` or initializing loopback TLS fails or caching is disabled, pass the direct upstream gateway URLs straight to `codex`. Never persist loopback URLs, nonces, or temporary CA paths into `~/.codex/config.toml` or logs.
- Bind each proxy instance to its launch `lease_id`, `account_id`, `plan_type`, `owner_solo_mode`, and `grant_token` (requiring exact `Host: 127.0.0.1:<port>`, no browser `Origin` header, and constant-time nonce + grant verification via `Authorization: Bearer` or legacy `x-pdd-gateway-grant`). Only accept a refreshed `pddg_` grant from `0600` runtime `auth.json` when `<runtime>/lease.json` still has the exact same `lease_id` and `account_id` (refusing symlinks); if `lease.json` rotated to another `lease_id` or `account_id`, immediately disable caching (`lease_valid: false`, pure passthrough) for that proxy instance rather than mixing cache keys. When heartbeat `401`/`403`/`404` or upstream `401`/`403` invalidates the lease, purge the account's cache and set `lease_valid: false` while continuing to accept the legitimate child's original session nonce and grant in passthrough mode so upstream `401` still reaches `codex` for native `401` self-heal refresh and accurate `exec` classification.
- Allowlisted catalog and safe plugin `GET` requests follow `plan_codex_catalog_request` and `apply_codex_catalog_response`. Every other request — including `/responses` SSE streams, HTTP/1.1 `Upgrade: websocket` tunnels, and `/codex/analytics-events/events` — passes through transparently without buffering bodies or faking `200` replies, while still inspecting upstream HTTP response statuses (`401`/`403` → purge account cache and set `lease_valid: false`) and `X-Models-Etag` headers (including pre-`101` WebSocket upgrade replies) through `apply_codex_catalog_response`.
- Call `resolve_codex_analytics_flag` and prepend `-c <cli_override>` before forwarded user `codex_args` (in both interactive and `exec`/`review` launches) only when `cli_override` is non-null.
- Shut down the loopback proxy on exit or signal, and re-bind a fresh proxy to the new seat on each `exec`/`review` failover retry. Shared-lease invalidation (on `pdd codex logout`, heartbeat `401`/`403`/`404`, `exec` failover eviction, and account changes that clear the shared Codex lease) purges `<stateDir>/codex-cache/` entries for that account (or all entries on `pdd codex logout` when `lease.json` is absent). Remote revocation on another machine while a live local shared lease is still active can serve locally cached catalog metadata only until the `300`-second/`120`-second TTL expires, heartbeat fails, or any upstream call returns `401`/`403`.

The heartbeat stops without touching a newer replacement lease if `lease.json` changes or disappears; on HTTP `401`, `403`, or `404` for its own `lease_id`, it unlinks `lease.json` (and clears `auth.json` and stops the runtime app-server daemon for a shared session only when no other live sibling remains) and stops without minting an unowned replacement lease. For pinned sessions, HTTP `401`, `403`, or `404` unlinks only the pinned `lease.json` metadata file without touching `auth.json`. `~/.codex/auth.json` is never modified.

- Auto fail-open: when `PDD_CODEX_AUTO_FAIL_OPEN=1` is set and no `--account` pin was requested, strip all `PDD_*` variables and fall back to stock `codex` only on transient or unavailable lease errors (network, timeout, `all_cooling`, `not_enrolled`, `offline`, `5xx`), never on security, validation, or reauth errors (`symlink_refused`, `unsafe_runtime_dir`, `invalid_lease`, `reauth_required`).
- Non-interactive `exec` or `e` failover: stream stdout and stderr live, and classify non-zero seat failures in exact priority order:

| # | Failure class | Action when unpinned and zero user output was emitted |
|---|---|---|
| 1 | `workspace_out_of_credits` | Evict dead cached lease, report usage, retry fresh lease |
| 2 | `shared_account_inactive` | Evict dead cached lease, retry fresh lease |
| 3 | `workspace_routing_failed` | Evict dead cached lease, retry fresh lease |
| 4 | `quota_exhausted` | Evict dead cached lease, report usage, retry fresh lease |
| 5 | `auth_failure` | Evict dead cached lease, retry fresh lease |

When unpinned with zero user output produced, retry up to `3` fresh leases using `skip_account_ids` and replaying piped non-TTY stdin up to `4 MiB`. When pinned, once any user output has been emitted, or after retries run out, write one redacted `pdd-codex: [<code>] <message>` line to `stderr`.

Whenever the spawned `codex` process runs and exits non-zero (with no spawn error and no interrupting signal), if `resolve_wrapper_flag_hint` returns a hint for `"codex"`, write that single line to `stderr` (`Hint: put <flag> right after pdd codex, before codex flags.`). Never print the hint when `codex` exits `0`, fails to spawn, is interrupted by a signal, or when the wrapper flag was leading or after `--`.

For example: if an unpinned `pdd codex exec` receives `quota_exhausted` before printing any output, it evicts that seat, retries with a second seat replaying the `2 KiB` piped prompt, and succeeds without user intervention.

It says no when:

- stock `codex` is not found on `PATH` (`ENOENT`) → `codex_not_found` (exit `127`)
- wrapper arguments fail validation → `invalid_args` (exit `2`)

## Reopen a Codex conversation in Herdr

**A Codex pane started through PDD offers Herdr the command to resume its conversation through PDD.** With a Herdr pane environment, an explicit `resume` with an ID supplies the conversation at launch. A new or changed conversation supplies its ID through a `SessionStart` hook scoped to the runtime Codex configuration. Codex applies its normal hook trust rules. Preserve personal hook files and entries. The report uses the [Herdr resume socket](herdr-resume-socket.prompt.md#a-pane-is-ready-to-restore).

Before starting Codex, including for `pdd codex resume --all`, check the shared history index and recover rows that still point through vanished temporary homes. After Codex exits normally or after a handled termination signal, stop any pane app-server and check history again before disposing of the temporary home. A failed or skipped repair does not block the Codex command. Keep an orphaned pane when any database could not be checked or updated, or when an index still points into it. Record the launcher PID, Codex child PID, injected hook group, and selected SQLite home in private pane bookkeeping. Keep panes whose launcher or Codex child may still be running. Honor a termination signal received during the history check before starting Codex. On writeback remove only the approval for the injected Herdr hook. Follow [Codex rollout path repair](codex-rollout-repair.prompt.md#repair_codex_rollout_paths) for the index and cleanup rules.
