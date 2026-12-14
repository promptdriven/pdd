# GitHub calls: count, budget, and conditional reads

Counts every `gh` call made by `pdd`, keeps per-repository local call ledgers and ETag caches, computes hourly rate-limit budgets, guards the reserve floor, and records per-run GitHub call costs.

Unbounded `gh` polling drains a developer's GitHub API quota and locks out normal Git work across the machine. Counting every call, reusing ETags safely, and pausing non-safety reads below the reserve floor keeps automation polite and leaves room for critical checks.

**In short**
- Starts when `pdd` wraps a `gh` command, reads local call ledgers, checks hourly GitHub rate-limit budgets, or caches conditional ETag replies.
- Limits: default 30% hourly budget share, 1,000-call reserve floor, 2-hour ledger compaction, 24-hour ETag TTL capped at 5,000 entries and 32 MiB of bodies.
- When it says no: `github_floor_guard` pauses non-safety reads below the floor until `reset_at` while letting safety reads and writes continue; bad JSON in `github_list_items` returns `invalid_json`.

![Inputs, outputs and dependencies of cli/github-calls](../../.pdd/cards/cli/github-calls.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `github_call` | `args` | `{ api, method, endpoint, conditional }` | — | — |
| `github_purpose` | `args` | `string` | — | `github_call` |
| `github_repository` | `args` | `string \| null` | — | `github_call` |
| `github_reply` | `text` | `{ status, etag, link, rate, body } \| null` | — | — |
| `github_entry` | `args`, `outcome`, `purpose`, `at` | `{ at, api, method, endpoint, purpose, repository?, status?, conditional, rate? }` | — | `github_call`, `github_purpose`, `github_repository`, `github_reply` |
| `github_state_root` | `env`, `state_root` | `string` | — | — |
| `github_ledger` | `root`, `repository` | `{ file, repository, record, read, compact }` | — | `fs.read_file`, `fs.write_atomic` |
| `github_machine_entries` | `root` | `object[]` | — | `fs.read_dir`, `fs.read_file` |
| `count_github_calls` | `exec`, `options` | `ExecFn` | — | `github_entry`, `github_ledger` |
| `native_github_counter` | `exec`, `options` | `ExecFn` | — | `count_github_calls`, `git.common_dir`, `cost.record_github` |
| `github_usage` | `entries`, `now` | `{ calls, rest, graphql, counted, conditional, not_modified, by_purpose, rate }` | — | — |
| `github_budget_settings` | `value` | `{ share, floor }` | — | — |
| `github_budget` | `usage`, `share`, `floor` | `{ state, allowed, used, share, floor, resource?, remaining?, reset_at? }` | — | — |
| `github_status_line` | `usage`, `machine`, `budget` | `string` | — | — |
| `github_etag_cache` | `root`, `repository`, `now` | `{ file, get, set, save }` | — | `fs.read_file`, `fs.write_atomic` |
| `github_floor_guard` | `floor`, `entries`, `now` | `{ floor, observe, blocked, stopped }` | — | `github_usage` |
| `github_full_last_page` | `endpoint`, `items`, `next` | `boolean` | — | — |
| `github_list_args` | `pick` | `string[]` | — | — |
| `github_list_items` | `stdout` | `object[]` | `invalid_json` | — |

## External ports

- `fs.read_file`
- `fs.read_dir`
- `fs.write_atomic`
- `git.common_dir`
- `cost.record_github`
- `clock.now`

## Dependencies

- [CliConfig](../../contracts/cli.md#cliconfig)
- [CliOutput](../../contracts/cli.md#clioutput)

</details>

## One tracked GitHub read from start to end

At 15:00 Dev's machine runs `gh api repos/acme/shop/pulls -H "If-None-Match: W/\"abc\""` through the counter wrapper. `github_call` classifies it as a conditional REST `GET`, `github_purpose` tags it as `pulls`, and `github_repository` extracts `acme/shop`. GitHub answers HTTP `304` with `4200` of `5000` calls remaining, so `github_usage` does not charge it to `counted`. The entry is saved to the `0600` repository ledger, and `github_budget` reports `state: "normal"` with `used` well under the 1,500-call hourly share.

## Classifying calls and replies

Purpose categories always appear in this fixed status order: `dependencies`, `claims`, `issues`, `pulls`, `writes`, `setup`, `other`. **No classification operation adds credentials or makes a network call.**

### `github_call`

Parses only the `gh` argument list and returns `{ api, method, endpoint, conditional }`. **For `gh api`, `endpoint` is the first non-option word not consumed by a value-taking flag, and `method` defaults to `POST` when a field or `--input` is given, else `GET`.**

Value-taking `gh api` flags are `-X`, `--method`, `-H`, `--header`, `-f`, `--raw-field`, `-F`, `--field`, `--input`, `-q`, `--jq`, `-t`, `--template`, `--hostname`, `--cache`, `-p`, and `--preview`. `api` is `graphql` when the endpoint is `graphql`, else `rest`, and `conditional` is `true` when an `If-None-Match:` header is present. High-level `gh` subcommands (`pr`, `issue`, `repo`, `auth`) return `api: "graphql"`, `method: null`, and an empty `endpoint`.

For example: `["api", "-H", "If-None-Match: \"v1\"", "repos/acme/shop/issues"]` returns `api: "rest"`, `method: "GET"`, `endpoint: "repos/acme/shop/issues"`, and `conditional: true`.

### `github_purpose`

Maps a `gh` argument list to one of the seven purpose names. **A valid caller-supplied purpose always overrides the built-in matching table.**

Read these rules from top to bottom; the first match wins:

1. `auth` or `repo` subcommand → `setup`
2. `pr view`, `checks`, `list`, `status`, or `diff` → `pulls` (any other `pr` subcommand → `writes`)
3. `issue view`, `list`, or `status` → `issues` (any other `issue` subcommand → `writes`)
4. Other high-level subcommands or `graphql` → `other`
5. Non-`GET` `gh api` call → `writes`
6. Endpoint containing `/dependencies/`, `/sub_issues`, or ending in `/timeline` → `dependencies`
7. Endpoint matching `.../issues/comments/N` → `claims`
8. Endpoint matching `.../pulls...`, check runs, check suites, or commit status → `pulls`
9. Endpoint matching `.../issues...` or `.../collaborators...` → `issues`
10. Endpoint matching `user`, `rate_limit`, `repos/O/R`, contents, labels, or git refs → `setup`
11. Anything else → `other`

For example: `gh api repos/acme/shop/issues/comments/42` hits rule 7 before rule 9 and classifies as `claims`.

### `github_repository`

Extracts the first lowercase `owner/name` repository from the `gh` argument list, or returns `null`. **It inspects `repos/OWNER/NAME`, `--repo` or `-R`, GitHub `/pull/N` or `/issues/N` URLs, and `gh repo view <name>` in order.**

For example: `["pr", "view", "https://github.com/Acme/Shop/pull/12"]` returns `"acme/shop"`.

### `github_reply`

Parses text starting with an HTTP status line (case-insensitive headers) into `{ status, etag, link, rate, body }`, or `null` when no HTTP status line is present. **Callers also parse replies from failed commands because `gh` exits `1` on HTTP `304`.**

When `x-ratelimit-remaining` is present, `rate` captures `resource` (default `core`), `remaining`, optional `limit`, and `reset_at` in epoch milliseconds.

For example: a `304 Not Modified` reply with `X-RateLimit-Remaining: 4200` and `X-RateLimit-Limit: 5000` still returns `status: 304` and `rate.remaining: 4200`.

### `github_entry`

Builds one complete call ledger record from `args`, `outcome`, optional `purpose`, and timestamp `at` by combining `github_call`, `github_purpose`, `github_repository`, and `github_reply`. **Every recorded call carries its classified purpose, repository, status, conditional flag, and parsed rate snapshot.**

## Local ledgers and call wrappers

### `github_state_root`

Resolves the ledger state root from explicit `state_root`, else `PDD_STATE_DIR`, else `XDG_STATE_HOME/pdd`, else `HOME/.local/state/pdd`, with `/autopilot` appended when derived from env. **An explicit `state_root` argument always wins over environment variables.**

### `github_ledger`

Opens one per-repository JSONL ledger at `<root>/github/<20-hex-sha256(owner/name)>.jsonl` (`0700` directory, `0600` file) with `record`, `read`, and `compact` helpers. **Ledger writes are best-effort and never alter or fail the wrapped `gh` call.**

`read` skips torn or invalid lines cleanly. `compact(now)` atomically rewrites the ledger keeping entries from the last `2` hours whenever older entries exist.

For example: a ledger has 12 entries from 3 hours ago and 4 entries from 20 minutes ago. `compact(now)` rewrites the file atomically to keep only the 4 recent entries.

### `github_machine_entries`

Reads all repository ledgers under `<root>/github/` across the whole machine so machine-wide budgets see every repository's calls. **Unreadable or torn ledger files are skipped cleanly rather than crashing budget checks.**

### `count_github_calls`

Wraps `exec` so every `gh` invocation records one ledger entry after completion. **It strips `purpose` and `repository` options before calling `exec` and returns or rethrows `exec`'s exact outcome unchanged.**

### `native_github_counter`

Wraps native `gh` calls for both ledger recording and per-run cost attribution without polluting production ledgers during tests. **It appends to a repository ledger only when that ledger file already exists, so test doubles on `PATH` never create real ledgers.**

It also finds the active run worktree using memoized `git rev-parse --path-format=absolute --git-common-dir` per `cwd` (re-scanning `runs/` when directory metadata or a missing `status.json` changes without extra `git` calls) and records per-run call counts even without an existing ledger, never attributing repository-wide calls to overlapping issues.

## Hourly usage, budgets, and reserve floor

### `github_usage`

Summarizes ledger entries in the last hour `(now - 1h, now]` into `{ calls, rest, graphql, counted, conditional, not_modified, by_purpose, rate }`. **HTTP `304` conditional replies do not increment `counted`, and `rate` keeps only the newest observation per resource whose `reset_at` is still after `now`.**

For example: 10 REST calls ran in the last hour and 4 returned HTTP `304`. `rest` is `10`, `not_modified` is `4`, and `counted` is `6`.

### `github_budget_settings`

Validates `{ share, floor }` budget settings against defaults `GITHUB_SHARE = 30` and `GITHUB_FLOOR = 1000`. **`share` accepts integers `1` through `100`, and `floor` accepts integers `0` or greater; missing or invalid values fall back to the defaults.**

### `github_budget`

Evaluates machine-wide hourly usage against `share` and `floor`, where `allowed` is `floor(limit * share / 100)` using the newest `core` limit (default `5000`) and `used` is `usage.counted`. **Checking `core` before `graphql`, remaining quota below `floor` enters `reserve`, reaching `allowed` enters `low`, and anything healthier stays `normal`.**

Read these three states from top to bottom:

| # | Case | State | Operational effect |
|---|---|---|---|
| 1 | Newest valid `core` or `graphql` remaining is below `floor` (`core` checked first) | `reserve` | Pause non-safety GitHub calls until `reset_at`; keep safety reads and claim heartbeats active |
| 2 | `used` is at least `allowed` | `low` | Defer non-essential dependency re-syncs; keep normal work and heartbeats active |
| 3 | Otherwise | `normal` | Operate normally |

For example: `limit` is `5000`, `share` is `30`, `floor` is `1000`, `core.remaining` is `950`, and `used` is `100`. Case 1 hits first, so `state` is `"reserve"` even though `used` is below `allowed` (`1500`).

### `github_status_line`

Formats the single-line summary `GitHub calls in the last hour: N (...); H of K conditional reads were 304 (X%); REST limit R of L left until HH:MMZ; budget S: Autopilot on this machine used U of A (Y%).`. **Optional segments whose data is absent are omitted cleanly without awkward punctuation.**

### `github_floor_guard`

Tracks the newest valid rate per resource from initial entries and later `observe(reply)` calls so non-safety reads stop immediately when quota drops below `floor`. **`blocked(resource)` (default `core`) latches `stopped: true` while remaining quota is below `floor` before `reset_at`, while safety reads and writes never consult the guard.**

Non-safety REST reads check `core`; non-safety GraphQL reads check both `core` and `graphql`. Safety reads (claim checks, heartbeats, trust or permission reads, write preconditions, and post-write readbacks) and writes bypass the guard. Rate-limit errors (`403` or `429` with `0` remaining) immediately record remaining `0` so later non-safety reads stop right away.

For example: `floor` is `1000` and `observe` sees a `429` reply with `0` remaining until `16:00Z`. The next non-safety `blocked("core")` call returns `true` and sets `stopped: true`.

## ETag caching and pagination helpers

### `github_etag_cache`

Loads and saves `<root>/github/<H>.etags.json` mapping endpoints to `{ etag, body, next, at }`. **`save` merges with current on-disk entries, keeps only entries accessed in the last `24` hours newest-first up to `5000` entries and `32 MiB` of bodies via atomic `0600` rename, and never overwrites disk when nothing changed.**

Read and write errors fail open so cache trouble never stops a GitHub command.

### `github_full_last_page`

Checks whether a cached final page is full and therefore unsafe for conditional ETag reuse. **It returns `true` when `items` is a list with empty `next` and length at least `per_page` (clamped at `100`, default `30`), because HTTP `304` omits `Link` headers and would hide newly appended pages.**

For example: `endpoint` has `per_page=30`, `items` has `30` elements, and `next` is empty. `github_full_last_page` returns `true` so the caller omits `If-None-Match`.

### `github_list_args`

Emits `['--paginate', '--jq', '.[] | <pick> | tojson']` without `--slurp`. **Leaving out `--slurp` keeps paginated JSON listing compatible with `gh` 2.45 and newer.**

### `github_list_items`

Parses newline-delimited JSON objects from paginated `gh` `stdout`, flattening array lines into one list of objects. **Blank lines are skipped, and any invalid JSON line stops immediately instead of returning partial records.**

It says no when:

- any non-blank line in `stdout` is not valid JSON → `invalid_json`

For example: `stdout` contains `{"number":1}\nnot-json\n`. `github_list_items` says no with `invalid_json`.
