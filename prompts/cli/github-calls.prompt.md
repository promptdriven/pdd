# GitHub calls: count, budget and conditional reads

Count every `gh` CLI call that `pdd` runs in a per-repository local ledger, compute hourly rate-limit budgets and status summaries, and cache ETags for conditional reads. Keep Autopilot coordinators from exhausting a user's shared 5,000-calls/hour GitHub REST quota while making zero GitHub calls or credential additions directly.

## Dependencies

None. Uses Node built-ins (`node:crypto`, `node:fs`, `node:path`) and injected `fs` (`node:fs`) and `now` (`Date.now`, milliseconds) ports.

## Domain decisions

### Call parsing and classification

- Count only `gh` calls executed by `pdd`; coordinator and worker chats' own `gh` calls are never counted.
- `githubCall(args)` inspects only the argument list. For `gh api`, the endpoint is the first token that is neither an option nor the value of a value-taking option (`-X`, `--method`, `-H`, `--header`, `-f`, `--raw-field`, `-F`, `--field`, `--input`, `-q`, `--jq`, `-t`, `--template`, `--hostname`, `--cache`, `-p`, `--preview`).
- Method is uppercased `--method`; without it, `POST` when any field or `--input` is passed (matching `gh`), else `GET`. `api` is `'graphql'` for endpoint `graphql`, else `'rest'`. `conditional` is `true` when an `If-None-Match:` header is sent.
- For `gh` built-in subcommands (`pr`, `issue`, `repo`, `auth`), `api` is `'graphql'`, `method` is `null`, and `endpoint` is empty.
- `githubPurpose(args)` returns the first matching purpose below; a caller-named purpose inside `GITHUB_PURPOSES` (`['dependencies', 'claims', 'issues', 'pulls', 'writes', 'setup', 'other']`, in status order) overrides this table.

| Call | Purpose |
|---|---|
| `gh auth …`, `gh repo …` | `setup` |
| `gh pr view/checks/list/status/diff` (other `gh pr` commands: `writes`) | `pulls` |
| `gh issue view/list/status` (other `gh issue` commands: `writes`) | `issues` |
| Another `gh` command, or `gh api graphql` | `other` |
| `gh api` with a method other than `GET` | `writes` |
| Path with `/dependencies/`, `/sub_issues`, or ending in `/timeline` | `dependencies` |
| `…/issues/comments/N` (claim comment and heartbeat) | `claims` |
| `…/pulls…`, check runs, check suites, commit status | `pulls` |
| `…/issues…`, `…/collaborators…` | `issues` |
| `user`, `rate_limit`, `repos/O/R`, contents, labels, git refs | `setup` |
| Any other path | `other` |

- `githubRepository(args)` returns the first lowercase `owner/name` found from: `repos/OWNER/NAME` prefix of the endpoint, `--repo`/`-R` value, `https://github.com/OWNER/NAME/pull/N` or `/issues/N` argument, or the argument after `gh repo view`; otherwise `null`.
- `githubReply(text)` parses a `gh api --include` reply starting with an HTTP status line (case-insensitive header names), returning `null` if none. Because `gh` exits 1 on 304 and prints headers, callers parse failed-command output too.
  - `rate` is `null` without `x-ratelimit-remaining`, else `{ resource, remaining, limit, resetAt }` (`resource` is `x-ratelimit-resource`, defaulting to `'core'`; `resetAt` is `x-ratelimit-reset` in ms; `limit` and `resetAt` are omitted when absent).
- `githubListArgs(pick = '.')` returns `['--paginate', '--jq', '.[] | PICK | tojson']` (every page, one item per line, avoiding `--slurp` because `gh` before 2.48 lacks it and Ubuntu ships 2.45). `githubListItems(stdout)` parses each nonblank line as JSON, flattening any line that is a JSON array and throwing on invalid JSON.

### Ledger

- Store each repository ledger at `ROOT/github/H.jsonl`, where `H` is the first 20 hex characters of the SHA-256 of lowercase `owner/name` (folder mode `0700`, file mode `0600`).
- `githubStateRoot(env, stateRoot)` returns `stateRoot` when supplied; otherwise resolves the first defined base from `PDD_STATE_DIR`, `join(XDG_STATE_HOME, 'pdd')`, or `join(HOME, '.local', 'state', 'pdd')`, joined with `autopilot`.

| Ledger entry field | Meaning |
|---|---|
| `at` | Call end time in milliseconds |
| `repo` | Lowercase `owner/name` |
| `api` | `'rest'` or `'graphql'` |
| `purpose` | One of `GITHUB_PURPOSES` |
| `status` | HTTP status of reply, else `HTTP NNN` from `gh` error text, else `null` |
| `conditional` | `true` only for a conditional request |
| `resource`, `remaining`, `limit`, `resetAt` | Present when reply carried rate-limit headers |

- `record(entry)` appends one JSON line; `read()` skips torn or invalid lines; `compact(now)` rewrites with only entries from the last 2 hours via temp file and rename whenever an older entry exists. Measurement is best-effort: write/compact errors never alter or fail a call, and concurrent appends during `compact` can be lost.
- `countGithubCalls(exec, { ledger, purpose, now })` wraps `(file, args, options)`: for `gh`, strips `options.purpose` and `options.repository`, invokes `exec`, records one entry using named purpose (else `purpose`, else `githubPurpose`), and returns or rethrows unchanged.
  - `ledger` accepts an object, a `(args, repository)` resolver, or `null` (records nothing); non-`gh` programs run unchanged without those two options.
- `nativeGithubCounter` resolves the ledger from `githubRepository(args)`, else valid `options.repository` (GraphQL omits repo from argv), under `githubStateRoot` so worktrees share it.
  - Appends only when the ledger file already exists (created by the launcher's first call), so calls without a repo or existing ledger (including fake `gh` in tests) record nothing.

### Usage

- `githubUsage(entries, now)` summarizes entries in `(now - 1 hour, now]` into `{ calls, rest, graphql, counted, conditional, notModified, byPurpose, rate }`.
- `counted` counts REST calls excluding `304` replies (which do not consume quota). `notModified` counts `304` replies to conditional requests.
- `rate` keeps, per resource, the newest `{ remaining, limit, resetAt, at }` among all supplied entries whose `resetAt > now`, omitting expired observations.

### Budget

```mermaid
flowchart TD
  A["Evaluate machine usage and rate limits"] --> B{"Core or GraphQL below floor?"}
  B -->|Yes| R["Reserve state: safety reads and heartbeats only"]
  B -->|No| C{"Counted calls reached share limit?"}
  C -->|Yes| L["Low state: defer non-essential dependency resyncs"]
  C -->|No| N["Normal state: run all scheduled work"]
```

- `githubBudgetSettings(value)` parses `autopilot.github` in `pdd.json`: `share` (integer `1..100`, default `GITHUB_SHARE = 30`) and `floor` (integer `>= 0`, default `GITHUB_FLOOR = 1000`); missing or invalid values take defaults.
- `githubBudget({ usage, share, floor })` operates on machine-wide ledger usage: `allowed = floor(limit * share / 100)` using newest `core` limit else `5000`, and `used = usage.counted`. Returns `{ state, allowed, used, share, floor }`, plus `{ resource, remaining, resetAt }` for `'reserve'`.

| State | Condition | Tick and CLI effect |
|---|---|---|
| `reserve` | Newest `core` or `graphql` remaining `< floor` (checking `core` first) | Tick stops all GitHub calls until `resetAt` except safety reads and live claim heartbeats; floor guard also stops non-safety tick reads and Autopilot native dependency reads (`pdd dependencies prepare`, `complete`, direct snapshots, automatic start) |
| `low` | Otherwise, `used >= allowed` | Tick defers non-essential dependency re-syncs while continuing all other reads, writes, and heartbeats |
| `normal` | Otherwise | Works as usual |

- Safety reads and writes continue under `reserve`. Other `pdd` commands are counted without waiting for the floor. Coordinator and worker chats never wait for the budget and their own `gh` calls are uncounted.
- `githubStatusLine({ usage, machine, budget })` (`machine` defaults to `usage`, `budget` optional) returns one line:
  `GitHub calls in the last hour: N (P1 C1, P2 C2); H of K conditional reads were 304 (X%); REST limit R of L left until HH:MMZ; budget S: Autopilot on this machine used U of A (Y%).`
- Status line variations:
  - In `reserve`, `S` is `reserve (M REST calls left, below the floor of F)` (or `GraphQL points` for `graphql`); `U` and `A` are machine counted and allowed calls.
  - Purposes follow `GITHUB_PURPOSES` order (nonzero only; omit parens when 0 calls); use `no conditional reads` when 0 conditional reads; use `REST limit not seen in the last hour` without valid `core` rate; omit ` of L` without limit; omit budget part without `budget`; round `X`.

### ETag cache

- `githubEtagCache({ root, repository, fs, now })` persists `ROOT/github/H.etags.json` (same `H`), mapping endpoint to `{ etag, body, next, at }` (`at` updated on `get` or `set`). `get` returns a saved entry with string `etag` and `body`, else `undefined`; `set` stores entries with nonempty `etag`.
- Shared by the tick and `pdd` commands for one repository. `save()` reads the current file, overlays entries touched by this cache, keeps entries used within 24 hours newest-first (capped at 5,000 entries and 32 MiB of bodies), and writes via temp file and rename with mode `0600`.
- A cache that neither got nor set any entry leaves the file untouched. Read or write errors fall back to an empty cache or lost save, costing only counted reads.

### Floor guard

- `githubFloorGuard({ floor, entries, now })` initializes from the newest valid rate per resource in `entries` (matching `githubUsage`) and updates via `observe(reply)` from `reply.rate` (replies without rate headers change nothing).
- `blocked(resource)` (default `'core'`) returns `true` while that resource's newest remaining `< floor` and its reset is not past, latching `stopped` to `true`.
- Callers check `blocked('core')` before non-safety REST reads and both `blocked('core')` and `blocked('graphql')` before non-safety GraphQL reads.
  - Safety reads (claim checks, heartbeats, trust/permission reads, pre-write reads, post-write readbacks) and writes never query it; rate-limit replies (`403`/`429` with 0 remaining) halt subsequent reads immediately.

### Full last page

- GitHub ETags hash only the response body and `304` omits `Link`, so a full ascending list page (comments, history, reviews) that grows past one page would otherwise return `304` with stale "no next page" and silently drop later pages.
- `githubFullLastPage(endpoint, items, next)` returns `true` when `items` is a list, `next` is empty, and `items` has at least `P` entries (`P` = endpoint query `per_page` capped at `100`, else `30`). Callers omit saved ETags for full last pages; pages with a next link or fewer than `P` items stay conditional.

### Per-run cost attribution

- `nativeGithubCounter` also accepts `costRun(options)` and `costRecord(runDir, entry)` ports. After each `gh` call, resolve the run from `options` (production: exact run worktree in `options.cwd` via Git common dir).
- Default lookup memoizes `git rev-parse --path-format=absolute --git-common-dir` per resolved `options.cwd` per counter instance (wrapping `exec` via `Promise.resolve().then(...)` for synchronous test doubles; never caching missing/non-string `cwd`, dirs lacking `.git`, or failed/non-zero/empty `git` replies).
- Cache resolved `cwd -> runDir`: non-null `runDir` matches stay cached; `null` records the `runs/` stat stamp (plus numeric run subdirs missing `status.json`) and re-scans `runs/` with zero extra `git rev-parse` calls when `runs/` changes or a previously missing `status.json` appears. Injected `costRun` runs directly unchanged.
- Append the numeric call through `recordCostGithub` even for normal runs without an Autopilot ledger. Preserve original call result or error if attribution fails, and never allocate a repository-wide call to overlapping issues.

## Operations

Module: `src/github-calls.mjs`

| Export | Input | Output | Errors |
|---|---|---|---|
| `GITHUB_PURPOSES` | Constant | `['dependencies','claims','issues','pulls','writes','setup','other']` | None |
| `GITHUB_SHARE`, `GITHUB_FLOOR` | Constants | `30`, `1000` | None |
| `githubCall` | `args` (`string[]`) | `{ api, method, endpoint, conditional }` | None |
| `githubPurpose` | `args` (`string[]`) | Purpose string | None |
| `githubRepository` | `args` (`string[]`) | Lowercase `owner/name` or `null` | None |
| `githubReply` | `text` (string) | `{ status, etag, link, rate, body }` or `null` | None |
| `githubEntry` | `args`, `outcome`, `purpose`, `at` | Ledger entry object | None |
| `githubStateRoot` | `env`, `stateRoot?` | Autopilot state root path | None |
| `githubLedger` | `{ root, repository, fs? }` | `{ file, repository, record(entry), read(), compact(now) }` | None |
| `githubMachineEntries` | `{ root, fs? }` | Ledger entries across all files under `root` | None |
| `countGithubCalls` | `exec`, `{ ledger, purpose?, now? }` | Counting `exec` wrapper | Rethrows `exec` error |
| `nativeGithubCounter` | `exec`, `{ env?, stateRoot?, purpose?, fs?, now?, costRun?, costRecord? }` | Counting `exec` wrapper with optional cost attribution | Rethrows `exec` error |
| `githubUsage` | `entries`, `now` | `{ calls, rest, graphql, counted, conditional, notModified, byPurpose, rate }` | None |
| `githubBudgetSettings` | `value` | `{ share, floor }` | None |
| `githubBudget` | `{ usage, share, floor }` | `{ state, allowed, used, share, floor, resource?, remaining?, resetAt? }` | None |
| `githubStatusLine` | `{ usage, machine?, budget? }` | Formatted single-line summary | None |
| `githubEtagCache` | `{ root, repository, fs?, now? }` | `{ file, get(endpoint), set(endpoint, entry), save() }` | None |
| `githubFloorGuard` | `{ floor, entries, now }` | `{ floor, observe(reply), blocked(resource?), stopped }` | None |
| `githubFullLastPage` | `endpoint`, `items`, `next` | `boolean` | None |
| `githubListArgs` | `pick = '.'` | `['--paginate', '--jq', '.[] \| PICK \| tojson']` | None |
| `githubListItems` | `stdout` (string) | Parsed JSON item array | Throws on invalid JSON |

## Caller navigation

Autopilot (`src/autopilot/`) counts its GitHub calls, and the [dependency GitHub reader](issue-dependencies-github.prompt.md#conditional-reads) uses the ETag cache, the full-last-page rule, and the floor guard.
