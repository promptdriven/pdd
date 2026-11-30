# Read and open the shared dependency graph

Read, refresh, format, and open the repository dependency graph using a replaceable local cache and the shared pure dependency model. Keep all paths strictly read-only with respect to GitHub, AI, and workflows while handling offline states and headless hosts honestly.

## Dependencies

- [Pure model](issue-dependencies.prompt.md): `projectIssueGraph`, owning all graph and readiness rules (`src/core/graph/dag.mjs`).
- [GitHub adapter](issue-dependencies-github.prompt.md): `readDependencySnapshot` and `createDependencyReadPorts` (default `snapshots.read`).
- [Viewer](issue-dependency-graph-view.prompt.md): `renderIssueGraph` for bundled rendering (`src/core/graph/view.mjs`); no read or mutation policy is delegated to the browser.
- Layer-0 `src/shared/github-repo.mjs`: `resolveRepository` for default local repository identity discovery.

## Domain decisions

### Read-only invariant and repository resolution

- No path—including background refresh—calls AI, intake, GitHub writes, setup, login, clone, or workflow start; no silent agent or model choice exists.
- Resolve the selected repository before cache lookup. Explicit `OWNER/REPO` works outside a checkout and binds every authority lookup to that repository.
- Omitted repository uses current checkout discovery; outside a checkout, return a finite instruction to name a repository or open a chat in one (never pick the first folder).
- Key caches by canonical repository identity so a cache from repository A never supplies repository B.

### Cache-first read and background refresh

```mermaid
flowchart TD
  A["Resolve canonical repository"] --> B{"Cached graph exists?"}
  B -->|Yes| C["Return cached graph and schedule refresh"]
  B -->|No| D["Return empty state and trigger refresh"]
  C --> E{"Refresh result"}
  D --> E
  E -->|Complete| F["Project and save cache atomically"]
  E -->|Partial or offline| G["Preserve cache or return ephemeral partial"]
  E -->|Failed or wrong repo| H["Preserve cache or return empty with error"]
```

- `cache.read({ repository })` returns JSON `{ graph, lastSync }` or `null`. A cached read returns immediately before network I/O and calls `refresh.schedule({ cwd, repository })` (an owned, requested loopback-view process or bounded read job, never an installed service).
- The cached first paint cannot know the outcome of a later refresh; preserve unknown facts as unknown. Background updates reach the open viewer without reopening it and preserve selection and viewport.
- `refreshIssueGraph` fetches a canonical snapshot via `snapshots.read`, projects it via `projectIssueGraph`, and atomically writes only a successful complete cache.
- Allowed `sync` values are `'refreshing'`, `'current'`, `'offline'`, and `'empty'`. No cache freshness label confers review authority; projection always follows the model.

| Refresh condition | Cache write | Returned state |
|---|---|---|
| Complete same-repository snapshot | Atomic write | Projected `graph`, `sync: 'current'`, updated `lastSync` |
| Partial or offline refresh with existing cache | Never write | Cached `graph` and `lastSync` unchanged (all nested fields intact), `sync: 'offline'`, separate optional body-free model-derived warnings |
| Initial read with no cache | Never write | `graph: null`, `sync: 'empty'`, shows `No saved graph` while refresh starts (never claims current empty readiness) |
| Completed refresh with no cache and projectable same-repo partial snapshot | Never write | Exact ephemeral projection, `sync: 'offline'`, empty `lastSync`, safe body-free model-derived warnings |
| Failed read, wrong repository, or unprojectable partial | Never write | `null`/empty (or unchanged cache) and any safe error |

- Expose offline status and body-free warnings separately from the saved graph in both the CLI report and ephemeral viewer refresh data/status announcement.

### Text CLI, local viewer, and headless handoff

- For the text command only (`open` false) with no saved graph, do not schedule a duplicate background refresh: await one existing refresh and print its result (same-repo incomplete prints ephemerally as offline with empty `lastSync` and safe warnings; failed/unprojectable prints the honest empty result).
  - Cached text reads remain immediate; `readIssueGraph` and viewer behavior are unchanged.
- `pdd graph` prints selected scope, capture/last successful sync, review/dependency/execution counts, and useful issue links. Say `no recorded open blocker` unless the model's full dependency handoff is current, and even then never promise account room or automatic start.
- `pdd graph --issue 42` prints direct blockers, relevant chain, plain reasons, evidence, and unknown facts. Selection stays in the root repository while cross-repo linked nodes retain full identities. All forms accept graph-only `--repo OWNER/REPO`, including outside a checkout.
- `pdd graph --open [--issue 42]` opens the bundled viewer on the local desktop, storing generated HTML/model in a user-private cache and using no CDN.
  - Its optional read-only loopback refresh server binds only `127.0.0.1`, validates `Host` and `Origin`, serves only bundled assets and the selected graph, and exposes no arbitrary files, command execution, credentials, or mutation endpoints. Closing the owned viewer ends the process (not a permanent service).
  - `viewer.open({ repository, issue, graphJson })` returns `{ opened, url }` (`opened` proves launcher invocation only, not viewing). Pass `null` unchanged in `graphJson` when uncached so the renderer shows its no-cache state; a failed opener reports prepared-but-not-opened with an actionable local URL/command.
- `host.read({})` checks headless operation before any opener call. On a headless VM, return summary and exact `handoff`: `pdd graph --open --repo OWNER/REPO` (plus `--issue N` when selected).
  - Never invoke a VM opener or claim it opened the laptop; label missing VM facts honestly (laptop reads canonical GitHub data, not unpublished VM-only facts). Add no SSH bridge, tunnel, remote daemon, or cloud receiver.
- Every nonempty message ends with one newline. `runIssueGraph` returns `exitCode: 0` for prepared read/handoff and nonzero for finite failure, alongside `message` and read facts.

## Operations

Module: `src/core/graph/cli.mjs` (compatibility facade `src/issue-dependency-graph.mjs`)

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `readIssueGraph` | `{ cwd?, repository?, issue? }`, `ports?` | `{ graph, sync, lastSync }` (`graph` is `null` when uncached) | `resolveRepository`, `projectIssueGraph` | Invalid scope error |
| `refreshIssueGraph` | `{ cwd?, repository? }`, `ports?` | `{ graph, sync, lastSync, warnings? }` | `resolveRepository`, `readDependencySnapshot`, `createDependencyReadPorts`, `projectIssueGraph` | Offline fallback |
| `runIssueGraph` | `{ cwd?, repository?, issue?, open? }`, `ports?` | `{ exitCode, message, graph, sync, lastSync, handoff?, opened?, url? }` | `readIssueGraph`, `refreshIssueGraph`, `renderIssueGraph` | Nonzero `exitCode` |
