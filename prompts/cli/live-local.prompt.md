# Local proof decisions

Decides when PDD can test with real local tools, connected test APIs, or human-approved real dependencies, and reports what each runtime part proved.

Sam can get fast feedback without giving her project access to her machine. A passing simulation, an expired receipt, or an unapproved dependency cannot stand in for an untested live requirement.

**In short**
- Starts on `pdd test` (real local proof by default when `pdd.json` declares local needs, or `--mock` for simulated-only runs), `pdd prove`, Move to Code Space, `pdd .` or `pdd doctor`.
- Limits local proof to verified isolation (`os`, native Windows, VM for `--sandbox vm` or untrusted repos, or `--agent-sandbox`), at most two live runs per machine, unbypassable proxy caps for `test-api`, server-signed skip mode that queues anything unapproved, and fresh human passkey/biometric approval for `--real <need>`.
- Missing proof exits `3` during live verification. Bad flags or malformed config exit `2`. An actual failed check exits `1`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/live-local](../../.pdd/cards/cli/live-local.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

Entry: `main({ argv, stdin? })`

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `main` | `{ argv, stdin?, project?, host?, simulation?, priorLive? }`, [Observations](../../contracts/live-local.md#observations) | `{ exit_code, stdout, stderr }`, [Local proof report](../../contracts/live-local.md#local-proof-report) | — | `approval.save`, `approvals.queue`, `human_auth.verify`, `sandbox.prepare`, `sandbox.run`, `sandbox.release` |

## External ports

- `approval.save`
- `approvals.queue`
- `human_auth.verify`
- `sandbox.prepare`
- `sandbox.run`
- `sandbox.release`

## Dependencies

- [Project declarations](../../contracts/live-local.md#project-declarations)
- [Observations](../../contracts/live-local.md#observations)
- [Local proof report](../../contracts/live-local.md#local-proof-report)
- [Connections and approvals](../../contracts/live-local.md#connections-and-approvals)
- [Proof integrity and mutation](../../contracts/live-local.md#proof-integrity-and-mutation)

</details>

## Sam gets her first local proof

Sam runs `pdd test my-app --mock` and the simulated check passes. PDD prints `Run pdd test for local proof.` because the app and worker still need live proof. Sam runs `pdd doctor` and sees that Git is installed and that her checkout needs approval. She runs `pdd test my-app` in her terminal and answers `yes`. Later she runs `pdd prove`, which reuses the approval and opens a new disposable sandbox. It gets passing evidence for the app and worker, releases the run, and prints `Proved` with exit `0`.

### `main`

**PDD gives fast simulated feedback first, fails closed on missing approvals or unsafe boundaries, and requires matching evidence from every required part before it counts a live clause as proved.**

```mermaid
flowchart TD
  A["Select checks"] --> B{"Live stage?"}
  B -- No --> C["Report simulation and freshness"]
  B -- Yes --> D{"Declarations and flags valid?"}
  D -- No --> E["Exit usage error"]
  D -- Yes --> F{"Approved and ready?"}
  F -- No --> G["Queue or report Not proved"]
  F -- Yes --> H{"Isolation safe?"}
  H -- No --> G
  H -- Yes --> I["Run local checks and release"]
```

## Which stage runs

- `pdd test --mock` (and `pdd test` when no selected Story maps to an active or synthesized `Live-local` clause and no malformed local declaration or explicit local-proof option applies) runs the fast simulated stage, starts no live resources and makes no calls to the sandbox. A passing simulated stage exits `0` with `Simulated`. It may show missing cells and still exit `0` when the selected simulation itself passed. If `host.proof_hashes` supplies `recorded` and `current` manifests, compare `engine`, `fixtures`, `os`, `prompt`, and `story` (plus recorded `selection` and `sandbox_policy`) offline: any mismatch treats `priorLive` as `stale` and records the sorted mismatched keys in `live_local.stale_hashes`; all matching treats `priorLive` as `current`. It attaches selection-aware simulated coverage and hints to both plain-text and `--json` outputs across `pdd test --mock` and direct mocked Try (`pdd <STORY|.> --mock`), showing `Run pdd test for local proof.` only when a selected live requirement has missing or stale proof. A current receipt, unrelated Story selection, or diagnostic run suppresses the hint and never promotes this run's simulated evidence.
- `pdd test [STORY...]` (without `--mock`), `pdd prove` (without `--mock`), the Move to Code Space gate, and `pdd <STORY|.>` (without `--mock`) run real sandboxed local execution by default whenever `pdd.json` declares `Live-local` `proof_clauses` matching the selected targets, declares automatic `needs` (`tool`, `spawn`, `test-api`, or fail-closed unrecognized kinds) with no explicit `proof_clauses` (synthesizing a default `live-local` `Live-local` clause covering those needs across declared `runtime_parts` or `["app"]`), or declares malformed local declarations, or whenever an explicit local-proof option (`--command-manifest`, `--allow-live-writes`, `--dangerously-skip-permissions`, `--real`, `--sandbox`, or `--agent-sandbox`) is passed. Projects with explicit `proof_clauses` containing zero `Live-local` clauses (such as `Simulated`-only clauses), projects with only manual `real` needs and no `proof_clauses`, plain projects with neither `needs` nor `proof_clauses`, or explicit Story targets mapping to no `Live-local` clause (without explicit local-proof flags) keep ordinary Story check behavior. `pdd test` layers local proof on top of the hosted Story check (never reporting `Proved` without checking the Story), extends the hosted Check JSON envelope with `live_local`, and saves eligible `prompt` verification records on a full passing run. `pdd .` resolves its interactive target (such as a root UI prompt when no Stories exist) before deciding automatic local proof; when approved and ready, `pdd .` runs the live stage, while unapproved or `--no-open` direct Try runs without explicit local-proof flags still open the ordinary Prompt Space session when it can otherwise run. On `pdd prove --mock`, validate active trusted live declarations first (`exit 2` on invalid declarations), then skip local sandboxed execution (zero sandbox calls); if explicit or synthesized default `Live-local` clauses are required, mark them `Not proved` and exit `3` (unless another check failed with `1`). An explicit live request (including `pdd prove` with `--sandbox`, `--real`, `--dangerously-skip-permissions`, or `--agent-sandbox`) with no mapped clauses or legacy checks reports `Not proved` and exits `3`. A selected live clause with no part mapping or matching evidence stays `Not proved`, even when other clauses pass. Projects without live requirements keep their existing ordinary command behavior. `--cache-clear` and `--fresh` behave identically for local proof. Diagnostic and report-reading routes (including `--single-request`, `--read`, `--files`, `--retry`, `--reconcile`, `--reconcile-stale`, `--explain-bindings`, `--request`, `--lf`, `--journeys`, `--screen`, `--affected`, `--step`, `--scenario-only`, `--jit`, and `--serve`) never start live operations automatically and reject explicit local-proof flags with exit `2`.
- PDD verifies project declarations and flags before any live call. Bad declarations, retired flags, or unsupported flag combinations exit `2` with zero sandbox, approval, or human-auth calls. This includes:
  - `--live-local` (retired: write `--live-local was removed. Real local execution is now the default when pdd.json declares local needs; pass --mock for simulated-only runs.
` to stderr and exit `2` with zero port calls),
  - `--mock` combined with any local-proof option (`--command-manifest`, `--allow-live-writes`, `--unsafe-no-sandbox`, `--dangerously-skip-permissions`, `--real`, `--sandbox`, `--agent-sandbox`, or `--check-mutations`) or alternate execution mode (`--jit`, `--target code`, `--target both`, `--blind-build`),
  - `--unsafe-no-sandbox` (forbidden in every mode, including skip mode and `--agent-sandbox`),
  - any `--sandbox` value other than `os` or `vm`,
  - `--sandbox os` when `host.trust` is `untrusted` (write `Untrusted repos require VM isolation; --sandbox os is forbidden.
` to stderr and exit `2` with zero port calls),
  - `--real <id>` naming an undeclared or non-`real`/non-unknown need,
  - malformed known needs: custom mounts, privileges, or unknown fields on `spawn`; separators on `tool.binary`; repo-supplied `must_match`, `key`, `token`, `secret`, `headers`, `approved`, or any unknown field on `test-api`; invalid `hosts`, non-positive `limits`, or blank `human` on `test-api`; or missing `target`, non-positive `limits`, or unknown fields such as `binary` on `real`.
- Any need with an unrecognized `kind` (neither `spawn`, `tool`, `test-api`, nor `real`, and carrying no forbidden security fields) is NOT auto-approved and NOT trusted: it fails closed like an unapproved `real` dependency until explicitly approved per run by a human (never by typing `y`).

## Approvals, skip mode, test APIs, and real needs

**Skip mode means "never ask", never "always say yes": every skip-mode run requires both `owner_approved: true` and `auto_approve_signed: true`, and anything unapproved skips cleanly as `Not proved` and queues in `pdd approvals` without hanging or running.**

- **Normal (non-skip) approval for `spawn` and `tool`**: Live proof needs `host.approved: true` (one-time repo approval), or full signed skip-mode authorization (`host.auto_approve: true`, `host.owner_approved: true`, AND `host.auto_approve_signed: true`). Missing approval flags default strictly to `false`. Repository content, `.env`, env vars, and prompts cannot grant approval. For an otherwise eligible selection with no approval, `pdd test` asks `Approve this repo for sandboxed local proof? [y/N]` on stderr followed by a newline only when `interactive: true`, `skip` is false, `--dangerously-skip-permissions` is not set, `auto_approve` is not true, and `host.repo` is supplied. Trim the terminal response and accept `y` or `yes`, ignoring case. Call `approval.save` exactly once with `{repo}` and wait for `ok: true` before calling `sandbox.prepare`. A later run with `approved: true` neither asks nor writes again. A decline, EOF, failed save, or unavailable prompt leaves the selection unapproved. Automatic gates, non-interactive runs, and skip-mode runs never prompt, read a reply, or save a new repo approval.
- **Skip mode (`--dangerously-skip-permissions`, `host.skip: true`, or `host.auto_approve: true` when `host.approved` is not `true`)**:
  - `--unsafe-no-sandbox` is always rejected with exit `2` and zero port calls.
  - Fail closed on owner or signature: EVERY need kind (`spawn` image or repo-local `program`, `tool`, `test-api`, and `real`) requires BOTH `host.owner_approved: true` AND `host.auto_approve_signed: true`. If either is `false` or omitted, do NOT run ANY need in skip mode — queue `{ kind: "owner", owner, repo, reason }` via `approvals.queue`, emit `Queued for approval. Run pdd approvals.
` on stderr, mark affected clauses `Not proved`, and exit `3` with `0` sandbox calls.
  - When BOTH `host.owner_approved: true` AND `host.auto_approve_signed: true`, skip mode runs automatically with zero prompts ONLY for:
    1. Ready catalog-pinned `spawn` (`image`) and repo-local `spawn` (`program`, which executes strictly inside the disposable sandbox) and ready `tool` needs, provided the spawn is NOT listed in `host.unpinned_spawns`.
    2. Connected `test-api` needs where `host.test_apis[id]` has `connected: true`, `repo_linked: true`, `server_signed: true`, non-optional positive `pdd_limits`, every declared host in `approved_hosts`, declared repo `limits` within `approved_limits` (both per-run and per-24h), and `used_24h < effective_per_24h`.
    3. Previously approved `real` needs where `host.real_needs[id].approved_grant` exists with `expired: false`, exact matching `target`, declared `limits.max_calls_per_run <= approved_grant.max_calls_per_run`, declared `limits.max_calls_per_24h` (when present) `<= approved_grant.max_calls_per_24h` (omitting `max_calls_per_24h` in `pdd.json` never bypasses `approved_grant.max_calls_per_24h`), and `used_24h < effective_real_24h` whenever a 24h cap applies.
  - When skip mode encounters an unapproved or omitted owner (`owner_approved` not `true`), an unsigned skip policy (`auto_approve_signed` not `true`), an unconnected / unlinked / unsigned `test-api` (`kind: "key"`), a new/unapproved `test-api` host (`kind: "host"`), a higher requested `test-api` cap than `approved_limits` (`kind: "higher_cap"`), a spawn listed in `host.unpinned_spawns` (`kind: "unpinned_image"`), an unapproved/mismatched/expired `real` need (`kind: "real"`), or an unrecognized need kind (`kind: "real"`):
    - Do NOT prompt, do NOT hang, and do NOT launch that need.
    - Call `approvals.queue` once per distinct unapproved item with `{ kind, need?, repo?, owner?, target?, host?, limits?, reason }` and record a summary in `live_local.queued_approvals`.
    - Emit `Queued for approval. Run pdd approvals.
` once on stderr for the run, record the exact clause reason in `live_local.reasons`, mark affected clauses `Not proved`, and exit `3` (unless another check failed with `1`).
- **`test-api` readiness and unbypassable caps**:
  - For any `test-api` need on a selected clause, check `host.test_apis[id]`. Require `connected: true`, `repo_linked: true`, `server_signed: true`, positive `approved_limits`, and non-optional positive built-in `pdd_limits` (`max_calls_per_run >= 1`, `max_calls_per_24h >= 1`). Any missing or false flag fails closed.
  - Compute `effective_per_run = min(repo.max_calls_per_run, approved.max_calls_per_run, profile?.max_calls_per_run, pdd.max_calls_per_run)` and `effective_per_24h = min(repo.max_calls_per_24h, approved.max_calls_per_24h, profile?.max_calls_per_24h, pdd.max_calls_per_24h)`.
  - Outside skip mode:
    - If `connected` is not `true`, `repo_linked` is not `true`, or `server_signed` is not `true`: emit `Local proof is not ready. Run pdd doctor, or pass --mock for simulated-only runs.
` on stderr, set `live_local.reasons[clause]` to `test-api need <id> is not connected. Run pdd connect <id>.`, mark affected clauses `Not proved`, and do not launch that need.
    - If a declared host is not in `approved_hosts`: emit `PDD blocked host <host>: host not in signed approval.
` on stderr, mark affected clauses `Not proved`, and do not launch that need.
    - If `pdd_limits` is missing/non-positive or declared `repo` limits exceed `approved_limits`: emit `PDD blocked test-api <id>: limits exceed signed approval.
` on stderr, mark affected clauses `Not proved`, and do not launch that need.
  - In ALL modes (both normal and skip mode): if `used_24h >= effective_per_24h`, emit `PDD blocked test-api <id>: 24h cap reached.
` on stderr, set `live_local.reasons[clause]` to `test-api need <id> reached its 24h cap.`, mark affected clauses `Not proved`, and do not launch that need (never queue a cap exhaustion as an approval request).
- **`real` needs, unrecognized needs, and `--real <need>`**:
  - Track `host.real_needs[id].used_24h` (default `0`). Whenever either the declared `limits.max_calls_per_24h` or an `approved_grant.max_calls_per_24h` is present, compute `effective_real_24h` as the lowest present 24h limit (omitting `max_calls_per_24h` in `pdd.json` never bypasses `approved_grant.max_calls_per_24h`). If `used_24h >= effective_real_24h`, emit `PDD blocked real <id>: 24h cap reached.
` on stderr, set `live_local.reasons[clause]` to `real need <id> reached its 24h cap.`, mark affected clauses `Not proved`, exit `3`, and make zero `human_auth.verify` or sandbox calls.
  - Outside a valid unexpired skip-mode grant, a `real` need never runs unless `--real <need>` is explicitly passed on this invocation. When `--real <need>` is omitted, do not call `human_auth.verify` or the sandbox for that clause; write `Real need <id> skipped: pass --real <id> to run with human approval.
` to stderr, set `live_local.reasons[clause]` to `real need <id> requires --real <id> and human approval.`, and mark affected clauses `Not proved`.
  - Similarly, an unrecognized need kind never runs without `--real <id>` and verified human approval; when unapproved, write `Unknown need <id> blocked: requires --real <id> and human approval.
` to stderr, set `live_local.reasons[clause]` to `unknown need <id> requires --real <id> and human approval.`, mark affected clauses `Not proved`, and make zero sandbox calls.
  - When `--real <id>` IS passed, write exact target and call limits to stderr: `Approve real need <id> (target: <target>, limit: <max_calls_per_run>/run, <max_calls_per_24h>/24h) via Touch ID / Windows Hello / passkey.
` (omit `, <max_calls_per_24h>/24h` when `max_calls_per_24h` is absent; for an unrecognized need without target/limits, use `target: unknown, limit: 1/run`).
  - Call `human_auth.verify` once per requested `--real <id>` with `{ need: id, target, limits }`. NEVER accept stdin `y` or `yes` as approval for a `real` or unrecognized need, even when `stdin` contains `"yes
"`! Only `{ verified: true }` from `human_auth.verify` admits that single run (never reused on a later run). If `verified` is not `true`, make zero sandbox calls for that clause, set `live_local.reasons[clause]` to `real need <id> was not approved by human verification.`, mark affected clauses `Not proved`, and exit `3`.
- Check readiness of all selected safe needs (`spawn`, `tool`). Only clauses with all prerequisites approved and ready are eligible for dispatch. An unapproved repository, missing tool, or unavailable spawn emits one `Local proof is not ready. Run pdd doctor, or pass --mock for simulated-only runs.
` line on stderr per invocation. Affected clauses are `Not proved`. Other eligible clauses may proceed. With none eligible, make no sandbox calls. A third simultaneous live run waits for a machine slot.

## Preparing, running and releasing

**A sandbox start, VM boundary failure, silent downgrade, or self-test failure means zero project execution.**

- Select isolation mode:
  - If `host.trust` is `untrusted` and `--sandbox os` was explicitly passed, refuse before preparation (exit `2`, `0` port calls).
  - If `--sandbox vm` is passed OR `host.trust` is `untrusted`, require VM isolation (`sandbox_mode: "vm"`). Never silently downgrade from `vm` to `os`.
  - Otherwise select `sandbox_mode: "os"` (Seatbelt on macOS, `bwrap` on Linux, native AppContainer/restricted-token sandbox on `host.platform: "windows"`, or equivalent verified locked container).
  - If `--agent-sandbox` is passed, set `agent_sandbox: true` in the preparation request and `live_local` report so the coding agent process runs inside PDD's sandbox boundary.
- Call `sandbox.prepare` before the first local execution in the run, passing the selected `mode` (`os` or `vm`) and `agent_sandbox` flag when set.
- Verify the returned preparation observation before admitting `sandbox.run`:
  - `state` MUST be `ready`.
  - When `sandbox_mode` is `vm`, `sandbox.prepare` MUST return `mode: "vm"`; if `mode` is `"os"`, missing, or anything other than `"vm"`, treat it as a VM boundary refusal (never downgrade!).
  - When `sandbox_mode` is `os`, `mode` must be `"os"` or omitted (any other value is refused).
- On `unavailable`, `self-test-failed`, a `mode` mismatch, an unknown response, or preparation error, make zero `sandbox.run` calls, mark affected cells `Not proved`, release the preparation attempt (`sandbox.release`), and write to stderr:
  - `Blocked by VM sandbox. Run pdd doctor.
` when `sandbox_mode` is `vm`;
  - `Blocked by sandbox. Run pdd doctor.
` otherwise.
- Release each admitted run after success, failure, or cancellation. A missing release confirmation leaves affected proof incomplete. The native boundary owns recovery if the controller is killed.

In pure Prompt Space (repos with `.prompt.md` files, Stories, and `pdd.json` `needs` / `Live-local` `proof_clauses` — zero implementation code and zero `verify.checks`), `pdd test <STORY>` and `pdd <STORY|.>` (without `--mock`) auto-synthesize the run-scoped local-command manifest directly from eligible `needs` and prompt external ports with no manual `--command-manifest` required and route every Hosted Prompt Interpreter `execute` callback through the verified throwaway sandbox (enforcing the built-in denylist, spawned service endpoints, and outside-sandbox `test-api` proxy). Passing `pdd test <STORY>` Story runs satisfy `Live-local` clauses (`Proved`, exit `0`); interactive `pdd <STORY|.>` Try sessions fail closed on blocked sandbox attempts without claiming Check proof or persisting a receipt. In mixed or Code Space projects (`pdd prove` or repos with `verify.checks`), mapped project checks execute inside the exact same verified sandbox.

A legacy `--command-manifest PATH` is optional. A supplied invalid manifest exits `2` before preparation. A valid one restricts the run to its validated command and input selection. In a project with `needs`, use only the intersection with the manifest's allowed need IDs. An excluded prerequisite leaves its clause `Not proved` and emits one line such as `PDD blocked tool git: excluded by --command-manifest.` on stderr. Do not prepare or run a sandbox when all selected clauses are excluded.

For a manifest-only project, keep selected legacy command ports working inside the sandbox. Treat their validated executable targets as run-scoped tool requests and use the selected Story's existing criterion checks as the proof inventory. For example, a legacy `git` reading tool for `check` in `app` can satisfy the same `Live-local` cell without a `needs` declaration. Preserve manifest input restrictions and approvals. A manifest cannot grant host access, replace repo approval, promote a forbidden capability, or bypass the built-in policy.

Manifest write entries are blocked by default. With `--allow-live-writes`, ask an interactive owner `Allow this sandboxed write? [y/N]` on stderr with a newline for each selected write. Confirm only that entry for that invocation. Do not reuse an earlier response or the repo approval answer. Non-interactive runs and skip mode cannot grant write confirmation, even with piped input. Missing confirmation leaves affected clauses `Not proved` and adds a line such as `PDD blocked tool git: sandboxed write requires fresh confirmation.` on stderr. An admitted write stays in the sandbox. A selection made up solely of unconfirmed writes makes no sandbox calls.

Blocked attempts are observations from the native boundary. For an observed undeclared host, tool, or service, write one line on stderr with the observed type and sanitized target, ending `no need covers this attempt.` For example, `PDD blocked tool ffmpeg: no need covers this attempt.` For a hard denial write `prohibited by the sandbox.` For example, `PDD blocked host localhost:5432: prohibited by the sandbox.` For proxy cap or host blocks observed during a run, write `PDD blocked test-api <target>: per-run cap reached.`, `PDD blocked test-api <target>: 24h cap reached.`, or `PDD blocked host <target>: host not in signed approval.` A line ends in one newline. Print each distinct sanitized attempt once and never retry it with greater privilege. A hard-blocked target never becomes eligible by declaring a need. Mark affected live clauses incomplete even if the run also shows passing evidence for them. Preserve unrelated evidence and distinguish the denial from an assertion failure. When no attempt can be attributed, use the general sandbox diagnostic without guessing the target.

## Proof and exit codes

**A failed assertion takes precedence over missing evidence.**

Use the [Local proof report](../../contracts/live-local.md#local-proof-report) for both terminal and JSON coverage. Preserve the existing `test` and `prove` JSON envelope and put the local `outcome`, `coverage`, `hint`, and any applicable `reasons`, `queued_approvals`, `sandbox_mode`, `agent_sandbox`, or `stale_hashes` under `live_local`. Terminal coverage is one line per clause with each part in ID order and clause status last. For example, `summary | app: Simulated | worker: Simulated | Simulated` and `sync | app: Live-local | worker: Live-local | Live-local`. Only passing simulated evidence can fill a simulated cell and only passing live evidence can fill a live cell at the live stage. At that stage an unmet `Live-local` cell shows `Not proved` even if it had passing simulation. A simulated-only clause can satisfy verification with `Simulated` evidence. Every required cell without matching passing evidence, including a failed cell, displays `Not proved`. For example, if `sync` passes live for `app` and lacks proof for `worker`, the clause is `Not proved`. If `host.proof_hashes` indicates stale hashes on an offline/cached live check with no fresh passing run, record `stale_hashes` and leave affected live clauses `Not proved`.

A genuine assertion failure or failed existing project check yields `Failed` and exit `1` even if another part is incomplete. If no check failed and any required clause remains incomplete in the live stage, return `Not proved` and exit `3`. If all required clauses and existing project checks pass at their required levels, return `Proved` and exit `0`. A block diagnostic names the missing readiness, missing human approval, cap limit, or sandbox boundary separately. It does not turn a denial, cancellation, or timeout into a failed project assertion.

## Checking this machine

**Doctor checks every declared need and lists what PDD does, what the owner must do once, and what is optional.**

`pdd doctor` checks local readiness without calling sandbox preparation, execution, human auth, or teardown. Existing install diagnostics and exit behavior stay in place. For a project with local proof, show `PDD handles automatically:`, `You need to do once:` and `Optional:` in that order. Keep each checklist group unique and lexicographically ordered:

- Ready `tool` → `automatic`: `Use installed <id>.`
- Missing `tool` → `once`: `Install <id>.`
- When `host.tools[id]` is `unavailable-in-fallback` (host tool installed but missing inside Linux `locked-docker` fallback) → `once`: `Tool <id> is unavailable in locked-docker fallback; enable bwrap for full host tool parity.` (never emit `Use installed <id>.` under `automatic`).
- When `host.bwrap_apparmor_blocked` is `true` → emit `Enable Linux bwrap AppArmor profile: printf 'abi <abi/4.0>,\ninclude <tunables/global>\nprofile bwrap /usr/bin/bwrap flags=(unconfined) {\n  userns,\n}\n' | sudo tee /etc/apparmor.d/bwrap >/dev/null && sudo apparmor_parser -r /etc/apparmor.d/bwrap` under `once` when any declared tool is `unavailable-in-fallback`, or under `optional` otherwise.
- Ready `spawn` → `automatic`: `Start and remove <id>.`
- Unavailable `spawn` → `once`: `Make <id> available for a sandboxed run.`
- Connected, repo-linked, and server-signed `test-api` → `automatic`: `Use connected test-api <id> via proxy.`
- Unconnected, unlinked, or unsigned `test-api` → `once`: `Connect <id>. Run pdd connect <id>.`
- Valid `real` need → `optional`: `Run real need <id> manually with --real <id>.` (not actionable on doctor)
- Unrecognized need kind → `once`: `Review unknown need <id>; requires explicit --real <id> approval.`
- Missing repo approval → `once`: `Approve this repo for local proof. Run pdd test in a terminal.`
- Sandbox readiness (using `host.windows_sandbox` when `platform` is `windows` and `host.windows_sandbox` is provided, else `host.sandbox`):
  - `unavailable` → `once`: `Enable a supported sandbox.`
  - `unverified` → `automatic`: `Test the sandbox on the first live run.` (not actionable)
  - `self-test-failed` → `once`: `Fix the sandbox self-test failure.`
- When `host.trust` is `untrusted`, also check `host.vm_sandbox`:
  - `unavailable` → `once`: `Enable a supported VM sandbox for untrusted repos.`
  - `unverified` → `automatic`: `Test the VM sandbox on the first live run.`
  - `self-test-failed` → `once`: `Fix the VM sandbox self-test failure.`
- Always include `Use --command-manifest to narrow local commands.` under `optional`.
- Any invalid declaration reports `Invalid local need: <id>.` with the actual invalid ID under `once` and leaves that need out of the automatic list.
- `--json` includes all three checklist arrays. Exit `0` when no actionable condition exists (`once` is empty) and `1` when there is an actionable condition. Doctor cannot sign in, install tools, connect keys, change approval, start a dependency, or run repo code.
