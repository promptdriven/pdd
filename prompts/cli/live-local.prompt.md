# Local proof decisions

Decides when PDD can test with real local tools and reports what each runtime part proved.

Sam can get fast feedback without giving her project access to her machine. A passing simulation cannot stand in for an untested live requirement.

**In short**
- Starts on `pdd test`, `pdd test --live-local`, `pdd prove`, Move to Code Space, `pdd .` or `pdd doctor`.
- Limits local proof to approved `spawn` and `tool` needs with a working sandbox, with at most two live runs per machine.
- Missing proof exits `3` during live verification. An actual failed check exits `1`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/live-local](../../.pdd/cards/cli/live-local.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

Entry: `main({ argv, stdin? })`

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `main` | `{ argv, stdin?, project?, host?, simulation?, priorLive? }`, [Observations](../../contracts/live-local.md#observations) | `{ exit_code, stdout, stderr }`, [Local proof report](../../contracts/live-local.md#local-proof-report) | — | `approval.save`, `sandbox.prepare`, `sandbox.run`, `sandbox.release` |

## External ports

- `approval.save`
- `sandbox.prepare`
- `sandbox.run`
- `sandbox.release`

## Dependencies

- [Project declarations](../../contracts/live-local.md#project-declarations)
- [Observations](../../contracts/live-local.md#observations)
- [Local proof report](../../contracts/live-local.md#local-proof-report)

</details>

## Sam gets her first local proof

Sam runs `pdd test my-app` and the simulated check passes. PDD prints `Run pdd test --live-local.` because the app and worker still need live proof. Sam runs `pdd doctor` and sees that Git is installed and that her checkout needs approval. She runs `pdd test my-app --live-local` in her terminal and answers `yes`. Later she runs `pdd prove`, which reuses the approval and opens a new disposable sandbox. It gets passing evidence for the app and worker, releases the run, and prints `Proved` with exit `0`.

### `main`

**PDD gives fast simulated feedback first and requires matching evidence from every required part before it counts a live clause as proved.**

```mermaid
flowchart TD
  A["Select checks"] --> B{"Live stage?"}
  B -- No --> C["Report simulation"]
  B -- Yes --> D{"Approved and ready?"}
  D -- No --> F["Report missing proof"]
  D -- Yes --> E{"Sandbox safe?"}
  E -- No --> F
  E -- Yes --> G["Run local checks"]
  G --> H["Release and report proof"]
```

## Which stage runs

- `pdd test` runs the existing fast simulated stage, starts no live resources and makes no calls to the sandbox. A passing simulated stage exits `0` with `Simulated`. It may show missing cells and still exit `0` when the selected simulation itself passed. It shows `Run pdd test --live-local.` only when a selected live requirement has missing or stale proof. A current receipt suppresses the hint and does not promote this run's simulated evidence.
- `pdd test <STORY> --live-local` requests the live stage. `pdd prove`, the Move to Code Space gate, and `pdd .` select it automatically when the project has live requirements. The whole-project command still opens its ordinary Prompt Space session when local proof is incomplete and the session can otherwise run. An explicit live request with no mapped clauses or legacy checks reports `Not proved` and exits `3`. A selected live clause with no part mapping or matching evidence stays `Not proved`, even when other clauses pass. Projects without live requirements keep their existing ordinary command behavior. Diagnostic and report-reading routes do not start live operations.
- PDD verifies project declarations before any live call. Bad declarations or unsupported flags, including `--unsafe-no-sandbox`, exit `2` with no sandbox calls. P0 provides no unsandboxed run and does not implement `pdd connect`, `--real`, or real-service access.
- Live proof needs the owner's one-time approval of the repo or a matching entry on the owner's auto-approve list. An owner-controlled `auto_approve = true` in skip mode supplies that approval for safe `spawn` and `tool` needs only. Repository content cannot grant approval.
- The host observation already records whether the skip-mode preference applies. Either `approved: true` or `auto_approve: true` authorizes a ready P0 selection. For example, with `approved: false`, `auto_approve: true` and both `postgres` and `git` ready, proceed directly to sandbox preparation without prompting.
- For an otherwise eligible selection with no approval, an explicit `pdd test --live-local` asks `Approve this repo for sandboxed local proof? [y/N]` on stderr followed by a newline only when `interactive: true`, `skip` is false and the host supplied a repository identity. Trim the terminal response and accept `y` or `yes`, ignoring case. Call `approval.save` exactly once with `{repo}` and wait for `ok: true` before calling `sandbox.prepare`. A later run with trusted saved approval neither asks nor writes again. A decline, EOF, failed save or unavailable prompt leaves the selection unapproved. Automatic gates, non-interactive runs and skip-mode runs never prompt, read a reply or save a new approval.
- Check readiness of all selected safe needs. Only clauses with ready prerequisites are eligible for dispatch. An unapproved repository, missing tool, or unavailable spawn emits one `Live-local is not ready. Run pdd doctor.` line on stderr per invocation. Affected clauses are `Not proved`. Other eligible clauses may proceed. With none eligible, make no sandbox calls. A third simultaneous live run waits for a machine slot.

## Preparing, running and releasing

**A sandbox start or self-test failure means zero project execution.**

Call `sandbox.prepare` before the first local execution in the run. Only `ready` admits `sandbox.run`. On `unavailable`, `self-test-failed`, an unknown response or preparation error, make zero run calls, mark affected cells `Not proved` and write exactly `Blocked by sandbox. Run pdd doctor.` to stderr followed by one newline. Release a preparation attempt even on refusal, and release each admitted run after success, failure or cancellation. A missing release confirmation leaves affected proof incomplete. The native boundary owns recovery if the controller is killed.

A legacy `--command-manifest PATH` is optional. A supplied invalid manifest exits `2` before preparation. A valid one restricts the run to its validated command and input selection. In a project with `needs`, use only the intersection with the manifest's allowed need IDs. An excluded prerequisite leaves its clause `Not proved` and emits one line such as `PDD blocked tool git: excluded by --command-manifest.` on stderr. Do not prepare or run a sandbox when all selected clauses are excluded.

For a manifest-only project, keep selected legacy command ports working inside the sandbox. Treat their validated executable targets as run-scoped tool requests and use the selected Story's existing criterion checks as the proof inventory. For example, a legacy `git` reading tool for `check` in `app` can satisfy the same `Live-local` cell without a `needs` declaration. Preserve manifest input restrictions and approvals. A manifest cannot grant host access, replace repo approval, promote a forbidden capability or bypass the built-in policy.

Manifest write entries are blocked by default. With `--allow-live-writes`, ask an interactive owner `Allow this sandboxed write? [y/N]` on stderr with a newline for each selected write. Confirm only that entry for that invocation. Do not reuse an earlier response or the repo approval answer. Non-interactive runs and skip mode cannot grant write confirmation, even with piped input. Missing confirmation leaves affected clauses `Not proved` and adds a line such as `PDD blocked tool git: sandboxed write requires fresh confirmation.` on stderr. An admitted write stays in the sandbox. A selection made up solely of unconfirmed writes makes no sandbox calls.

Blocked attempts are observations from the native boundary. For an observed undeclared host, tool or service, write one line on stderr with the observed type and sanitized target, ending `no need covers this attempt.` For example, write `PDD blocked tool ffmpeg: no need covers this attempt.` For a hard denial write `prohibited by the sandbox.` For example, write `PDD blocked host localhost:5432: prohibited by the sandbox.` A line ends in one newline. Print each distinct sanitized attempt once and never retry it with greater privilege. A hard-blocked target never becomes eligible by declaring a need. Mark affected live clauses incomplete even if the run also shows passing evidence for them. Preserve unrelated evidence and distinguish the denial from an assertion failure. When no attempt can be attributed, use the general sandbox diagnostic without guessing the target.

## Proof and exit codes

**A failed assertion takes precedence over missing evidence.**

Use the [Local proof report](../../contracts/live-local.md#local-proof-report) for both terminal and JSON coverage. Preserve the existing `test` and `prove` JSON envelope and put the local `outcome`, `coverage` and `hint` under `live_local`. Terminal coverage is one line per clause with each part in ID order and clause status last. For example, `summary | app: Simulated | worker: Simulated | Simulated` and `sync | app: Live-local | worker: Live-local | Live-local`. Only passing simulated evidence can fill a simulated cell and only passing live evidence can fill a live cell at the live stage. At that stage an unmet `Live-local` cell shows `Not proved` even if it had passing simulation. A simulated-only clause can satisfy verification with `Simulated` evidence. Every required cell without matching passing evidence, including a failed cell, displays `Not proved`. For example, if `sync` passes live for `app` and lacks proof for `worker`, the clause is `Not proved`.

A genuine assertion failure or failed existing project check yields `Failed` and exit `1` even if another part is incomplete. If no check failed and any required clause remains incomplete in the live stage, return `Not proved` and exit `3`. If all required clauses and existing project checks pass at their required levels, return `Proved` and exit `0`. A block diagnostic names the missing readiness or sandbox boundary separately. It does not turn a denial, cancellation, or timeout into a failed project assertion.

## Checking this machine

**Doctor checks every declared need and lists what PDD does, what the owner must do once, and what is optional.**

`pdd doctor` checks local readiness without calling sandbox preparation, execution or teardown. Existing install diagnostics and exit behavior stay in place. For a project with local proof, show `PDD handles automatically:`, `You need to do once:` and `Optional:` in that order. List ready tools as `Use installed git.` and ready spawns as `Start and remove postgres.`, substituting the corresponding need ID. List a missing tool as `Install git.`, an unavailable spawn as `Make postgres available for a sandboxed run.`, missing approval as `Approve this repo for live-local. Run pdd test --live-local in a terminal.`, and an unavailable sandbox as `Enable a supported sandbox.` A supported backend without a current self-test adds `Test the sandbox on the first live run.` to automatic work and is not actionable. A known probe failure is actionable and prints `Fix the sandbox self-test failure.` Always list `Use --command-manifest to narrow local commands.` under optional. An invalid declaration reports `Invalid local need: postgres.` with the actual invalid ID under `You need to do once:` and leaves that need out of the automatic list. `--json` includes all three checklist arrays. Exit `0` when no actionable condition exists and `1` when there is an actionable condition. Doctor cannot sign in, install tools, change approval, start a dependency or run repo code.
