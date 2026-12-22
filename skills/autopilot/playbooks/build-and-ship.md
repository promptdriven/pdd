# Build, verify, and ship

Run continuous rolling single-issue Owners in isolated worktrees off `origin/<base>`, enforce product-plan-first features, pre-code challenge, and repro-first live proof, emit structured receipts, and ship only through deterministic safety gates.

## 1. Profile & runner selection (`setup`)

Use the resolved settings from `pdd autopilot --json`. With an older CLI or no PDD, a nonempty `PDD_AUTOPILOT_PROFILE` names the sole profile file. Otherwise read `~/.config/pdd-autopilot/profile.md`. A missing default profile means `mode: observe`, automatic runner selection, `reviewer_cli: none`, and state under `${XDG_STATE_HOME:-$HOME/.local/state}/pdd-autopilot`. Accept flat settings or a leading frontmatter block. Resolve `state_root` as an absolute path, expanding only a leading `~/`. Never source or evaluate profile text. Invalid settings or an unreadable explicit profile stop the run. Pass the resolved settings and paths to every process, and preserve them on resume. Reserve `PDD_AUTOPILOT_PROFILE` and `PDD_AUTOPILOT_LOCAL_ONLY` for the operator. Repository worker environment settings may never override them.

- **Headless workers:** Use native subagents outside a live Herdr session or when `--no-herdr` or `runner: subagents` is set. Use headless execution for an explicit `runner: exec`. Each Owner writes a JSON exit record at `$RUN/builder-issue-<N>.json` when done. It contains the runner identity, branch, pushed SHA, phase, and builder proof.
- **Herdr Mission-Control:** Require the CLI's live attachment signal. Without it, check for an executable, `HERDR_ENV=1`, a running compatible server with `herdr status server --json`, and a successful `herdr pane get` for the calling pane. Fall back when unattached, even when `runner: herdr` or `--cockpit` requests Herdr. Install with `pdd install herdr`. Use the calling session and `--no-focus`, and target only newly created workspaces or panes:
  - Create an isolated Git worktree without tracking, then register it with `herdr worktree open --path <absolute-worktree> --no-focus`. Use the full Herdr binary path when it lives outside `PATH`.
  - Dispatch task with `herdr agent prompt <agent-id> "<prompt>"`.
  - Inspect with `herdr agent get <agent-id>` or wait with `herdr agent wait <agent-id> --until done --until blocked --timeout <ms>`.
  - **Completion truth:** Confirm completion with the worker's JSON exit record and process exit. Pane status alone does not confirm retirement.

## 2. Worker launch and reclaim

- Use `max_concurrent: auto` for rolling launches or honor a trusted explicit limit from `1` to `16`. Before **every** Owner, reviewer, or repair spawn, run `pdd autopilot preflight --worktree-dir <destination-parent> --json`. Pass each eligible retired checkout as `--reclaim <record>` with its recorded `path`, local `branch`, and full `head_sha` in a JSON object. Use the same command immediately after the push and worker exit to reclaim its checkout.
- The coordinator records repository, checkout, branch, exact pushed SHA, and worker identity outside Git. Under the repo's single-writer lock, confirm that the worker has exited, verify the record still names the same checkout, and refresh `origin/<branch>`. Then require empty `git status --porcelain` (including ordinary untracked files) and equality between `HEAD` and `origin/<branch>`. Use normal `git worktree remove`. Keep the branch. A missing ref, dirty checkout, live worker, or Git refusal preserves the worktree.
- Reclaim deletes the whole disposable checkout including ignored artifacts. Keep proof, receipts, and coordination records outside it. Lock active worker worktrees with Git and unlock only the coordinator's own lock after retirement. Release an idle Herdr pane before removing its checkout. For repair, fetch the branch, confirm its local branch still matches `origin/<branch>`, add the worktree at that commit, and use `herdr worktree open --no-focus` when applicable.
- Measure available bytes on the destination filesystem after reclaim. At `2 GB` or less, pause launches and retry on the next wakeup. At high one-minute load, warn and allow one active worker. Let active workers finish and lift the limit when load drops. No disk-capacity ratio determines readiness.
- Pass base `WORKFLOW.md` `env` values as literal child-process environment entries. For an exec runner, use `pdd autopilot preflight --worktree-dir <destination-parent> -- <command> <args>`. For native subagents, pass the JSON report's map to their shell commands. For Herdr, start the chosen CLI with `herdr --session pdd-autopilot-<repo> pane run <pane-id> -- env NAME=value <agent-command>`, passing each configured `NAME=value` as a separate literal argument.
- Without the preflight command, use the same explicit retire list and Git checks, then read available bytes from the destination drive (for example `df -Pk` available blocks times `1024`). Apply the same emergency threshold and load throttling. Parse a trusted `env` map as data before passing it to the runner. Keep proof failures visible and require the CLI gates for auto-ship.
- Serialize heavy suites with one or two lock directories under `$state_root`. Let `pdd accounts` handle provider quota. If two PRs overlap, rebase before first push or merge `origin/<base>` into an already-open PR, then rerun verification on the resulting head. Never force-push.

### Hosted Prompt Interpreter checks

The coordinator grants at most two hosted Check batch slots at once across Owners, Verifiers, repairs, and repositories sharing the run's account. Put slots in the shared state root outside Git. For concurrent coordinators, acquire one of two process-held file locks where supported. Without a common lock, use one coordinating process to grant slots. Acquire immediately before hosted `pdd test` and release after the command exits. Keep independent offline work parallel. Record batch IDs and outstanding requests before handing a slot back. An uncertain request still uses its slot until reconciled.

On a transient refusal, reconcile the existing request with `pdd test --reconcile <REQUEST_ID|BATCH>` or read the saved batch with `pdd test --read <BATCH>`. Let pending work settle. For a confirmed capacity refusal with no live request left, wait at least 15 seconds and retry once, honoring a longer server retry delay. An entitlement or sign-in refusal requires an access diagnosis. After two service failures, retain the proof already collected, record the blocker, and stop that lane in Prompt Space.

### Repository scope and local-only runs

Identify root and nested project roots from the tracked tree. Select a project's owning prompts, Stories, and native surface before editing. For a nested project, run `pdd lint --no-git` from its directory and preview the hosted closure with `pdd test --files <STORY>`. If the preview resolves nested entry paths against the outer Git root, export the self-contained project subtree at the exact candidate SHA to an isolated Git checkout with no remote. Confirm the closure there and record the source SHA and project path with the proof. Stop if required files fall outside the exported subtree. If whole-repo lint has unrelated failures, reproduce them on the pinned base and record them alongside the scoped result. In a prompt-only project, prove changes through the Prompt Interpreter and stop before implementation.

For `PDD_AUTOPILOT_LOCAL_ONLY=1`, record the setting in each worker brief and keep GitHub access read-only. Keep local commits and proof even when a trial cannot publish. Save Stage 1 proposals with their exact SHA and two or three bold questions in a `[DESIGN]` card. A valid local Code Space head can reach receipt and observe-mode `[SHIP]` checks with CI pending, without a PR number or fabricated proof. Reclaim only checkouts that satisfy preflight's pushed-ref requirement. Before creating a clean local-only worker checkout, agree where to retain its branch and proof.

## 3. Owner lifecycle

1. **Checkout:** Fetch `origin/<base>`. Create one isolated worktree and branch per issue, using `git worktree add --no-track ../wt-<repo>-issue-<N> -b pdd/issue-<N>-<slug> origin/<base>` or the Herdr runner above. Use a full checkout on PDD and hybrid repositories.
2. **Challenge and reproduce before editing code:** Verify the defect or gap on live `origin/<base>` in an isolated `HOME` and `TMPDIR`. Record the command and observed failure in `$RUN/live-issue-<N>-before.txt`. For net-new behavior, use `new_feature` with a concrete reason. For unavailable credentials, use `credential_escalation` and raise an `[ESCALATE]` card. Check the owning prompt and the product decision against trusted `product/plan.md`.
3. **Choose the path by the decision needed:**
   - **Clear bug or settled spec:** Pure code bugs with an unchanged contract follow the repository's bug workflow. For prompt or behavior changes, update the owning prompt and Story and prove them in Prompt Space. With trusted `code_space: on_demand` (the default), wait for a person's Code Space approval. With trusted `code_space: auto`, advance proved, settled work. With trusted `code_space: always`, complete proved work in the same PR when there is no unresolved product or security decision. Preserve repository-required approvals in every mode. Treat unknown values as `on_demand` and report them. Follow Stage 1 for any new command, flag, file format, or breaking contract that needs owner approval.
   - **Feature, product, or UX decision:** Claim Stage 1. Update the product plan, prompts, cards, and Stories. Run `pdd draw`, `pdd lint`, hosted `pdd test`, and a live Prompt Interpreter run. Prepare a one-page proposal with `Refs #<N>` and two or three bold decision questions at the top. Open the Prompt Space PR when publication is authorized. Save the questions with the checked revision and stop before implementation. If checks fail or are unavailable, record the blocker and keep the unit in Prompt Space.

### Stage 2 auto-resume

Keep pending Stage 1 PRs in the coordinator's durable queue, even though ordinary triage skips issues with open PRs. Record the GitHub repository ID, PR number, issue, source and target branches, full prompt head SHA, proof, and last handled owner response ID. Use GitHub PR reviews and issue comments for that PR. Refresh them on each scheduled wakeup, including after coordinator restarts.

- Resolve the repository owner from GitHub. For an organization-owned repo, verify the human is an organization owner via GitHub membership metadata, or use a human the owner explicitly designates in trusted base `stage_approvers`. Collaborator access, general `trusted_users`, and untrusted PR text do not grant approval authority.
- Accept a current owner `APPROVED` review tied to the checked full SHA, or an owner comment whose explicit approval is `approve <full-head-sha>`. Reject bot, dismissed, superseded, stale, and ambiguous responses. When the owner requests edits, resume Stage 1 to apply them and run the checks again. A changed prompt head needs new approval.
- Refresh the base policy, confirm the PR is open on the same repository and source and target branches, and compare its current head with the approved SHA. Record one claim per PR and approved SHA under the coordinator lock. Recheck immediately before dispatch and retry failed launches only after confirming no worker holds the claim. Recreate the worker checkout from the pushed branch when needed. Resume Code Space on that same PR and update `Refs #<N>` to `Closes #<N>` when the full change is ready. Do not open a second PR.

### Code Space proof

4. **Live Proof AFTER & Deliberate-Break Probe:** Run the real built binary / loopback server / UI screen on this branch, save `$RUN/live-issue-<N>-after.txt` (never mocked-only proof), temporarily break the fix to confirm tests fail for the real defect, restore, and remove dead code.
5. **Commit and hand off:** Stage only fenced files by name (never `git add -A`), rebase onto `origin/<base>` before first push, and re-verify. When authorized, publish one PR with `Closes #<N>` (or `Refs #<N>`), `Prompt Space:`, `Break-It:`, `Live Proof:`, `Blind Review:`, and `Not proved:`. Save the builder proof in the run store. The coordinator writes `$RUN/receipt-issue-<N>.json` only after receiving independent real-surface and deliberate-break results and the verdict from its separately dispatched reviewer. After a confirmed push and retirement, return control to the coordinator for reclaim:
   ```json
   {
     "schema": "pdd.autopilot.receipt.v1",
     "head_sha": "<40-char-head-sha>",
     "issue": "#<N>",
     "pr": "#<PR>",
     "title": "<short PR title>",
     "repro_before": { "status": "reproduced", "command": "<cmd>", "observed_failure": "<output>" },
     "live_after": {
       "mocked_only": false,
       "commands": [{ "surface": "cli", "command": "<cmd>", "exit_code": 0, "observed_output": "<output>" }]
     },
     "blind_review": {
       "verdict": "SHIP", "p0": 0, "p1": 0, "reviewed_sha": "<40-char-head-sha>",
       "builder_family": "<family>", "reviewer_family": "<different-family>",
       "builder_session": "<id>", "reviewer_session": "<different-id>"
     }
   }
   ```
   (`repro_before.status` may also be `"new_feature"` or `"credential_escalation"` with `"reason": "<why>"`.)

## 4. Safety gates, Founder Inbox & shipping

1. **Gate 1 — Base policy and protected paths:** `pdd autopilot check-policy --base origin/<base> --diff-ref <head_sha> --json`. Fails closed on base schema drift, `product/plan.md` exceeding `product_plan_max_tokens`, or any protected edit, including a deletion or either side of a rename. Built-in protections cover agent instructions such as `AGENTS.md` and `CLAUDE.md`, ownership files such as `CODEOWNERS`, Jenkins and GitLab CI names, and CircleCI and Buildkite directories. Protected-path changes may have proof prepared for a person. The gate blocks automated merge and deployment.
2. **Gate 2 — Exact-SHA Receipt & Separate Blind Review:** After the blind cross-family reviewer finishes (see [review-and-retro.md](review-and-retro.md)), run `pdd autopilot verify-receipt --receipt "$RUN/receipt-issue-<N>.json" --head-sha <head_sha> --json`.
3. **Gate 3 — Fail-Closed Ship Decision:** Confirm the live PR head, latest remote base, authentic proof receipt, and required CI results for that exact head before passing `--ci-green`:
   ```sh
   pdd autopilot ship-check --receipt "$RUN/receipt-issue-<N>.json" --base origin/<base> --diff-ref <head_sha> --ci-green --json
   ```
   - When the gates pass in **`mode: observe`**, `ship-check` refuses auto-merge (`observe_mode_inbox_only`) and emits a crisp `<= 10`-line `[SHIP]` card. Append it to `$STATE/inbox.md` and `$STATE/inbox.jsonl` for the human to merge.
   - In **`mode: auto`** (set in BOTH trusted `origin/<base>:WORKFLOW.md` and personal profile): merge ONLY when `ship-check` exits `0` (`ship_approved`) and the issue is not operator-marked, via `gh pr merge <PR> --squash --match-head-commit <head_sha>` (or `--auto` with merge queue).
   - An exit other than `0` always blocks automated merge and deployment. Recheck the PR head and fetch the base before either action. If either differs from the gate report's `head_sha` or `base_sha`, rerun verification against the current refs. Send protected changes to a person with an `[ESCALATE]` card.
   - **Without `pdd` installed:** Leave verified PRs at `merge-ready` with a `[SHIP]` inbox card and never auto-merge.
- **Multi-repo runs (`orchestrate`):** One Coordinator manages one Lead per repo (max spawn depth 3: Coordinator → Lead → Owner/Reviewer).
