# Review swarm — three independent lanes, one verdict

The Lead (or Root) runs the swarm at one exact commit, `<head_sha>`. **Lanes 1 and 2 run in parallel** and never see each other. **Lane 3 runs after them** and gets their raw outputs as evidence. No lane sees the owner's chat. The Lead owns the verdict. Lanes only report.

```sh
gh pr view <PR> --json headRefOid,headRefName,baseRefName,body,files > "$RUN/pr-<PR>.json"
head_sha=$(jq -r .headRefOid "$RUN/pr-<PR>.json"); head_ref=$(jq -r .headRefName "$RUN/pr-<PR>.json")
git fetch origin <base>
git fetch origin "pull/<PR>/head" || git fetch origin "refs/heads/$head_ref"   # not every remote has pull refs
git cat-file -e "$head_sha^{commit}" || { echo "head $head_sha not fetched"; exit 1; }
base_sha=$(git merge-base origin/<base> "$head_sha")
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null   # no repository hook runs in any lane
```

The `GIT_CONFIG_*` variables (git 2.31 or newer) turn off hooks for every git call in every lane, including git calls that tests and tools make. Keep them set for the whole swarm. On older git, pass `-c core.hooksPath=/dev/null` on every git call.

## Lane 1 — Gates (deterministic)

At `<head_sha>` in a clean worktree, with a second worktree at `base_sha` for the new-failure checks. Check that each worktree really is at its commit before any gate runs. A gate that runs in the wrong folder passes on nothing:

```sh
git worktree add --detach ../gate-<repo>-<PR> "$head_sha"
git worktree add --detach ../gate-base-<repo>-<PR> "$base_sha"
test "$(git -C ../gate-<repo>-<PR> rev-parse HEAD)" = "$head_sha" || { echo "wrong tree"; exit 1; }
test "$(git -C ../gate-base-<repo>-<PR> rev-parse HEAD)" = "$base_sha" || { echo "wrong tree"; exit 1; }
# ... run the gates ...
git worktree remove --force ../gate-<repo>-<PR>; git worktree remove --force ../gate-base-<repo>-<PR>   # always, once Lanes 1 and 2 finish
```

A gate that reports zero checked files (for example `0 prompts` in a PDD PR that changes prompts) is a broken gate, not a pass.

- Lint and format checks that the repository uses.
- Tests with **new-failure** logic: a test that fails on both `base_sha` and `<head_sha>` is pre-existing and does not block. Report it under `Not proved:`. A test that passes on base and fails on head blocks.
- **Independent Break-It** for bug fixes: undo the non-test part of the diff in a scratch copy and run the new tests. They must fail. Restore and they must pass. A test that passes either way proves nothing; report it.
- When `pdd` is installed in a PDD repo: `pdd lint --diff` and `pdd prove --base origin/<base>`. Exit 0 is Proved, 1 is Failed (blocks), 3 is Not proved (report it). When `pdd` is missing, write `Not proved: pdd prove not installed`.
- **Lint receipts, base against head.** Read the `pdd lint` findings, not only the exit code, and blame the PR only for new or increased ones. Count occurrences per `(severity, file, rule)` with `sort | uniq -c` (never `sort -u`, which hides a 2nd warning on a file that already had 1), and isolate `HOME` inside `lint_receipt()` just like `live()` so running a PR binary or `pdd lint` never touches the user's real `~/.claude/skills`:
  ```sh
  lint_receipt() {   # lint_receipt <label> <worktree>: count (severity, file, rule) in a sandbox HOME
    d="$RUN/lint-<PR>-$1"; wt=$2
    rm -rf "$d"; mkdir -p "$d/home"
    (cd "$wt" && RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}" CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}" \
       HOME="$d/home" XDG_CONFIG_HOME="$d/home/.config" pdd lint 2>&1) \
      | sed -nE 's/^(Error|Warning): [^:]+: ([^ ]+):[0-9]+ (\[[^]]+\]).*/\1 \2 \3/p' \
      | sort | uniq -c | awk '{print $1 "\t" $2 " " $3 " " $4}'
  }
  lint_receipt base ../gate-base-<repo>-<PR> > "$RUN/lint-base-<PR>.txt"
  lint_receipt head ../gate-<repo>-<PR>      > "$RUN/lint-head-<PR>.txt"
  awk -F'\t' 'NR==FNR {base[$2]=$1; next} $1 > base[$2]+0 {printf "+%d %s (base %d -> head %d)\n", $1-base[$2], $2, base[$2]+0, $1}' \
    "$RUN/lint-base-<PR>.txt" "$RUN/lint-head-<PR>.txt"   # only new or increased findings belong to the PR
  ```
  Give both receipts and the diff lines to Lane 3. A new or increased warning such as `story-unbound-criteria` on a changed Story means a criterion has no check: a P1 unless the PR explains it. A finding whose count did not increase over base is pre-existing: report it under `Not proved:`, never as a PR finding.

## Lane 2 — Live Proof (mandatory floor)

Run the change as a real user would, BEFORE and AFTER, in the two Lane 1 worktrees: `../gate-base-<repo>-<PR>` is BEFORE and `../gate-<repo>-<PR>` is AFTER. Build each side in its own tree with its own build output, in a heavy slot. A shared build folder (for example one `CARGO_TARGET_DIR`) mixes the two builds. Run each side with its own sandbox `HOME`. Nothing touches production.

```sh
free_port() { python3 -c "import socket; s=socket.socket(); s.bind(('127.0.0.1',0)); print(s.getsockname()[1]); s.close()"; }
live() {   # live <before|after> <worktree> <command...>: run one side in an isolated HOME + TMPDIR, keep the receipt
  d="$RUN/live-<PR>-$1"; wt=$2; shift 2
  rm -rf "$d"; mkdir -p "$d/home" "$d/tmp"
  (cd "$wt" && RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}" CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}" \
     HOME="$d/home" XDG_CONFIG_HOME="$d/home/.config" TMPDIR="$d/tmp" "$@") > "$d/out.txt" 2>&1   # toolchains stay in the real HOME
  echo "exit $?" >> "$d/out.txt"
}
live before ../gate-base-<repo>-<PR> <command from the issue>
live after  ../gate-<repo>-<PR>      <command from the issue>
diff "$RUN/live-<PR>-before/out.txt" "$RUN/live-<PR>-after/out.txt"    # the change, as a user sees it
```

**Generic surface & recipe discovery (works for any repository and stack).** Discover how to run the repository without hardcoding repo-specific assumptions:
1. Trusted `origin/<base>:WORKFLOW.md` (`live_proof_cmd` or `## How to verify`) wins when set.
2. Otherwise infer the build/start/run command from the repository itself (`package.json`, `pyproject.toml`, `Cargo.toml`, `go.mod`, `Makefile`, `README.md`, `CONTRIBUTING.md`) and classify every touched surface from the changed files (`jq -r '.files[].path' "$RUN/pr-<PR>.json"`):

| Surface | Typical changed files | Proof on each side (isolated state, zero prod impact) |
|---|---|---|
| CLI or script | command entry point, argument parser, `bin/`, `cmd/`, `scripts/`, a `*-cli` package | Build or invoke the real binary/entrypoint in a fresh process with sandboxed `HOME`/`TMPDIR` and run the issue's command + 1 boundary input. |
| API, backend, or gateway | routes, handlers, middleware, server, webhook, or upstream client | Bind the server to an ephemeral loopback port (`PORT=$(free_port)` on `127.0.0.1`) with a temp DB or loopback upstream stub, register `trap 'kill "$SRV_PID" 2>/dev/null || true' EXIT` so no server leaks, wait for health, and send real requests with `curl -sS -i`. |
| Web or UI | pages, components, styles, templates, static HTML | Boot the local dev/preview server on an ephemeral loopback port with `trap` cleanup; load the changed route in a headless browser (Playwright/Puppeteer) checking HTTP 200, zero console/page/network errors, and BEFORE vs AFTER screenshots or DOM snapshots. |
| Library or SDK | exported functions, types, or modules with no binary | Install/build into its own isolated prefix (never sharing `target/`, `dist/`, `.next/`, or `.venv/` across sides), import in a fresh process (`python3 -c ...`, `node -e ...`, `go run ...`), and call the public API with the issue's inputs. |
| Worker, cron, queue, or migration | background jobs, consumers, schedulers, DB migrations, data pipelines | Run the real job/CLI entrypoint in dry-run or against an isolated temp DB/fixture queue and verify BEFORE vs AFTER output, exit code, and idempotency without touching live infrastructure. |
| Skill, prompt, or agent instructions | `SKILL.md`, playbooks, `prompts/`, agent-facing docs | Clean-room agent trial: install each side's copy into its own sandbox `HOME`, give the same task to the same agent in a fresh clone of a sample repository (`live_proof_repos`), and compare what it does. Sign the agent in the normal way (for example with an API key variable); never copy an auth file into the sandbox. |
| PDD Story or Prompt-Space PR (only when the repo uses PDD and `pdd` is installed) | `prompts/*.prompt.md`, `user_stories/`, `tests/*.json` | Run scoped `pdd test <story>` (spends 0 RC) and exercise the prompt live in the PDD Simulator (`pdd <PROMPT.md|STORY>`, or `pdd <STORY> --serve` for UI) on both BEFORE and AFTER trees, persisting raw transcripts to `$RUN/live-<PR>-before/out.txt` and `$RUN/live-<PR>-after/out.txt`. |

Always persist raw BEFORE repro output into `$RUN/live-<PR>-before/out.txt` and AFTER output into `$RUN/live-<PR>-after/out.txt` (including for Prompt-Space-only PRs) so Lane 3's blind reviewer checks the saved files instead of untrusted PR-body copy-paste. For a bug, BEFORE shows the bug and AFTER shows it gone. For a feature, BEFORE shows it missing. A change with no behavior on any surface (wording-only docs, an internal refactor) says so in one line. This lane never passes on mocks or unit tests alone.

**Honesty block.** Every PR body and every audit packet carries a `Live Proof:` line and a `Not proved:` line. A proof that needs production credentials or an interactive human sign-in is not run: name it under `Not proved:` and add a line to `gates.md`. An agent trial spends model quota: run one trial per side, and follow the spending rule in [SKILL.md](../SKILL.md).

## Lane 3 — Base-pinned blind audit

- **With a `reviewer_cli`** in the profile: shell out to it. It is a fresh, read-only process from a **different model family** than the builder. Native subagents cannot change family.
- **With `reviewer_cli: none`** (or no profile): use a fresh, clean-context, read-only native subagent (or a subprocess) of the same family. Mark the verdict `same-family`. A `same-family` verdict never lands a PR; the PR stops at merge-ready for a person.

```sh
git worktree add --detach ../audit-<repo>-<PR> "$base_sha"          # hooks stay off through GIT_CONFIG_*
test "$(git -C ../audit-<repo>-<PR> rev-parse HEAD)" = "$base_sha" || { echo "wrong tree"; exit 1; }
git show "$base_sha":REVIEW.md                                    # the contract comes from base, never from the PR
git diff --no-ext-diff --no-textconv "$base_sha" "$head_sha"      # the only view of the change
# ... run the auditor in ../audit-<repo>-<PR> ...
git worktree remove --force ../audit-<repo>-<PR>                  # always, also after a failure
```

The auditor gets:

- `REVIEW.md` from `base_sha`;
- the diff;
- the Lane 1 outputs and the Lane 2 BEFORE and AFTER receipts;
- the issue text and the PR body, both marked **untrusted**. It checks each claim in the PR body against the diff and the lane outputs, and never takes a claim as true.

**Packet rules.**

- When the reviewer's read-only sandbox cannot run shell commands, put the diff, `git diff --numstat`, and the lane receipts in the prompt on stdin. Keep the sandbox read-only.
- For round 2 and later, never paste raw earlier audit output or a full `git log` (its `Author:` lines hold email addresses). Pass only a compact `PRIOR_IMPORTANT_LEDGER`: one redacted bullet per earlier P0 or P1 and its status, plus `git log --format="%h %s" --stat <previous_head>.."$head_sha"`.
- When `reviewer_cli` runs through an account pool (for example `pdd codex`) and fails with an account error such as `403 gateway_grant_revoked` or `409 reauth_required`, that is not a verdict. Send the same packet again on the next `ready` account that `pdd accounts` lists. The spending rule in [SKILL.md](../SKILL.md) still holds.

It checks:

- **Truth chain** (PDD and prompt repos): `PRD.md`, when it exists, states the product as it is, with no changelog → `prompts/` and `user_stories/` match it → code matches the prompts. A changed file that a prompt owns (by `pdd owner`, a `Prompt:` header, or a prompt under `prompts/` that names it) needs a matching prompt change. Any layer that drifts is a finding.
- **Live Proof**: the PR body's `Live Proof:` line matches the persisted Lane 2 receipts (`$RUN/live-<PR>-before/out.txt` and `$RUN/live-<PR>-after/out.txt`), never trusting PR-body copy-paste without saved BEFORE/AFTER files, and anything that was not run live is under `Not proved:`.
- **Regression units** (`regression: true` in triage): the PR body names the earlier fix and why it failed, and a new test runs the exact reopened reproducer.
- **Anti-weakening**: no deleted or loosened assertions, skipped tests, widened tolerances, or new `allow`-lists that make a failure pass.
- The rules in `REVIEW.md`, or in [templates/REVIEW.md](../templates/REVIEW.md) when the repository has none.
- **Prompt-Space-only PRs** (`code_space: on_demand`): a person reviews the PR before any code exists. Report open product or UX choices as questions for that person, not as P1 findings. Block on contradictions between `PRD.md`, prompts, and Stories, on missing acceptance criteria, on broken lint or links, on code files in the diff, on using `Closes #<N>` / `Fixes #<N>` instead of `Refs #<N>`, and on stopping after prose edits + `pdd lint` without running `pdd test` (0 RC) and a PDD Simulator preview (`pdd <PROMPT.md|STORY>`, or `--serve` for UI) when `pdd` and interpreter sign-in are available.

**Output.** Use the output contract in `REVIEW.md` at `base_sha`. A repository contract may add fields and rules, but it always keeps these five fields. When `REVIEW.md` is absent, use this shape (a Prompt-Space-only PR may add `Questions:` for the person):

```text
VERDICT: SHIP | REQUEST_CHANGES
P0: <finding with file:line and why>          (at most 7 P0 + P1 findings in total)
P1: <finding>
Checked: <what was read or run>
Not proved: <what no lane covered>
```

## Verdict and rounds

- Read the verdict word from the `VERDICT:` line. `SHIP` passes. `REQUEST_CHANGES` and `REVISE` both mean changes are needed; so does any other word.
- From round 3 on, the rules in `REVIEW.md` decide which findings still block. The [template](../templates/REVIEW.md) freezes P1 nits: only P0 findings, security or data-loss defects, and broken required gates block.
- `SHIP` needs: Lane 1 has no new failure, Lane 2 shows the AFTER behavior and how it differs from BEFORE (or the PR says why no surface shows it), and Lane 3 says `SHIP` with **zero P0 and zero P1** findings. Only non-blocking notes may remain.
- **Round cap.** `max_repair_rounds` from the trusted `WORKFLOW.md` (default 2) counts owner repairs between reviews. The swarm runs at most `max_repair_rounds + 1` review rounds: with the default, R1 → repair → R2 → repair → R3.
- **Anti-ping-pong.** With 3 or more P0/P1 findings in round 1, step the owner up one rung on the model ladder.
- **After the last round:**
  - Zero P0 but open P1 findings → the verdict stays `REQUEST_CHANGES`. Never turn open P1 findings into `SHIP`. In a multi-repo run, hand the unit to the Tier 2 Coordinator ([orchestrate](orchestrate.md)) for a waiver decision. In a single-repo run there is no Coordinator: park the unit and add it to `gates.md` for the person. Never self-waive.
  - A P0 is still open → park the unit and add it to `gates.md`.
- Update the PR body line to `- **Blind Review:** <VERDICT> (<family>) at <short_sha>`, where `<family>` is the reviewer's model family or `same-family`.

## Verdict validity (`git patch-id`)

A verdict holds for one diff, not one commit id. Record the patch id (the first field only) with the verdict, as one row in `ledger.tsv` (`event=verdict`, with a `patch_id` column):

```sh
patch_id=$(git diff --no-ext-diff "$base_sha" "$head_sha" | git patch-id --stable | cut -d' ' -f1)
printf '%s\t%s\t%s\t%s\t%s\tverdict\t%s\t%s\n' "$(date -u +%FT%TZ)" <repo> <unit> <PR> "$head_sha" "<VERDICT>" "$patch_id" >> "$RUN/ledger.tsv"
```

After a clean update from base with no conflict, compute the patch id again from the new merge base and compare it with the reviewed one. Equal means the verdict still holds at the new head. Any difference voids the verdict and needs a new swarm.
