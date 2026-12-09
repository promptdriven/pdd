# Autopilot full — one owner per PR, rolling window off trunk

The Lead keeps a rolling window of owners. Each owner takes one unit from `units.tsv`, builds it in its own worktree, and opens one PR. When an owner finishes, the next unit starts. There are no batches and no stacked PRs, unless a `blocked_by` edge forces an order.

All run files go in `$RUN`, the folder fixed at run start (`SKILL.md` step 5). Read it from `$STATE/current-run` after a resume. Never build it from today's date.

## Window

- Window size: `min(ceiling, lanes, machine budget)` from [pick](pick.md#6-lanes-and-parallel-width). Lower the ceiling when the test suite uses fixed ports or shared local services.
- Start a unit only when its `blocked_by` parents are merged, no other unit of its lane is `building`, `review`, or `merge-ready`, and its files overlap no active unit.
- **Machine check before each start.** Start a worker only when this check passes. When it fails, wait until a worker finishes, or run [worktree-cleanup](worktree-cleanup.md) when disk is the limit:
  ```sh
  room_for_worker() {   # exit 0 when this machine can take one more worker
    cores=$(getconf _NPROCESSORS_ONLN)
    load=$(cut -d' ' -f1 /proc/loadavg 2>/dev/null || sysctl -n vm.loadavg | awk '{print $2}')
    ram=$(awk '/^MemTotal/ {t=$2} /^MemAvailable/ {a=$2} END {if (t) print int(100*a/t)}' /proc/meminfo 2>/dev/null)
    [ -n "$ram" ] || ram=$(memory_pressure 2>/dev/null | awk -F': *' '/free percentage/ {print int($2)}')
    df -Pk .. | awk -v cpu_load="$load" -v cores="$cores" -v ram="${ram:-0}" 'NR == 2 {
      gb = $4 / 1048576; pct = 100 - $5
      printf "disk %.0f GB (%d%%) free, RAM %d%% free, load %.2f on %d cores\n", gb, pct, ram, cpu_load, cores
      exit !((gb >= 30 || (gb >= 10 && pct >= 15)) && ram >= 20 && cpu_load <= cores) }'   # load is a reserved word in gawk
  }
  ```
  The limits are: free disk at least 30 GB (or at least 10 GB and 15%), free RAM at least 20%, and a 1-minute load average no higher than the core count. When `WORKFLOW.md` has a `resources:` block, its `max_parallel`, `min_free_ram_gb`, `min_free_disk_gb`, and `max_cpu_load` apply too.
- **Provider fallback ladder (zero RC spend).** When a preferred provider pool is cooling or rate-limited (check `pdd accounts`), automatically fall back down the ready pool ladder (`codex` → `claude` → `agy`) rather than stalling or spending Reset Credits (RC). Never spend RC to wake a cooling pool. Always preserve `worker_family != reviewer_family` when choosing the reviewer pool after a fallback (for example, if the worker falls back from `codex` (`openai`) to `claude` (`anthropic`), pick a ready reviewer from `agy` (`google`) or `codex` (`openai`)). If no different-family pool is ready, keep the verdict `same-family` and stop at merge-ready.
- **Heavy runs share 1–2 slots.** Builds, full test suites, and emulators run in a slot, even when more workers edit in parallel. Use 1 slot, or 2 on a machine with at least 16 cores. The slots are for the whole machine, so they live in `state_root`, not in one run:
  ```sh
  heavy() {   # heavy cargo test --locked: run a command in a free slot
    while :; do
      for i in $(seq 1 "${HEAVY_SLOTS:-1}"); do
        if mkdir "$state_root/heavy-slot-$i" 2>/dev/null; then
          "$@"; rc=$?; rmdir "$state_root/heavy-slot-$i"; return $rc
        fi
      done
      sleep 20
    done
  }
  ```
  A slot folder whose worker is gone is stale: remove it in the audit tick.
- A `merge-ready` unit keeps holding its file fence until its PR merges or closes. In `mode: observe` this is normal: later units that touch the same files wait instead of colliding.
- **Headless child wait:** When the Lead runs in a non-interactive CLI session (such as `claude -p` or `codex exec`), wait synchronously on child owner or review-lane PIDs (`wait "$pid"`) rather than relying on interactive-only background monitor callbacks.
- **Operator-marked units** run the same way but stop at merge-ready. A person merges them.

## Owner lifecycle

1. **Worktree off trunk.** The path includes the repository name, so several repositories never collide:
   ```sh
   git fetch origin <base>
   wt=../wt-<repo>-issue-<N>
   test -e "$wt" && echo "exists: reuse or clean it first" || \
     git worktree add --no-track "$wt" -b pdd/issue-<N>-<slug> origin/<base>
   ```
   `--no-track` keeps the branch from tracking `<base>`, so a bare `git push` can never push to `<base>`. The branch name **must** match `pdd/issue-<N>-<slug>`. `pdd metrics` uses it to find Autopilot PRs.
   Find the test command once: `verify_command` in `WORKFLOW.md`, `verify.test` in `pdd.json`, the contributing guide, or the language default run as a module (`python3 -m pytest`, `npm test`, `cargo test`, `go test ./...`).
2. **Find the owner of each file** (PDD and prompt repos). A file is prompt-owned when any of these holds:
   - `pdd owner <path>` names a prompt (when `pdd` is installed);
   - the file starts with a `Prompt:` header comment;
   - `rg -l "<file name>|<module name>|<command name>" prompts/` finds a prompt that describes it.

   Never treat a file as unowned only because `pdd owner` prints `no owner`. Check `prompts/` by name too.
3. **Build** inside the limits of the [Code Space policy](#code-space-policy). A regression unit starts with its postmortem ([Regression units](#regression-units)). PDD and prompt repos: change the owning prompt or Story first. When the `pdd` skill is installed, follow its method. Plain repos: write a failing test first, fix, then see it pass.
4. **Live Proof (before opening the PR, generic for any stack).** Do not wait for the review swarm to discover broken runtime behavior. Discover the touched user surface(s) from the diff and repo manifests (`WORKFLOW.md`, `package.json`, `pyproject.toml`, `Cargo.toml`, `go.mod`, `Makefile`, `README.md`) using the Lane 2 table in [review-swarm](review-swarm.md). Run the real built surface BEFORE (a detached worktree at `origin/<base>`, separate build output) and AFTER (this branch) inside an isolated `HOME`/`TMPDIR`, using ephemeral `127.0.0.1` ports with `trap` cleanup for any local server and zero production mutations. Persist raw BEFORE and AFTER receipts under `$RUN/live-issue-<N>-before/out.txt` and `$RUN/live-issue-<N>-after/out.txt` (or `live-<PR>-{before,after}/out.txt` once the PR exists) — including scoped `pdd test <story>` + Simulator for PDD Prompt-Space PRs — and summarize the exact surface and BEFORE → AFTER delta in the PR body. Mocks and unit tests alone never count as live proof; if live execution genuinely requires production credentials, paid external APIs, or interactive OAuth/hardware, skip safely and record the exact gap under `Not proved:`.
5. **Break-It (owner self-check).** The review swarm repeats it independently.
   1. **Deliberate-Break Probe:** undo the fix (keep the new test) and run the new test. It must fail for the reason the issue describes.
   2. Restore the fix and run the test again. It must pass.
   3. Try one input the author did not plan for (empty, huge, unicode, wrong type, concurrent) on the real surface. Fix or record what happens.
6. **Unslop.** Delete dead code, stray debug output, workaround comments, and changes outside the fence. Keep the diff small.
7. **Commit.** Stage only the files in the unit's fence, by name. Never use `git add -A` or `git add .`: caches and build output get in when the repository has no `.gitignore`.
   ```sh
   git status --short                  # every path must be in the fence
   git add <fenced files>
   git commit -m "<type>: <what changed> (#<N>)"
   ```
8. **Restack before the first push.** `git fetch origin <base> && git rebase origin/<base>`. Re-run the checks. After the PR is open, update from base with a merge (see [babysit](babysit.md)), never a force-push.
9. **Push and open the PR** with the [body contract](#pr-body-contract):
   ```sh
   git push -u origin pdd/issue-<N>-<slug>
   git diff --numstat origin/<base>...HEAD | awk '{a+=$1; d+=$2} END {printf "Lines: +%d / -%d\n", a, d}'
   label=(); gh label list --search pdd:autopilot --json name -q '.[].name' | grep -qx 'pdd:autopilot' && label=(--label pdd:autopilot)
   gh pr create --base <base> --title "<title>" --body-file <body.md> "${label[@]}"
   ```
10. **Babysit** CI with [babysit](babysit.md) until it is green.
11. **Log** each non-trivial choice in `decisions.tsv` (`ts unit kind choice why`).
12. **Notify** the Lead with one line: `ready #<PR> at <head_sha>`.

An owner never merges, never approves its own PR, and never edits another unit's files.

## Regression units

A unit is a regression unit when its triage verdict has `regression: true` (see [triage](triage.md)).

1. **Postmortem first.** Before any code, read each PR in `prior_prs` (`gh pr view <P> --json title,body,files` and `gh pr diff <P>`). Write why that fix failed or regressed into the PR body. A fix that repeats the earlier approach needs a reason.
2. **Permanent regression test.** Add a test that runs the exact reopened reproducer, and run the Deliberate-Break Probe (step 5) on it, even for a small change.
3. **Two strikes.** When the owner finds that the same bug or subsystem already has two or more earlier fixes, stop patching. Park the unit and add it to `gates.md` for an architecture review of the root cause.

## Code Space policy

`code_space` is decided in this order, first match wins:

1. The person's instruction for this run (the brief, or a CLI flag).
2. `code_space` in the trusted `WORKFLOW.md`.
3. The default, `auto`.

`pdd.json` never sets `code_space`. An `autopilot` block in `pdd.json` without it changes nothing.

| Value | Behavior |
|---|---|
| `on_demand` | Stay in Prompt Space on executable `*.prompt.md` files: `PRD.md` (when it exists) → `prompts/` → `user_stories/` → `.ui.svg` mockups → `tests/*.json`. Workers MUST actually run `pdd lint`, run `pdd test` (creating a Story under `user_stories/` and compact `tests/*.json` when none exists yet — normal `pdd test` spends **0 Reset Credits (RC)**), and run the prompt live in the PDD Simulator (`pdd <PROMPT.md|STORY>`, or `pdd <STORY> --serve` for UI). Never stop after prose edits + `pdd lint` alone. Open a Prompt Space PR using `Refs #<N>` (never `Closes #<N>`) and stop until a person approves Code Space. |
| `auto` | (a) Pure code bug where the prompt is already right, or a file no prompt owns → go straight to Code Space. (b) Clear bug or settled feature where Code Space exists → Prompt Space first (`pdd lint` + `pdd test`), then continue to Code Space in the same PR. (c) New product surface, a UX or API fork, or a breaking contract → stop after Prompt Space with a demo and a `gates.md` entry. |
| `always` | Always go Prompt Space → Code Space in one PR. Stop only for a real product or security blocker. |

When a `pdd` step cannot run, do the rest and say why under `Not proved:`:

- **Legacy `*.prompt` files:** `code_space: on_demand` applies to executable modern `*.prompt.md` files. Because `pdd lint` and `pdd test` do not parse legacy `*.prompt` files (`pdd lint --diff` warns on them), either migrate the legacy file to `.prompt.md` first or run with `code_space: auto` (Prompt + Code + native tests) so the change is verified end-to-end.
- **Scope PDD checks before halting:** Always run `pdd lint <changed>` and `pdd test <changed-story>` scoped to the unit's changed prompt/Story first, and compare against `origin/<base>` before pausing. Pre-existing unrelated repo-wide lint or Story refusals belong in `Not proved:`, never as a blocker for an unrelated unit.
- **No RC spend on `pdd test`:** Normal `pdd test` (and `pdd test --jit`) does **not** spend Reset Credits (RC). Do not skip `pdd test` out of RC caution.
- `pdd` not installed → edit prompts and Stories by hand, run the repository's tests, and write `Not proved: pdd CLI not installed`.
- Read the `pdd lint` warnings, not only its exit code. Fix a warning such as `story-unbound-criteria` (a criterion with no check), or explain it in the PR.
- Repeated Prompt Space Checks: use `pdd test --jit` when this `pdd` has it. Steps with a validated local artifact run on this machine with no AI call. When it exits 2 or 5 (no Node.js 22+, no Client JIT runtime, or an older `pdd`), run plain `pdd test`.
- **Hybrid sparse-checkout safety:** Never use sparse checkout (`git sparse-checkout set prompts user_stories tests PRD.md`) on hybrid repositories where prompts link or reference code targets outside `prompts/` (such as `src/`, `crates/`, or `packages/`): stripping referenced code files causes `pdd lint` to report broken links and missing ownership targets. Always use a full checkout on hybrid repos; reserve sparse worktrees strictly for pure Prompt-Space-only monorepos whose prompts have zero links to external code paths.
- `pdd test` or a live preview needs an interpreter sign-in that this machine lacks → run `pdd lint` and the repository's tests, and write `Not proved: hosted pdd test (no interpreter sign-in)`.

Plain repos have no Prompt Space. They skip this table and use test-first fixes plus real-surface proof.

## PR body contract

Keep these lines exactly, each at the start of a line. `pdd metrics` matches `- **Break-It:**` and `- **Blind Review:**`.

```markdown
Closes #<N>

<two or three sentences: what changed and why>

- **Prompt Space:** <prompts / Stories / PRD changed, or "none (pure code bug)", "none (no owning prompt)", or "plain repo">
- **Break-It:** <probe run and result>
- **Live Proof:** <surface: command or URL, BEFORE → AFTER; or "none (<why there is no live surface>)">
- **Blind Review:** pending at <short_sha>
- **PRD Impact:** <none, or the PRD.md section that changed>
- **Not proved:** <what no check covered, or "nothing known">

Lines: +<added> / -<removed>
```

A regression unit adds `- **Regression:** prior #<P>: <why that fix failed>` after `Live Proof:`. When a live proof needs production credentials or an interactive human sign-in, do not run it: name it under `Not proved:` and add a line to `gates.md`. Unit tests never stand in for a live proof.

Write one closing line (`Closes #N` or `Fixes #N`) for each issue that the PR resolves completely in Code Space, including a duplicate whose expected result the fix covers in full. **For Prompt-Space-only PRs under `code_space: on_demand`, write `Refs #<N>` — never `Closes #<N>` or `Fixes #<N>`** — so merging a Prompt-Space PR never auto-closes an unresolved Code-Space bug before code lands. The Lead replaces `pending` with the verdict after [review-swarm](review-swarm.md): `- **Blind Review:** <VERDICT> (<family>) at <short_sha>`, for example `- **Blind Review:** SHIP (anthropic) at 1a2b3c4`. `<family>` is the reviewer's model family, or `same-family`. Publish it with:

```sh
gh pr view <PR> --json body -q .body \
  | sed "s/^- \*\*Blind Review:\*\*.*/- **Blind Review:** <VERDICT> (<family>) at <short_sha>/" > "$RUN/body-<PR>.md"
gh pr edit <PR> --body-file "$RUN/body-<PR>.md"
```

## After the owner reports ready

The Lead runs [review-swarm](review-swarm.md) at the exact `<head_sha>`.

- `VERDICT: SHIP` from a different-family reviewer, `mode: auto`, not operator-marked, no protected path → land it with [shipping](shipping.md) and start the next unit.
- `VERDICT: SHIP` in `mode: observe`, a `same-family` verdict, or operator-marked → leave the PR merge-ready with full receipts, set the unit to `merge-ready`, and start the next unit whose files are free.
- `VERDICT: REQUEST_CHANGES` → send the findings to the same owner. The review swarm caps the rounds.
