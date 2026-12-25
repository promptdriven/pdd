---
kind: native-only
reason: Holding OS file locks, paginating GitHub HTTP/CLI APIs with ETags, spawning detached worker process groups, and installing systemd or launchd supervisor units require the local host.
---

# Autopilot 24/7 watch loop on this machine

Runs the level-triggered `pdd autopilot watch` reconciler for one repository, spawns isolated fresh headless agents under kernel-locked leases, and installs or removes OS supervisor units without killing active workers.

Long-lived interactive terminal panes, truncated issue queries, and oneshot timers that kill child cgroups drop issues silently and stall unattended work. Running one small level-triggered Rust reconciler per repository with kernel `flock` leases, full GitHub pagination, ETag caching, and detached worker process groups guarantees zero swallowed issues and zero AI calls when idle.

**In short**
- Starts with `pdd autopilot watch [--once] [--shadow] [--install] [--uninstall] [--max-concurrent N] [--draft-only] [--json]`.
- Limits: one active watcher per repository via `watch.lock`, full GitHub pagination (`per_page=100` following `Link: rel="next"`, full relist every `6` hours), `0` AI calls on HTTP `304` idle ticks, and stall detection after `2` hours with pending work and no progress.
- When it says no: exits cleanly when `watch.lock` is already held, refuses to dispatch when `check-policy` fails, blocks all GitHub writes in `--shadow` mode, and never kills live workers on restart or `--uninstall`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/autopilot-watch-host](../../.pdd/cards/cli/autopilot-watch-host.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `pdd autopilot watch` | Optional `--once`, `--shadow`, `--shadow-prd PATH`, `--install`, `--uninstall`, `--max-concurrent N`, `--draft-only`, `--interval SEC`, `--json` | Tick summary JSON or text, or installed/removed supervisor unit confirmation | `1` policy or runtime error, `2` invalid arguments | `plan_tick`, `settle_lease`, `compute_decision_key`, `validate_decision`, `render_card`, `check_policy`, `verify_receipt`, `ship_check`, `worker_preflight` |

## Dependencies

- [Autopilot level-triggered watch planner](autopilot-watch.prompt.md)
- [Autopilot PRD decision validator and choice card renderer](autopilot-decision.prompt.md)
- [Autopilot safety gates](autopilot-gates.prompt.md)
- [Autopilot worker preparation on this machine](autopilot-worker-host.prompt.md)

</details>

## Running the 24/7 watch reconciler

Sam enables 24/7 Autopilot on `/srv/repos/pdd` by running `pdd autopilot watch --install`. On Linux, the command checks `loginctl show-user <user> -p Linger` and writes `~/.config/systemd/user/pdd-autopilot-watch-<slug>.service` with `Type=exec`, `Restart=always`, `KillMode=process`, and `OOMPolicy=continue` (on macOS, it writes `~/Library/LaunchAgents/ai.promptdriven.autopilot.<slug>.plist` with `KeepAlive` and `AbandonProcessGroup`). On every tick, the watcher acquires a non-blocking exclusive `flock` lock on `<state_root>/<owner>-<repo>/watch.lock`, fetches `origin/<base>`, and evaluates `check_policy` strictly from `origin/<base>` (`WORKFLOW.md`, `PRD.md`, `.pdd/autopilot/triage.md`, `product/plan.md`). Next, it polls GitHub issues and pull requests with `If-None-Match` ETags and full `Link: rel="next"` pagination (`per_page=100`, forcing a full relist every `6` hours), plus check-runs for open Autopilot pull requests. Even on HTTP `304 Not Modified`, it runs `plan_tick` on the cached snapshot so queued or crashed work advances without waiting for a GitHub event, while idle ticks invoke zero AI agents.

**Every worker runs in its own OS process group under an exclusive `flock` lease file so ticks, binary upgrades, watcher restarts, and `--uninstall` never kill running workers.** Before spawning any agent for an action, `watch` writes and `fsync`s the `pdd.autopilot.lease.v1` JSON file under `<state_root>/<owner>-<repo>/leases/<unit>.lease.json`, then launches `pdd autopilot preflight --lease-file <lease> --exit-record <exit> --deadline-seconds <sec> -- <headless agent cmd>` in a detached process group (`setsid` / `setpgid`). Between ticks, if the watcher executable's mtime or inode changed on disk, `watch` exits `0` so the OS supervisor starts the upgraded binary while existing workers keep running untouched.

`--shadow` performs full read-only observation, planning, and read-only decision triage into local shadow logs and never performs any GitHub write (no branches pushed, no PRs opened, no comments posted, no merges). `--shadow-prd PATH` is accepted only together with `--shadow` so maintainers can evaluate a draft `PRD.md` locally before merging it to `origin/<base>`. `--draft-only` forces `draft_pr_only: true` for the run, opening Draft PRs only and suppressing auto-merge even when policy sets `mode: auto`. `--max-concurrent N` caps concurrency to `min(N, policy.max_concurrent)`. Every build worker and blind reviewer enforces the `pdd.autopilot.receipt.v2` Full-Flow Live Coverage & Missed-Places Audit and formats pull request bodies in the 4-part structure (`What the issue was`, `How it was solved`, `How it was live-tested`, `Full Coverage & Missed-Places Audit`), keeping iterating if any affected surface or live flow is uncovered. Independent cross-family blind reviews receive base `REVIEW.md`, base `PRD.md`, exact-SHA builder receipt, complete untruncated diff (non-SVG diff inline up to `200` KiB plus the full diff file on disk, failing closed if `git diff` fails), write clean output to a SHA-pinned `pr-<N>-<head_sha>.review.out` file, and ingest only when exit code is `0` and both `reviewed_sha` and `receipt.head_sha` equal the current PR head (preferring receipts matching current `head_sha`, preserving review `findings` for repair, and bounding review attempts per unreviewed head). To prevent untrusted prompt injection on public repositories (re-checking repo visibility after the 6-hour metadata TTL), `watch` fences issue titles and bodies in escaped nonce-tagged `<untrusted_issue_data>` blocks, includes validated GitHub API issue `author_association` metadata (allowlisted enum values, defaulting unknown/malformed inputs to `NONE`, folded into `dependency_states` so maintainer-role changes invalidate cached decisions, and passed on stdin + `PDD_WATCH_ISSUE_AUTHOR_ASSOCIATION` to `PDD_AUTOPILOT_AGENT_CMD` as well) before the untrusted block, instructs read-only triage that `origin/<base>:PRD.md` is the primary authority for product direction and scope over noisy or vague issue prose (deciding from `PRD.md` first and adapting aligned goals instead of unnecessarily escalating), allows read-only triage, and sets `build_authorized: false` (emitting one `[APPROVAL]` card without spending a planner slot) on external-author issues until a trusted maintainer posts an explicit approval (`autopilot: approve`, `/approve`, or an `A`/`B`/`C` reply) bound to the current issue title and body. `watch` also fetches merged pull requests fail-closed (including merged fork PRs), persists observed merged links across relists, and includes them in `dependency_states` and triage context so merged work triggers re-decision instead of a duplicate rebuild. Before any pull request can ship, `watch` requires its own watcher-executed cross-family review record (`watcher_reviewed_sha == head_sha` and `watcher_review_verdict == "SHIP"`, injected from watcher state so proof-only repairs on the same `head_sha` combine builder proof with the watcher verdict and workers cannot self-sign merges). A worker exit record with `preflight_blocked: true` (including low disk or `policy_unavailable`) is treated as a transient host pause that cleans the lease and refunds build, repair, and review attempt counters. `repair_rounds` is bounded across watcher-driven repair commits up to `policy.max_repair_rounds` and resets only when the PR passes green with a valid receipt or when an external push advances a parked PR past `repair_parked_sha`. After a `REQUEST_CHANGES` review, if a same-SHA repair updates builder receipt proof (`proof_sha` changes), the watcher invalidates the prior `REQUEST_CHANGES` record so a fresh cross-family review runs before shipping. Explicit maintainer approval directives (`autopilot: approve`, `/approve`, or `A`/`B`/`C`) must appear as a standalone unquoted line outside fenced code blocks posted at or after `issue.updated_at` and are persisted per issue bound strictly to the current title and body hash (surviving label/PRD changes but revoking immediately on title/body edits). Per provider (`claude` or `codex`), `watch` checks `is_cloud_accounts_active(env, None, Some(provider))` (honoring `PDD_STATE_DIR`, `enrolled`, and per-provider enrollment, or explicit `PDD_AUTOPILOT_USE_PDD_WRAPPERS`) and invokes `pdd claude` / `pdd codex` only for providers enrolled in the account pool while falling back to the standalone CLI for non-pooled providers. When `--shadow-prd PATH` is passed with `--shadow`, shadow policy validation evaluates the candidate `PATH` against the `PRD.md` token budget instead of the existing base `PRD.md`. If work remains pending with zero progress for `2` hours, `watch` records `stalled` and writes one alert card.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| `watch.lock` is already held by another watcher for the same repo | `"already running"` message and exit `0` | Exits immediately without touching leases or spawning workers |
| Base policy (`WORKFLOW.md` or `PRD.md` > `5000` tokens) fails `check_policy` | Policy violation summary in status/JSON | Dispatches zero actions until a human merges a valid base policy |
| GitHub returns `304 Not Modified` | Cached snapshot reused, `0` AI calls when settled | Runs `plan_tick` on cached snapshot and sleeps until next tick |
| Hosted Prompt Interpreter returns exit `4` / `access_ineligible` | Single breaker alert card recorded once | Pauses hosted-dependent work, allows unchanged-contract bugs, probes with backoff |
| A worker dies via `SIGKILL` or reboot | Lease lock is released by the kernel without an exit record | Next tick settles lease as crashed and resumes in the kept worktree (up to attempt `3`, then parks) |
| `--uninstall` runs while workers are active | Supervisor unit removed and stopped (`KillMode=process`) | Running workers continue to completion untouched |
| `--shadow-prd` passed without `--shadow` | Usage error and exit `2` | Refuses to read non-base PRD outside shadow mode |

## Check on a real machine

1. Run a local chaos suite using a real bare Git repository, a fake `gh` CLI backed by JSON state, and scripted mock agent CLIs: inject `SIGKILL` after lease write, spawn, commit, push, PR creation, receipt, comment, and merge, start a duplicate watcher, wipe local state, advance `main` concurrently, and trigger exit `4` — verify identical final GitHub state to the fault-free run, `0` swallowed issues, `0` duplicate PRs, and `0` killed live workers.
2. Install and restart the generated systemd user unit (`Type=exec`, `KillMode=process`, `OOMPolicy=continue`) on Linux while a worker holds a lease lock, confirming the worker survives `systemctl --user restart` untouched.
3. Run `pdd autopilot watch --shadow --once` against repositories with `>100` open issues, confirming full pagination fetches every issue with `0` GitHub writes and exact state accounting summing to the total.
