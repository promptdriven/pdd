# Setup — one-minute personal profile

Goal: write a personal profile once per person and machine. It holds personal choices only. Repository rules live in that repository's `WORKFLOW.md`.

- **Location:** the file that `PDD_AUTOPILOT_PROFILE` names, or `~/.config/pdd-autopilot/profile.md`. Use the variable for sandboxes, CI, and test runs, so they never touch machine-wide config.
- **Setup is optional.** Without a profile, Autopilot runs with the safe defaults in `SKILL.md` (Step 0): `observe` mode and `same-family` review. Nothing lands without a person. Headless runs never wait for these questions.

## 0. Check the `pdd` version first (only when `pdd` is installed)

Use `pdd` **0.1.66 or newer** with this skill. Older `pdd` releases treat `pdd-autopilot` as a retired skill: `pdd setup`, `pdd doctor` fixes, and the automatic skill sync that runs on normal `pdd` commands remove it.

```sh
pdd --version          # must print 0.1.66 or newer
pdd update             # when it is older
```

When `pdd` stays older than 0.1.66, do not run `pdd` commands on this machine during Autopilot runs. Use the plain fallbacks in each playbook instead. When `pdd` is not installed, skip this step.

## 1. Detect, then ask only what you cannot detect

Probe first. Each probe is read-only:

```sh
for c in codex claude agy cursor-agent gemini pdd herdr gh jq; do command -v "$c" >/dev/null && echo "have $c"; done
gh auth status
```

Then ask the person in one batch, with the detected value as the **bold default**. Reply `ok` keeps every default.

1. **CLI** — `codex` | `claude` | `agy` | `cursor-agent` | `gemini` | `pdd codex` | `pdd claude` | `pdd agy`. The `pdd <agent>` forms run the agent through a PDD Cloud team account.
2. **Runner** — how a Lead starts owners and review lanes:
   - `subagents` — the host's native subagents (default when the host has them).
   - `herdr` — one pane per owner, when `herdr` is on `PATH` and the person wants panes.
   - `exec` — headless subprocesses such as `codex exec`, `claude -p`, or `agy` with the prompt on stdin.
3. **Model ladder** — three rungs, cheapest first. Owners start on `default`. The review swarm steps up after a bad round.
4. **Mode ceiling** — `observe` (a person merges) or `auto`. Autopilot lands a PR only when this value **and** the trusted `WORKFLOW.md` on `origin/<base>` both say `auto`.
5. **Reviewer CLI** — a read-only command from a **different model family** than the builder, for the blind audit lane. Native subagents run only the host's own family, so with a `reviewer_cli` Lane 3 shells out to this command. Examples:
   - `codex exec --sandbox read-only --ephemeral --color never -`
   - `claude -p --permission-mode plan --tools Read,Glob,Grep`
   - `agy --input-format text --mode plan --sandbox`

   When only one vendor CLI is installed, set `reviewer_cli: none`. Lane 3 then runs as a fresh, clean-context, read-only native subagent (or subprocess) of the same family, and its verdict is marked `same-family`. A `same-family` verdict never lands a PR: the PR stops at merge-ready for a person.
6. **Notify** (optional) — the *name* of an environment variable that holds a webhook URL. Never store the URL itself in the profile.

## 2. Write the profile

Write it to `$PDD_AUTOPILOT_PROFILE` when that variable is set, otherwise to `~/.config/pdd-autopilot/profile.md`.

```markdown
---
cli: codex
runner: subagents
reviewer_cli: claude -p --permission-mode plan --tools Read,Glob,Grep
reviewer_family: anthropic
ladder:
  fast: <cheap model or effort level>
  default: <normal model or effort level>
  strong: <strongest model or effort level>
mode: observe
notify_env: PDD_AUTOPILOT_WEBHOOK
state_root: ~/.local/state/pdd-autopilot
---

# pdd-autopilot profile
```

`state_root` holds run stores (`preferences.md`, `units.tsv`, `ledger.tsv`, `decisions.tsv`, `gates.md`, and each Lead's `lead-handoff.md`) and the triage cache. It must be outside every repository and must persist: never a temporary or agent-session folder (`/tmp`, `$TMPDIR`, a scratchpad).

## 3. Check it

- Start one read-only helper with the chosen runner and ask it to print `git rev-parse origin/<base>`. If that fails, fix the runner before any real run.
- Run `echo 'Reply with the word ready.' | <reviewer_cli>` once. If it fails, fix it or set `reviewer_cli: none`.
- When `pdd` is 0.1.66 or newer, run `pdd doctor`. In a PDD repo where `pdd setup` has not run, suggest it once.
- Do not edit the repository. Setup touches only `~/.config/pdd-autopilot/` and `state_root`.
