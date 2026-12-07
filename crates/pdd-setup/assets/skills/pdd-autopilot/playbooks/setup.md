# Setup — one-minute personal profile

Goal: write `~/.config/pdd-autopilot/profile.md` once per person and machine. It holds personal choices only. Repository rules live in that repository's `WORKFLOW.md`.

## 1. Detect, then ask only what you cannot detect

Probe first. Each probe is read-only:

```sh
for c in codex claude agy cursor-agent gemini pdd herdr gh jq; do command -v "$c" >/dev/null && echo "have $c"; done
gh auth status
```

Then ask the person in one batch, with the detected value as the **bold default**. Reply `ok` keeps every default.

1. **CLI** — `codex` | `claude` | `agy` | `pdd codex` | `pdd claude` | `pdd agy` | `cursor`. The `pdd <agent>` forms run the agent through a PDD Cloud team account.
2. **Runner** — how a Lead starts owners and review lanes:
   - `subagents` — the host's native subagents (default when the host has them).
   - `herdr` — one pane per owner, when `herdr` is on `PATH`.
   - `exec` — headless subprocesses such as `codex exec`, `claude -p`, or `agy` with a prompt file.
3. **Model ladder** — three rungs, cheapest first. Owners start on `default`. The review swarm steps up after a bad round.
4. **Mode ceiling** — `observe` (a person merges) or `auto`. Autopilot lands a PR only when this value **and** the trusted `WORKFLOW.md` on `origin/<base>` both say `auto`.
5. **Reviewer family** — a model family other than the builder's, used for the blind audit lane.
6. **Notify** (optional) — the *name* of an environment variable that holds a webhook URL. Never store the URL itself in the profile.

## 2. Write the profile

```markdown
# pdd-autopilot profile
cli: codex
runner: subagents
ladder:
  fast: <cheap model or effort level>
  default: <normal model or effort level>
  strong: <strongest model or effort level>
reviewer_family: <family different from the builder>
mode: observe
notify_env: PDD_AUTOPILOT_WEBHOOK
state_root: ~/.local/state/pdd-autopilot
```

`state_root` holds run stores (`preferences.md`, `units.tsv`, `ledger.tsv`, `decisions.tsv`, `gates.md`). It must be outside every repository.

## 3. Check it

- Start one read-only helper with the chosen runner and ask it to print `git rev-parse origin/<base>`. If that fails, fix the runner before any real run.
- When `pdd` is installed, run `pdd --version` and `pdd doctor`. When the repository is a PDD repo and `pdd setup` has not run, suggest it once.
- Do not edit the repository. Setup touches only `~/.config/pdd-autopilot/` and `state_root`.
