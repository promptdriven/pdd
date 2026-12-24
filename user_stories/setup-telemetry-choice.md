# Choose coding-agent timing telemetry privacy during setup

As a developer running `pdd setup`, I want a concise 1-line telemetry privacy choice (`recommended: on`) with accurate wording, safe account-opt-out preservation, and zero hangs in non-interactive runs, so that I control coding-agent timing telemetry transparently from day one.

## Acceptance criteria

1. **interactive-enter-enables-locally-without-cloud-override** During interactive first-time `pdd setup`, the prompt prints `Share active coding-agent timing stats (never code, prompt text, or file names; recommended: on)? [Y/n] ` (never claiming the stats are anonymous); pressing Enter writes `{"enabled":true}` locally to `~/.pdd/telemetry.json`, makes zero PDD Cloud PUT requests so an account-wide opt-out is never undone, prints `Coding-agent timing telemetry: on` and `pdd telemetry off`, and exits with code 0.
2. **interactive-no-persists-and-syncs-opt-out** Answering `n` during interactive first-time `pdd setup` writes `{"enabled":false}` to `~/.pdd/telemetry.json`, sends `PUT /v2/runtime/telemetry-preferences` with `{"agent_timing_opt_out": true}` when signed in, prints `Coding-agent timing telemetry: off` and `pdd telemetry on`, and exits with code 0 without marking setup incomplete for opting out.
3. **interactive-repeat-and-concurrent-save-preserve-opt-out** Re-running interactive `pdd setup` when `~/.pdd/telemetry.json` already has `{"enabled":false}` does not re-prompt or overwrite the file and makes zero cloud requests; calling `apply_telemetry_preference` with `only_if_unset: true` when `{"enabled":false}` already appeared on disk preserves `{"enabled":false}` with `preserved_existing: true` and zero cloud requests.
4. **env-disable-yes-and-noninteractive-never-prompt-or-write** Running `pdd setup` with `PDD_TELEMETRY=0` (even interactively) or running `pdd setup --yes` without a terminal never prints `[Y/n]` or writes `~/.pdd/telemetry.json`, makes zero telemetry cloud requests, keeps default `on` when unset, respects an existing `{"enabled":false}` file, and respects `PDD_TELEMETRY=0` precedence.
5. **eof-and-update-never-overwrite-or-hang** Interactive `pdd setup` hitting EOF on stdin and `pdd setup --update` write nothing to `~/.pdd/telemetry.json`, make zero telemetry cloud requests, and exit with code 0.
6. **symlink-telemetry-fails-closed** Answering `n` during interactive `pdd setup` when `~/.pdd/telemetry.json` is a symlink fails closed with exit code 1, leaves the symlink target untouched, and makes zero telemetry cloud requests.

## Rules to check

- First-time `pdd setup` Enter/`y`, `PDD_TELEMETRY=0`, non-interactive, `--yes`, CI, EOF, `--update`, and `only_if_unset` collisions never undo an account-wide opt-out. Forbidden: calling `cloud.request` on Enter/`y`, on `PDD_TELEMETRY=0`, on `--yes`/EOF/`--update`, or when `only_if_unset: true` finds an existing saved boolean.
- Symlinked `~/.pdd/telemetry.json` is never followed on write. Forbidden: mutating the symlink target or calling `cloud.request` after a refused write.

```pdd-boundary
prompts/cli/doctor.prompt.md
prompts/cli/telemetry.prompt.md
```
