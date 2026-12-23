# Choose coding-agent timing telemetry privacy during setup

As a developer running `pdd setup`, I want a concise 1-line telemetry privacy choice (`recommended: on`) with clear opt-out persistence and zero hangs in non-interactive runs, so that I control anonymous coding-agent timing telemetry transparently from day one.

## Acceptance criteria

1. **interactive-enter-enables-and-syncs** During interactive first-time `pdd setup`, the prompt prints `Share anonymous active timing stats (never code, prompt text, or file names; recommended: on)? [Y/n] `; pressing Enter writes `{"enabled":true}` to `~/.pdd/telemetry.json`, sends `PUT /v2/runtime/telemetry-preferences` with `{"agent_timing_opt_out": false}` when signed in, prints `Coding-agent timing telemetry: on` and `pdd telemetry off`, and exits with code 0.
2. **interactive-no-persists-opt-out** Answering `n` during interactive first-time `pdd setup` writes `{"enabled":false}` to `~/.pdd/telemetry.json`, sends `PUT /v2/runtime/telemetry-preferences` with `{"agent_timing_opt_out": true}` when signed in, prints `Coding-agent timing telemetry: off` and `pdd telemetry on`, and exits with code 0 without marking setup incomplete for opting out.
3. **interactive-repeat-respects-saved-opt-out** Re-running interactive `pdd setup` when `~/.pdd/telemetry.json` already has `{"enabled":false}` does not re-prompt or overwrite the file, makes zero telemetry cloud requests, prints `Coding-agent timing telemetry: off` and `pdd telemetry on`, and exits with code 0.
4. **yes-and-noninteractive-preserve-existing-and-env** Running `pdd setup --yes` without a terminal never prints `[Y/n]` or writes `~/.pdd/telemetry.json`, makes zero telemetry cloud requests, keeps default `on` when unset, respects an existing `{"enabled":false}` file, and respects `PDD_TELEMETRY=0` precedence over default `on`.
5. **eof-and-update-never-overwrite-or-hang** Interactive `pdd setup` hitting EOF on stdin and `pdd setup --update` write nothing to `~/.pdd/telemetry.json`, make zero telemetry cloud requests, and exit with code 0.
6. **symlink-telemetry-fails-closed** Answering `n` during interactive `pdd setup` when `~/.pdd/telemetry.json` is a symlink fails closed with exit code 1, leaves the symlink target untouched, and makes zero telemetry cloud requests.

## Rules to check

- Non-interactive, `--yes`, CI, EOF, and `--update` runs never hang on stdin, never overwrite `~/.pdd/telemetry.json`, and never send telemetry cloud requests. Forbidden: calling `cloud.request` when not interactively saving a choice.
- Symlinked `~/.pdd/telemetry.json` is never followed on write. Forbidden: mutating the symlink target or calling `cloud.request` after a refused write.

```pdd-boundary
prompts/cli/doctor.prompt.md
prompts/cli/telemetry.prompt.md
```
