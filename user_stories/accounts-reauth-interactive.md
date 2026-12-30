# Show per-seat re-sign-in commands and offer interactive re-sign-in

As a developer with multiple owned Cloud seats needing re-authentication, I want `pdd accounts` to show each seat's exact `--replace` command and offer an interactive `[y/N]` prompt on TTYs, so that I can re-sign in immediately without copying commands by hand.

## Acceptance criteria

1. **multi-seat-replace-commands** `render_accounts_overview` with 2 unambiguous owned `reauth_required` seats (`maya-work`, `maya-home`) emits `pdd accounts add --provider codex --label maya-work --replace` and `pdd accounts add --provider codex --label maya-home --replace` (without `select an unambiguous seat`), keeps the single-line format for 1 owned seat, and caps more than 5 seats with `+1 more`.
2. **ambiguous-unsafe-and-borrowed-safe** `render_accounts_overview` falls back to `select an unambiguous seat in pdd accounts status before replacing` only for ambiguous duplicate-label or unsafe seats, still emits `pdd accounts add --provider codex --label maya-work --replace` for an unambiguous sibling seat, preserves deduplicated `Hint:` lines, and emits zero owner re-sign-in actions for borrowed-only seats.
3. **interactive-prompt-decline-exits-clean** `plan_interactive_reauth` on an interactive TTY (`stdin_is_tty: true`, `stdout_is_tty: true`) with 2 eligible owned `reauth_required` seats (`maya-work`, `maya-home`) sets `should_prompt: true` with `prompt_text: "Re-sign in 2 seats now (maya-work, maya-home)? [y/N] "`, and answering `n` or pressing Enter returns `accepted: false`, `progress_lines: []`, and `exit_code: 0`.
4. **interactive-prompt-accept-replaces-in-order** `plan_interactive_reauth` on an interactive TTY with 2 eligible owned `reauth_required` seats (`maya-work`, `maya-home`) and `answer: "y\n"` returns `accepted: true`, `eligible_seats` ordered `[maya-work, maya-home]`, and `progress_lines` `[1/2] Re-signing in maya-work (codex)...` and `[2/2] Re-signing in maya-home (codex)...`.
5. **non-interactive-and-borrowed-suppress-prompt** `plan_interactive_reauth` with non-TTY stdin/stdout, `json: true`, `quiet: true`, `verify: true`, or `CI=true` (or when only borrowed or ambiguous seats need sign-in) returns `should_prompt: false`, `prompt_text: null`, and `accepted: false`.

## Rules to check

- Borrowed seats and ambiguous or unsafe seats never receive executable `--replace` commands and never trigger the interactive re-sign-in prompt.
- Forbidden: emitting `--replace` without `--label`, or prompting on non-TTY, `--json`, `--quiet`, `--verify`, or `CI` runs.

```pdd-boundary
prompts/cli/accounts-overview.prompt.md
prompts/cli/secret-redaction.prompt.md
```
