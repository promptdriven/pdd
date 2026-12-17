# Hint when a PDD wrapper flag appears after wrapped tool flags

As a developer launching Codex, Claude, or Antigravity through `pdd`, I want a one-line stderr hint when the wrapped tool fails because I put a PDD wrapper flag after tool flags, so that I immediately know to place PDD flags first.

## Acceptance criteria

1. **codex-account-hint** When `pdd codex --dangerously-bypass-approvals-and-sandbox --account team-a` or `--account=secret-label` exits with code 2, the hint is `Hint: put --account <label> right after pdd codex, before codex flags.` without echoing `team-a` or `secret-label`.
2. **claude-credit-hint** When `pdd claude --print --no-credits` or `pdd claude --model opus --allow-credits` exits with code 1, the hint names `pdd claude` and the misplaced flag (`Hint: put --no-credits right after pdd claude, before claude flags.` or `Hint: put --allow-credits right after pdd claude, before claude flags.`).
3. **agy-flag-hint** When `pdd agy --conversation c-42 --pdd-help` or `pdd agy --conversation c-42 --account team-a` exits with code 1, the hint names `pdd agy` and the misplaced flag (`Hint: put --pdd-help right after pdd agy, before agy flags.` or `Hint: put --account <label> right after pdd agy, before agy flags.`).
4. **successful-exit** When the wrapped tool exits with code 0 even though `--account team-a` appeared after tool flags, no hint is produced.
5. **after-separator** When a PDD wrapper flag appears after `--` (such as `pdd codex -- --account team-a`, `pdd codex --full-auto -- --no-credits`, or standalone `pdd-codex --no-credits -- --account team-a`), no hint is produced on non-zero exit.
6. **leading-or-lookalike** When PDD wrapper flags are already in leading position before tool flags (such as `pdd codex --account team-a --full-auto`) or only a lookalike flag (`--account-id`) is forwarded, no hint is produced on non-zero exit.

## What must not change

- PDD wrapper flags (`--account`, `--allow-credits`, `--no-credits`, `--pdd-help`) are still parsed only in leading position (`pdd <tool> [PDD_FLAGS...] [TOOL_ARGS...]`).

## Rules to check

- The hint never prints on exit 0, never echoes the value passed to `--account` or `--account=`, and never triggers for tokens after `--`. Forbidden: parsing wrapper flags out of tool arguments or leaking secret values into stderr hints.
