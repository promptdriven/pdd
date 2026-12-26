# Honor configured Try budgets above 1,000

As a developer using a Prompt Interpreter configured to allow longer Try sessions, I want `pdd` to forward explicit Try `--max-calls` values above `1000` (up to `10000`) and `--auto-rollover` on `--serve` while keeping Check limits unchanged, so that longer Try sessions are not blocked locally by the CLI parser.

## Acceptance criteria

1. **try-accepts-above-1000** Explicit Try budgets `1000`, `1001`, `2000`, and `10000` pass `validate_max_calls_budget` with `ok: true`, `ceiling: 10000`, and `exit_code: 0`.
2. **try-rejects-out-of-range** Explicit Try budgets `0` and `10001` are rejected locally against ceiling `10000` with `ok: false`, `error_code: "invalid_max_calls"`, and `exit_code: 2`.
3. **check-ceiling-unchanged** Check (`mode: "check"`) and remote lint (`mode: "lint"`) keep ceiling `1000`, accepting `1000` and rejecting `1001` with `error_code: "invalid_max_calls"` and `exit_code: 2`.
4. **headless-call-above-1000** `plan_headless_call` accepts `max_calls: 2000` (`ok: true`, `exit_code: 0`) and rejects `max_calls: 10001` (`error_code: "invalid_max_calls"`, `exit_code: 2`).
5. **auto-rollover-requires-serve** `--auto-rollover` is forwarded on Try `--serve` (`forward_auto_rollover: true`, `exit_code: 0`) and rejected without `--serve` (`error_code: "auto_rollover_requires_serve"`, `exit_code: 2`).

## Rules to check

- Explicit Try budgets above `10000` or below `1` fail locally before contacting the interpreter. Forbidden: accepting `0` or `10001` in Try or headless `--call`.
- Check and remote lint ceilings stay `1..1000`. Forbidden: raising `mode: "check"` or `mode: "lint"` above `1000`.

```pdd-boundary
prompts/cli/runtime-seam.prompt.md
```
