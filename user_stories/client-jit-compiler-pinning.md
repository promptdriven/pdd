# Pin and report effective Client JIT compiler model and reasoning effort

As a benchmark or prompt author running `pdd jit compile`, I want to pass an invocation-scoped `--model`, `--effort`, and opt-in `--strict-compiler`, and read requested vs independently observed model and reasoning effort in every receipt (distinguishing `generated`, `reused`, `failed`, and `unsupported` runs and separating reused artifact provenance from my current request), so that model or effort drift is auditable without extra model calls or leaking private data across the blind compiler boundary.

## Acceptance criteria

1. **cli-flags-and-guards** `jit_request_for_plan` forwards `--model`, `--effort`, and `--strict-compiler` on `pdd jit compile`, preserves omitted defaults when absent, and rejects blank or whitespace/control-character `--model` or `--effort` with `invalid_jit_args` before any Node lookup.
2. **default-and-matching-compile** `evaluate_compiler_receipt` keeps `requested_model: null` and `requested_effort: null` when omitted, records independently observed model and effort separately, and returns `accepted: true`, `outcome: "generated"`, `verified: true`, `mismatch: false` when explicit model and effort match observed values.
3. **mismatch-and-missing-metadata** `evaluate_compiler_receipt` normalizes unobservable values to `"unknown"`, allows ordinary mode (`strict: false`) while honestly flagging `verified: false` or `mismatch: true`, and rejects mismatched (`error_code: "compiler_mismatch"`) or unverified (`error_code: "compiler_unverified"`) runs when `strict: true`.
4. **unsupported-and-failed-runs** `evaluate_compiler_receipt` returns `accepted: false`, `outcome: "unsupported"`, `error_code: "unsupported_compiler_setting"` for unsupported settings and `accepted: false`, `outcome: "failed"`, `error_code: "compiler_failed"` for failed compiles.
5. **reused-provenance-vs-caller-request** On `run_kind: "reused"` cache hits, `evaluate_compiler_receipt` keeps the reused artifact's `provenance` distinct from the current caller's `requested_model` and `requested_effort`, accepts in ordinary mode while flagging mismatch, and rejects in strict mode on mismatched or `"unknown"` provenance.

## Rules to check

- Never expose prompt text, approved vectors, credentials, account or session identifiers, local paths, or raw transcripts in compiler receipts.
- Unobservable model or effort must always be represented as `"unknown"`, never copied from the caller's requested values. Forbidden: treating `requested_model` as `observed_model` when metadata is missing.

```pdd-boundary
prompts/cli/client-jit-cli.prompt.md
```
