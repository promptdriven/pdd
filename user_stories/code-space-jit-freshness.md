# Track code-unit freshness and gate real-code dispatch

As a developer working in a multi-language repository with PDD, I want `@promptdriven/runtime-client` and `pdd jit status` to run verified local code only when it matches its prompt, dependencies, and Story, so that fresh units save AI calls while stale or unverified edits fall back to the hosted Prompt Interpreter.

## Acceptance criteria

1. **fresh-multilang-units-ready** When Rust unit "payments" (`prompts/payments.prompt.md`, `src/payments.rs`) has matching prompt, dependency-closure, code, and Story hashes, freshness classifies it as "ready" with route "real-code", reason "fresh", and `auto_verify_story` false, and dispatch on declared boundary "cli" with a matching live hash allows execution (`execute` true, route "real-code", `refusal_code` null, `stamped_ready` false).
2. **prompt-or-dependency-edit-flips-stale** Changing the prompt hash classifies "payments" as "stale" with reason "prompt-changed" and `auto_verify_story` false, changing the dependency-closure hash classifies it as "stale" with reason "dependency-stale" and `auto_verify_story` false, and dispatch refuses a "stale" unit (`execute` false, route "hosted-interpreter", `refusal_code` "stale-unit", `stamped_ready` false) even when `auto_verify_passed` is true.
3. **hand-edited-code-triggers-auto-verify** Changing only the code hash of JS unit "auth" (`src/auth.mjs`) classifies it as "unverified" with reason "code-changed" and `auto_verify_story` true; dispatch with `auto_verify_passed` true promotes and runs it (`execute` true, route "real-code", `refusal_code` null, `stamped_ready` true), while `auto_verify_passed` false refuses it (`execute` false, route "hosted-interpreter", `refusal_code` "verification-failed", `stamped_ready` false).
4. **prompt-only-unit-routes-to-interpreter** A unit with no owned code paths classifies as "prompt-only" with route "hosted-interpreter", reason "no-code", and `auto_verify_story` false, and dispatch refuses it (`execute` false, route "hosted-interpreter", `refusal_code` "no-code", `stamped_ready` false).
5. **pre-dispatch-guards-undeclared-and-hash-drift** Dispatch refuses undeclared boundary "http" when only `["cli"]` is declared (`execute` false, route "hosted-interpreter", `refusal_code` "undeclared-boundary", `stamped_ready` false), and refuses a "ready" unit whose live code hash differs from the expected code hash (`execute` false, route "hosted-interpreter", `refusal_code` "code-hash-mismatch", `stamped_ready` false).
6. **status-summary-isolates-stale-unit** Summarizing unsorted units "payments" ("stale", "rust", "prompt-changed"), "auth" ("ready", "js", "fresh"), and "orders" ("ready", "python", "fresh") with `real_code_calls_saved` 14 returns `total_units` 3, `ready_count` 2, `stale_count` 1, `unverified_count` 0, `prompt_only_count` 0, `real_code_calls_saved` 14, and units sorted `["auth", "orders", "payments"]`.

## What must not change

- A "stale" unit never executes local code or stamps itself ready, even if `auto_verify_passed` is true.
- An undeclared boundary or a last-moment live code hash mismatch never runs local code and always routes to "hosted-interpreter".
- Marking one unit "stale" never alters the "ready" state of unrelated units in `pdd jit status`.
