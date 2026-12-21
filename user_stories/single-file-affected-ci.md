# Single-file scenarios with smart affected CI scoping and negative-probe retention

As a developer iterating in Prompt Space before Code Space catches up, I want to keep one single `tests/<name>.json` file per Story (with smart `--affected` CI scoping, optional 1-line inline `"target": "prompt"`, and `dropped-negative-probes` lint protection), so that Prompt-Space PRs never require `.delta.json` companion files or falsely fail unchanged Code-Space modules.

## Acceptance criteria

1. **prompt-only-skips-code-ci** When a PR changes only prompts, Stories, and `tests/orders.json` (zero implementation code files), `planAffectedCiScope` returns `mode: "prompt-only"`, `run_prompt_space: true`, `run_code_space: false`, and `selected_code_scenarios: []`.
2. **code-pr-scopes-to-changed-module** When a PR changes only `src/billing.ts` (owned by `prompts/billing.prompt.md`), `planAffectedCiScope` returns `mode: "code-affected"` with `selected_code_scenarios: ["tests/billing.json"]`, leaving `tests/orders.json` untouched; changing `pdd.json` or an unowned code file falls back to `mode: "code-full"`.
3. **inline-prompt-target-compiles-wire-clean** Inside a single `tests/orders.json`, `compileScenario` accepts optional inline `"target": "prompt"` on a step, records its ID in `prompt_only_steps`, strips `"target"` from the hosted `doc` step payload, and rejects unknown `"target"` values (such as `"code-only"`) offline with `invalid-document`.
4. **code-runner-skips-prompt-only-steps** `plan_code_scenario_steps` keeps untagged steps in `runnable_step_ids`, skips inline `"target": "prompt"` steps into `skipped_prompt_only_ids` (`skipped_prompt_only: 1`, `eligible_for_code_record: false`, `empty_exit_code: 0`), and skips all steps cleanly with `empty_exit_code: 0` in `"prompt-only"` mode.
5. **detect-dropped-negative-probes** When editing `tests/vault.json` deletes the negative checks (`error` and `calls = 0`) for surviving criterion `"deny-traversal"`, `check_negative_probe_retention` emits a `dropped-negative-probes` error naming `"deny-traversal"`.
6. **keep-retained-or-removed-criteria-clean** Keeping at least one negative probe on `"deny-traversal"` (or removing a retired criterion from `surviving_criteria`) emits zero `dropped-negative-probes` findings.

## Rules to check

- Stories stay in one single `tests/<name>.json` file with zero `.delta.json` companion files. Forbidden: falsely failing unrelated Prompt-Space-only modules during a Code PR or silently leaking `"target"` onto the hosted wire schema.
- Existing negative and security probes on surviving Story criteria cannot be silently deleted during edits. Forbidden: returning zero findings when all negative probes for a surviving criterion disappear.
