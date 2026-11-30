# Compiled Story checks

Runs approved Story scenarios directly against compiled project code over `cli`, `http`, and `mcp` transports with zero AI or interpreter calls. Validates local preflight admission, enforces simulated versus real port boundaries, grades all 16 official check operators with exact `BigInt` precision, and persists local code-test reports.

## Dependencies

- [Runtime seam](runtime-seam.prompt.md#public-contract) supplies Story selection, source boundaries, scenario shape, entry parsing, schema checks, exact integer JSON parsing/serialization, and workspace access rules.
- [Short scenario compiler](scenario-compile.prompt.md) compiles Short JSON and omitted-`criteria` scenarios to `program-scenario.v1`.
- [Test ergonomics](test-ergonomics.prompt.md) supplies `classifyTargetedScenarioCriteria`.
- [Code target binding resolver](code-binding.prompt.md) resolves unified `pdd.json` and interface bindings.
- [Local code check evaluator](code-checks.prompt.md) grades checks and resolves `$step_result` references.
- [Language-agnostic code transports](code-transports.prompt.md) executes `cli`, `http`, and `mcp` steps.

## Domain decisions

### Discovery, preflight, and bindings

```mermaid
flowchart TD
  D["Discover and select Stories"] --> P["Batched local preflight"]
  P --> B["Resolve unified binding"]
  B --> M{"Port mode?"}
  M -- "sim" --> G["Guard world, sim, calls"]
  M -- "real" --> X["Run CLI, HTTP, or MCP"]
  G --> X
  X --> C["Grade checks with BigInt"]
  C --> R["Persist report and exit"]
```

- Discover scenarios via workspace and Git-visible source rules, resolving path selections from `root` before selecting at the Git root; never follow source or output symlinks outside the workspace.
- Batch local preflight into one `preflight({ root, found, selected, allowMissingInterfaces: true })` pass covering selected scenarios and same-Story siblings, memoizing sibling criterion checks by scenario path so multi-scenario Stories scale linearly (`O(K)`) rather than `O(K^2)`.
- Apply ordinary local preflight per scenario (Story identity, partial scenarios, prompt status/prose hash, schema validity, actual criterion texts/coverage, input schemas); malformed, incomplete, stale, or inaccessible scenarios are `not run`. Reconcile split scenarios via `classifyTargetedScenarioCriteria`.
- Admit missing interfaces for plain-Markdown prompts (`allowMissingInterfaces: true`); native-only interfaces stay `not run` with their declared reason. Directory selections include untested Stories beneath that directory once as `not run`; explicitly named untested Stories exit `2`.
- Resolve unified bindings (`code.targets`, `code.entries`, CLI shorthand `code.commands` for plain-Markdown prompts, and embedded `entry.implementation` preserving embedded authority over `code.commands` and rejecting kind mismatches against `cli` convention interfaces).
- Execute every command with `shell: false`. Recognized `kind: "door"` bindings report honest `not run` (`Door target execution requires a scenario kernel door runtime.`) until a door kernel runtime is attached.

### Transports, grading, and port modes

- Execute `cli`, `http` (managed `{port}`/`PORT` server with `ready` probe and `finally` shutdown, or pre-running `url`), and `mcp` (stdio JSON-RPC 2.0 `initialize` + `tools/call`) steps; manage `http` and `mcp` sessions once per `(binding, cwd)` per scenario and close them in `finally`.
- Resolve nested `$step_result` references in `step.input` from prior completed non-error step results within the same scenario.
- Grade all 16 official operators (`equals`, `not_equals`, `one_of`, `all_in`, `contains`, `not_contains`, `equals_ignore_case`, `exists`, `count`, `at_least`, `at_most`, `lt`, `lte`, `gt`, `gte`, `integer_relation`), `json_path`, and `ref_target`/`ref_path` with exact `BigInt` precision and real measured `actual` values.
- For plain-Markdown steps without an explicit `http` or `mcp` binding, validate CLI input shape and CLI result pointers (`/stdout`, `/stderr`, `/exit_code`, or `""`) before reporting a missing `pdd.json` command.
- `expected_error` steps stay `not run` on `cli` targets and grade against structured `error` responses on `http`/`mcp` targets; HTML DOM checks and unknown operators stay fail-closed `not run`.
- Effective port mode is CLI `ports` if given, else `binding.ports`, else `'sim'`:

| Port mode | Policy |
|---|---|
| `'sim'` (default) | Fail closed (`not run`) on non-empty or malformed `initial_world`, `simulation`, `simulation_overrides`, declared interface `resources`/`calls`, or `world`/`calls` checks |
| `'real'` (`--ports real`, opt-in) | Execute against real services; grade `result`, `error`, `input` normally; report `world` or `calls` checks as honest `status: "not run"` with reason when no bridge/observer is present (never faking a pass) |

- Step status: any failed check yields `failed`; else any `not run` check yields `not run` (retaining full `checks` so passed and `not run` checks stay visible); else `passed`.

### Reports, reuse, and exit codes

| Condition | Exit code |
|---|---|
| Known commit and every selected Story passed | `0` |
| Any failure, `not run`, or unknown commit | `1` |
| Empty selection or unknown or explicitly named untested Stories | `2` |

- JSON report and `.pdd/code-test/latest.json` carry `target: "code"`, `commit`, `dirty`, `ai_calls: 0`, optional `ports` (`"real"` when active), and `stories` in selection order (`{ story, status ("passed"|"failed"|"not run"), steps }`, each step `{ step_id, scenario?, status, reason?, checks? }`, omitting `scenario` for untested Stories).
- Serialize with `stringifyScenarioJson` (preserving `BigInt`). Guard `.pdd`, `.pdd/.gitignore`, `.pdd/code-test`, and `.pdd/code-test/latest.json` against symlinks and seed `.pdd/.gitignore` with `*\n` when absent.
- `executeCodeTestReport` returns `{ exit, report, runs, error, root, groups, found, selected }` in memory without printing or writing `.pdd/code-test/latest.json`, preserving exact `BigInt` values. `codeTestReport` stays synchronous with the same shape.
- `runs` lists runnable `cli` and `http` steps as `{ story, scenario, step_id, entry_path, operation, kind, binding, words, input, input_schema }`.

## Operations

Owned module: `src/compiled-test.mjs`. Inputs: `root` (working directory), `words` (Story selectors), `json` (JSON output), `ports` (`'sim'` default or `'real'`), writable `stdout`/`stderr`, and `spawn` (default `spawnSync`).

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `runCompiledTest` | `{ root, words, json, ports }`, `{ stdout, stderr, spawn }` (async) | Exit code (`0`, `1`, or `2`) | `executeCodeTestReport`, `writeLocalReport`, `stringifyScenarioJson` | None |
| `executeCodeTestReport` | `{ root, words, implementationRoot, dry, ports }`, `{ spawn }` (async) | `{ exit, report, runs, error, root, groups, found, selected }` | `preflight`, `classifyTargetedScenarioCriteria`, `loadCodeConfig`, `resolveCodeBinding`, `resolveStepInputRefs`, `runCliStep`, `createHttpSession`, `createMcpSession`, `evaluateCodeCheck` | None |
| `codeTestReport` | `{ root, words, implementationRoot, dry, ports }`, `{ spawn }` (sync) | `{ exit, report, runs, error, root, groups, found, selected }` | `preflight`, `classifyTargetedScenarioCriteria`, `loadCodeConfig`, `resolveCodeBinding`, `resolveStepInputRefs`, `runCliStep`, `evaluateCodeCheck` | None |
| `runCliStep` | Re-exported from `code-transports.prompt.md` | Same as `code-transports` | `runCliStep` | None |
| `writeLocalReport` | `root`, `parts`, `text`, `stderr` | Writes `.pdd/PARTS...` | None | Symlink or write error |
