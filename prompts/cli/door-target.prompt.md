---
kind: native-only
reason: The door transport manages a local subprocess and its private stdio pipes.
---

# Local door transport

Own `crates/pdd-runtime/src/compiled_test/door.rs`. Let the Rust compiled Story runner execute ordinary repository code against the Story's supplied input, state and simulated ports.

## Boundary and runtime contract

- Launch a repository's resolved `kind: "door"` command directly as argv in the implementation repository root. Use the runner environment overlaid with the binding's environment. Keep one child per scenario, with the command and environment established by the first runnable door step. Refuse a later door step with a different process configuration. Apply the binding's timeout in milliseconds to startup and each exchange, defaulting to 30 seconds. Stop and reap the child at the end of the scenario and on a broken exchange, including a timeout while writing.
- Exchange one UTF-8 JSON object per line. Preserve unquoted arbitrary-precision integers in both directions. The harness first sends an open object with `v: "pdd.door.v1"` and `hello: { calls: string[] }`. Use the Short scenario compiler’s call-target normalization for each name, in the context of the current step entry. Each name identifies a counter: `port.operation` for the entry prompt, `node.port.operation` for an explicit node, `internal:node` for an internal call, or a canonical JSON pointer under `/resources/` or `/internal/`.
- Each request has only `v: "pdd.door.v1"`, integer `id` starting at 1 and increasing per exchange, string `entry_path`, string `operation`, and JSON values `input`, `world`, and `simulation` (an open binding object). Start with the scenario's `initial_world`, or an empty object if absent. After a valid response use its world for the next door step, including a response with a domain error. Do not pass check, criterion, expected-error, or Story metadata.
- Build the effective simulation from scenario bindings, then eligible prompt mappings. A `fake.prompt` mapping replaces an existing binding and `http.prompt` or `port.prompt` supplies a missing binding. Next apply the step's ordered `simulation_overrides` array by operation, or step-level `simulation` when no array exists. Forward binding data only, excluding override review metadata.
- A reply contains the matching integer `id`, exactly one of `result` (any JSON value) or `error` (an open object with string `code` and `message`), `world` (any JSON value), and `calls` (array of names, one per event). Count events for that step and map the declared names to canonical check pointers in the entry's context. Supply a zero counter for every known name with no events. Aggregate checks count the number of positive counters via the existing grader. A missing counter is unavailable, including in a reference operand. Call ownership comes from the harness's names.
- The compiled Story runner evaluates the reply using existing result, world, calls and error checks. For door observations, `contains` and `not_contains` check substrings and exact array members. `contains` also checks object keys. An object always fails `not_contains`. A string expected error code must equal the reported code. A transport failure is never a domain error that can satisfy a Story.

## Error mapping and real-host verification

- Refuse unavailable commands, wrong handshake or reply IDs, malformed replies, premature exit, undeclared call events and timeouts with a diagnostic. Fail the affected step and do not continue a broken door exchange with stale world. For a check on an unknown counter report `not run` with the diagnostic `unknown call target <name>: not in the harness call list`.
- Verify across real Python and Node child processes using sequential steps, large integer input and world, saved replies, an undeclared event, an unknown check, and process failure. Compare the released and candidate package on real repository Stories.

## Dependencies

- [Code target binding resolver](code-binding.prompt.md) supplies validated command argv, timeouts and environment.
- [Local code check evaluator](code-checks.prompt.md) supplies check semantics after PDD has obtained observations.
- [Short scenario compiler](scenario-compile.prompt.md) normalizes authored calls targets to check pointers.
