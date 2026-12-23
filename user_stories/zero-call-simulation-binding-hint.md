# Explain zero-call assertions for missing simulation bindings

As a Story author testing an operation with an external read that is skipped on a preset branch, I want local lint to explain how to assert zero calls when a branch must never call the dependency while still rejecting unbound required reads, so that I neither add fake bindings nor delete real port declarations.

## Acceptance criteria

1. **reject-unbound-omitted-branch** On the preset branch with `store.read` declared and its binding omitted (and no zero-call check), local lint rejects with `invalid-simulation-binding` and prints a hint naming `simulation`, `simulation_overrides`, `["calls", "store.read", "=", 0]`, warning to use it only when the Story forbids the call, and linking `stories.md#checks-and-transitions`.
2. **accept-explicit-zero-call-assertion** Keeping the `store.read` declaration, omitting its binding, and asserting `["calls", "store.read", "=", 0]` on the preset step passes local lint with zero missing-binding errors.
3. **reject-unbound-required-read** On the saved-value branch requiring one `store.read` call with the binding omitted, local lint rejects with `invalid-simulation-binding` and prints the updated hint (including when a peer prompt port such as `peer.remote.read` is missing).
4. **accept-bound-required-read** On the saved-value branch requiring one `store.read` call with a valid `store.read` binding supplied, local lint passes with zero missing-binding errors.

## Rules to check

- Validation rules for required external reads must stay strict. Forbidden: accepting an unbound required read or treating a conflicting zero-call assertion as waiving a positive call requirement.
