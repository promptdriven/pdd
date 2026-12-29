# Combine indexed fixture reads with port writes on one resource prefix

As a Story author testing two directly entered modules that share one external store prefix, I want exact-argument reads and raw-argument write logs to compile cleanly together while conflicting resource kinds return actionable guidance before upload, so that I keep exact read refusal and audit logging without renaming resource prefixes.

## Acceptance criteria

1. **mixed-indexed-and-port-write** Compiling a two-module scenario with top-level `prompts/router.prompt.md` and step-level `prompts/gate.prompt.md` that binds `remote_store.read_doc` as indexed `fixture.lookup` (with `world_pointer` `/read_doc_calls` and `call_index` `1` for `doc-1` plan) and `remote_store.revoke_tokens` as `port.write` (with `world_pointer` `/revocation_log`) succeeds with `refusal` `null`, preserving the read case, write log binding, step-level `entry_path`, and zero-call guard.
2. **refuse-unindexed-fixture-with-port-write** Compiling the same two-module scenario when `remote_store.read_doc` omits `world_pointer` and `call_index` leaves `doc` unchanged (`changed` `false`) and returns `invalid-simulation-binding` at `simulation.remote_store.read_doc` naming `remote_store.revoke_tokens` and `remote_store`, and advising `world_pointer` and `call_index` for indexed `fixture.lookup` or separate resource prefixes.
3. **refuse-disjoint-non-fixture-kinds** Combining `blob.read` on `remote_store.read_doc` with `port.write` on `remote_store.revoke_tokens` leaves `doc` unchanged (`changed` `false`) and returns `invalid-simulation-binding` at `simulation.remote_store.read_doc` advising separate resource prefixes or matching simulation action families without suggesting `call_index`.
4. **canonical-v1-mixed-conflict** A canonical `prompt-runtime.program-scenario.v1` scenario with explicit `criteria` that pairs unindexed `fixture.lookup` on `remote_store.read_doc` with `port.write` on `remote_store.revoke_tokens` returns `invalid-simulation-binding` at `simulation.remote_store.read_doc` with `changed` `false`.
5. **allow-separate-prefixes-unindexed** Moving the unindexed `fixture.lookup` read to `remote_docs.read_doc` while keeping `remote_store.revoke_tokens` as `port.write` compiles cleanly with `refusal` `null`.

## What must not change

- Existing indexed `fixture.lookup` missing-`call_index` refusals still fire before resource-kind conflict checks.
- Exact-argument read cases, `/revocation_log` write bindings, and zero-call guards remain intact in compiled output.
