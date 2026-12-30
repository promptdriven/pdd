# Build frequently used prompts without losing local edits

As a developer iterating on a billing tool, I want PDD to verify generated code separately so that I can keep working and review changes to my files.

## Acceptance criteria

1. **build-on-use** In PDD, first builds and stale rebuilds wait for 3 distinct local runs of the same revision and 30 quiet seconds. Cross-user hints are advisory. `pdd jit compile` starts immediately with my model and effort.
2. **protect-work** Code-only edits queue reverse sync. Conflicts, offline, `--no-jit`, `--interpreter-only`, `interpret-only`, parity checks, the off-switch and the spend cap prevent background generation.
3. **share-build** Even 200 agents share one build. CI and swarms only consume the cache by default. A teammate verifies committed code once locally with zero AI calls before reuse.
4. **edit-copy** Build in a temporary copy including uncommitted changes, limiting builder reads to that copy while allowing standard system/toolchain bins like `/usr/local/bin` (even alongside `/usr/local/src`) and blocking sibling user project roots. Match the project's own language and reject a foreign language, key `pdd.json` by the exact prompt path with `build` and `command`, keep the ownership header on prompt-owned files (and omit it on existing shared files like `src/lib.rs`), edit existing code from the exact prompt diff unless I request `--fresh`, ask before installing packages and reuse Interpreter answers on retry.
5. **stop-safely** A failed Story reaching the selected prompt directly or transitively, strict parity mismatch or edit to a file owned by another prompt leaves my files untouched and prevents automatic retries of that revision. Cancel on prompt edits. Concurrent edits to prompts, contracts, targets or helpers cause a conflict without writes.
6. **review-diff** After all Stories reaching the selected prompt directly or transitively and strict parity pass — without being blocked by unrelated prompts that have no code yet — add new files in place. Save edits to existing files including shared files like `src/lib.rs` and `pdd.json` outside Git until I accept them. Only matching installed code gets a usable local receipt.
