# Native scoped upload recovery

Own `crates/pdd-runtime/src/client/recovery.rs`. Submit a captured source with its job request and, when necessary, repair the upload after an interpreter refusal.

## Domain decisions

- Retain the initial HTTP response, the request identifier, and any pending repair state for a scoped job. Generic HTTP responses carry only transport data.
- When a hosted lint or check submission loses its response body after acceptance, keep the request identifier and pending repair state for the caller. Recover by polling the same run for its JSON result. If the run is missing, keep the original interruption and include the lookup failure. Live command callers manage their own polling and command service together.
- After an immediate refusal or a terminal job result that matches the original request, collect all named missing dependencies. Use structured refusal paths where available and recognize the interpreter's appearance-file diagnostics. Let source capture enforce repository visibility, workspace policy, safe paths, regular UTF-8 files, and the exclusion of already uploaded files and the live command manifest.
- When at least one dependency can be added, submit one replacement with all accepted paths, the recomputed source hash and provenance, and a fresh request identifier. Preserve the request's other job options. Use the replacement's result and identifier. Stop after the replacement even if it names more missing dependencies.
- When no file can be added, preserve the initial result. A pending repair observes the caller's deadline. Live command callers own re-registration and can use the same collection of missing dependencies before resubmitting.
