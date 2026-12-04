---
kind: native-only
reason: Private atomic artifact files, bounded no-follow reads and append-only logs use local filesystem semantics.
---

# Native Autopilot run bundle

## Domain decisions

Keep stage inputs and handoffs local to a private run directory. Operators can inspect the evidence after a run. Redact secrets before saving text, JSON or event records.

## Boundary and operations

- `RunBundle::create` takes the environment, repository name and no-PR boolean. Resolve the root from `PDD_AUTOPILOT_RUNS_DIR`, then absolute `XDG_CACHE_HOME/pdd/runs`, then `HOME/.cache/pdd/runs`. Create a private unique run directory under a sanitized repository name. Expose its path and no-PR status.
- `write_text` and `write_json` take a relative path of normal components. Reject traversal, absolute paths and symlink directories or destinations. Write sanitized UTF-8 or structured JSON atomically to private files. Root handoffs use `issue.json`, `brief.md` and `verify-proof.md`.
- `stage_paths` takes a stage name consisting of ASCII alphanumerics, hyphens and underscores and returns the private stage directory. That directory holds `input.json`, `starter-prompt.md`, `agent.log` and `out.json`.
- `read_stage_out` reads only a bounded regular JSON object from the stage's `out.json`, returning no value on absence, invalid data or unsafe file type. Sanitize strings in the parsed document.
- Append redacted objects with an ISO-8601 `at` string to `events.jsonl`. In no-PR mode, record intercepted writes with an additional true `intercepted` field in `would-be-github-writes.jsonl`.

## Real-host verification

Exercise atomic writes, private permissions, traversal and symlink refusal on disk. Run a real CLI subprocess and verify that structured and textual handoffs and audit rows exclude its test secret.
