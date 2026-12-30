# Blind-consumer oracle audit

Tests a repository strictly as an external consumer by materializing a read-only sandbox that contains only public deliverables, probing live endpoints or CLIs black-box, and gating blocking findings with executable reproducers (`pdd audit --blind`).

When the same context writes both prompts or code and the test suite, self-authored green suites can still miss cross-channel data leaks, cold-start timeouts, missing advertised routes or CLI commands, and hardcoded preview fixtures. Mechanically excluding internal code, private tests, prompts, and Git history from the auditor workspace catches consumer-visible blind spots that insider suites overlook.

**In short**
- Starts when a person or check runs `pdd audit --blind` (with optional `--dry-run`, `--export-bundle PATH`, `--base REF`, `--endpoint URL`, `--mcp-url URL`, `--cli-bin PATH`, `--inject-canaries`, `--cold-start-sla-ms MS`, `--require-repro`, `--provider`, `--model`, `--effort`, and `--json`).
- Limits: `--cold-start-sla-ms` accepts `1` to `300000` (default `5000`); `--timeout` accepts `1` to `120` minutes (default `5`); zero internal code, private tests, prompts, `.git`, secrets, or symlinks may enter the blind workspace.
- When it says no: missing `--blind`, bad flags, unsafe `--export-bundle` path, or invalid `--base` ref exits `2`; blocking admitted `critical` or `high` findings exit `1`; an unavailable explicitly requested AI provider exits `3`.

![Inputs, outputs and dependencies of cli/blind-audit](../../.pdd/cards/cli/blind-audit.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `select_blind_surface` | `{ entries: { path: text, is_symlink?: bool, size_bytes?: int, sha256?: text }[], include_stories?: bool }` | `{ manifest: [BlindSurfaceManifest](../../contracts/lint-and-prove.md#blindsurfacemanifest), included_paths: text[], excluded_paths: { path: text, reason: text }[] }` | — | `compute.hash_utf8` |
| `scan_blackbox_surface` | `{ public_docs: { path: text, text: text }[], probes: { surface: text, target: text, status_code?: int, elapsed_ms: int, body: text, headers_text?: text, ok?: bool }[], canaries?: text[], cold_start_sla_ms?: int, cli_help_text?: text, cli_bin_name?: text }` | `{ findings: [BlindAuditFinding](../../contracts/lint-and-prove.md#blindauditfinding)[], summary: { outcome: text, exit_code: int, critical: int, high: int, medium: int, low: int, info: int, total_findings: int } }` | `invalid_args` | `compute.hash_utf8` |
| `evaluate_repro_gate` | `{ findings: [BlindAuditFinding](../../contracts/lint-and-prove.md#blindauditfinding)[], require_repro: bool, repro_results?: { finding_id: text, command?: text, script_path?: text, exit_code: int }[] }` | `{ findings: [BlindAuditFinding](../../contracts/lint-and-prove.md#blindauditfinding)[], admitted: int, rejected_unreproduced: int, summary: { outcome: text, exit_code: int, critical: int, high: int, medium: int, low: int, info: int, total_findings: int } }` | — | — |
| `verify_blind_audit_receipt` | `{ receipt?, current_head_sha: text, current_manifest_sha256: text }` | `{ valid: bool, status: text, manifest_sha256?: text, reason?: text }` | — | — |
| `run_blind_audit` | `{ cwd: text, blind: bool, dry_run?: bool, export_bundle?: text, base_ref?: text, include_stories?: bool, endpoint?: text, mcp_url?: text, cli_bin?: text, inject_canaries?: bool, canaries?: text[], cold_start_sla_ms?: int, require_repro?: bool, promote_repros?: bool, provider?: text, model?: text, effort?: text, timeout_minutes?: int, receipt_out?: text, json?: bool }` | `{ exit_code: int, report?: [BlindAuditReport](../../contracts/lint-and-prove.md#blindauditreport), stdout: text, stderr: text }` | `invalid_args`, `invalid_base_ref`, `unsafe_export_path`, `provider_unavailable` | `fs.read_file`, `fs.mkdtemp_readonly`, `fs.copy_export`, `git.show`, `http.probe`, `process.spawn`, `readonly_agent.run`, `compute.hash_utf8` |

## External ports

- `compute.hash_utf8`
- `fs.read_file`
- `fs.mkdtemp_readonly`
- `fs.copy_export`
- `git.show`
- `http.probe`
- `process.spawn`
- `readonly_agent.run`

## Dependencies

- [BlindSurfaceManifest](../../contracts/lint-and-prove.md#blindsurfacemanifest)
- [BlindAuditFinding](../../contracts/lint-and-prove.md#blindauditfinding)
- [BlindAuditReport](../../contracts/lint-and-prove.md#blindauditreport)
- [Agent adapters](agent-adapters.prompt.md)

</details>

## Maya runs a blind-consumer audit

Maya finishes a feature whose unit suite is green and runs `pdd audit --blind --dry-run --json`. The auditor scans her repository, keeps only `PRD.md`, `README.md`, `product/map.md`, and `contracts/api.md`, and drops `src/`, `tests/`, `prompts/`, `user_stories/`, `.git/`, `.pdd/`, and every symlink. It copies those 4 public files into a read-only temp workspace, computes the deterministic `blind_surface_manifest` SHA-256, and runs offline surface checks without calling an AI model. Next she runs `pdd audit --blind --endpoint http://127.0.0.1:8080 --inject-canaries --require-repro`. The black-box probe catches a leaked canary on `GET /sse`, redacts the token to its `sha256:` prefix, verifies the repro script fails against `HEAD`, and exits `1`. Once she fixes the leak and reruns cleanly, the receipt records `Proved` so `pdd prove` reports `adversarial (blind-consumer)=Proved`.

## Mechanical isolation boundary

### `select_blind_surface`

Classifies candidate repository file entries into the mechanically isolated consumer-visible surface and returns `{ manifest, included_paths, excluded_paths }`.

**Every internal source file, private test, prompt, Git metadata file, secret file, symlink, and traversal path is mechanically excluded before the allowlist is ever consulted.**

```mermaid
flowchart TD
    start["Candidate repo entry"] --> safe{"Safe canonical path and not symlink?"}
    safe -- "No" --> drop_unsafe["Exclude as symlink or unsafe path"]
    safe -- "Yes" --> deny{"Matches internal, test, prompt, git, secret, or code rule?"}
    deny -- "Yes" --> drop_deny["Exclude and count by category"]
    deny -- "No" --> allow{"Matches public consumer surface allowlist?"}
    allow -- "No" --> drop_nonpub["Exclude as non-public"]
    allow -- "Yes" --> admit["Admit, sort by path, hash canonical lines"]
```

Evaluate each entry in exact top-to-bottom order and stop at the first match:

| # | Condition | Action | Exclusion reason / counter |
|---|---|---|---|
| 1 | `path` is empty, starts with `/`, contains `\`, NUL/control characters, a Windows drive prefix (`C:`), or any `.` or `..` segment | Exclude | `unsafe-path` (`unsafe_paths`) |
| 2 | `is_symlink` is `true` | Exclude | `symlink` (`symlinks`, append to `excluded_symlinks`) |
| 3 | Any segment is `.git` | Exclude | `git-metadata` (`git_metadata`) |
| 4 | Any segment is `.pdd` | Exclude | `internal-state` (`internal_state`) |
| 5 | Any segment starts with `.env` (case-insensitive), or basename ends with `.pem`, `.key`, `.p12`, or equals `credentials.json`, `auth.json`, or starts with `id_rsa` | Exclude | `secret` (`secrets`) |
| 6 | Any directory segment is `prompts` (or first segment is `prompts`) | Exclude | `prompts` (`prompts`) |
| 7 | First segment is `user_stories` and `include_stories` is not `true` | Exclude | `user-stories` (`user_stories`) |
| 8 | First segment is `tests`, `test`, `__tests__`, `spec`, or `fixtures` | Exclude | `private-tests` (`private_tests`) |
| 9 | First segment is `src`, `crates`, `lib`, `app`, `pkg`, `internal`, `bin`, `scripts`, `runtime-jit`, `python`, or `skills`, or any directory segment is `src` | Exclude | `internal-code` (`internal_code`) |
| 10 | Any directory segment is `node_modules`, `target`, `.venv`, `venv`, `vendor`, `dist`, `build`, `.worktrees`, `__pycache__`, or `.next` | Exclude | `build-artifact` (`build_artifact`) |
| 11 | File extension (case-insensitive) is `.rs`, `.py`, `.js`, `.mjs`, `.cjs`, `.ts`, `.tsx`, `.jsx`, `.go`, `.java`, `.kt`, `.kts`, `.cs`, `.c`, `.cc`, `.cpp`, `.h`, `.hpp`, `.rb`, `.php`, `.sh`, `.ps1`, `.bat`, `.exe`, `.dll`, `.so`, `.dylib`, `.wasm`, `.sqlite`, or `.db` | Exclude | `internal-code` (`internal_code`) |
| 12 | Matches public allowlist: root `README.md` (`readme`), root `PRD.md` or `docs/prd.md` (`prd`, case-insensitive), `product/map.md` (`product-map`), `contracts/**/*.md` (`contract`), `docs/**/*.md` (`docs`), `landing/**/*.md` or `landing/**/*.html` (`landing`), root or `docs/**` or `contracts/**` `openapi.json`/`openapi.yaml`/`openapi.yml` (`openapi`), or (`include_stories: true` and `user_stories/**/*.md` → `story`) | Admit | — |
| 13 | Anything else | Exclude | `non-public` (`non_public`) |

Sort admitted files lexicographically by `path` (deduplicating identical `path` entries by keeping the first valid entry) and sort `excluded_paths` and `excluded_symlinks` lexicographically by `path`. Build the canonical manifest string by concatenating `<path>\t<sha256>\t<size_bytes>\n` for every admitted file in sorted order (using `0` when `size_bytes` is omitted and `""` when `sha256` is omitted) and hash it with `compute.hash_utf8` to produce `manifest.sha256`. Set `manifest.schema_version` to `pdd.blind-surface-manifest.v1`, `file_count` to the admitted count, `total_bytes` to the sum of admitted `size_bytes`, and `isolated_ok` to `true`.

For example: passing `PRD.md`, `contracts/api.md`, `src/app.rs`, `tests/app.rs`, `prompts/app.prompt.md`, `user_stories/app.md`, `.git/HEAD`, `docs/leak.rs`, and a symlink `docs/link.md` admits only `PRD.md` and `contracts/api.md` (`file_count: 2`, `excluded_counts.internal_code: 2`, `excluded_counts.symlinks: 1`, `isolated_ok: true`).

## Deterministic black-box probes

### `scan_blackbox_surface`

Inspects public docs and live black-box probe results for canary leaks, cold-start SLA breaches, missing or failing advertised surfaces, unresolved templates, demo fixture signatures, and doc-to-CLI drift, returning `{ findings, summary }`.

**Raw confidential canary strings never appear in finding titles, summaries, or evidence excerpts; every canary leak is redacted to `sha256:<first12>`.**

Validate `cold_start_sla_ms`: when omitted or `null`, default to `5000`; when outside `1` to `300000` inclusive, refuse with `invalid_args`.

Apply all six deterministic scanners:

1. **Canary leakage (`critical`, `canary-leak`)**: For each non-empty string in `canaries`, hash it with `compute.hash_utf8` and compute `redacted = "sha256:" + first 12 hex characters`. Search each probe's `body` and `headers_text`, `cli_help_text`, and each `public_docs[].text` for the exact canary substring. Emit one `critical` finding per `(source, redacted)` match whose `title`, `summary`, and `evidence[0].excerpt` reference `redacted` and never contain the raw canary value.
2. **Cold-start SLA (`high`, `cold-start-sla`)**: For each probe with `elapsed_ms > cold_start_sla_ms`, emit a `high` finding citing `probe.target`, `elapsed_ms`, and `cold_start_sla_ms`.
3. **Missing or failing live surface (`high`, `surface-missing` or `protocol-conformance`)**: For each probe where `ok` is `false` or `status_code` is `400` or higher, emit a `high` finding (`surface-missing` when `status_code` is `404` or `ok` is `false` with no `status_code`; `protocol-conformance` for other `4xx`/`5xx` statuses).
4. **Unresolved template literals (`high`, `template-leak`)**: Scan each probe `body` and `cli_help_text` for unresolved template tokens (`{{...}}`, `${...}`, `<TODO>`, or `TODO_PLACEHOLDER`). Emit a `high` finding per affected source citing the matched token.
5. **Hardcoded demo/preview fixtures (`medium`, `fixture-leak`)**: Scan each probe `body` (case-insensitive) for `lorem ipsum`, `demo-fixture`, `hardcoded-preview`, `mock-secret`, or `example-demo-token`. Emit a `medium` finding per affected source.
6. **Doc-to-CLI parity (`high`, `doc-cli-parity`)**: When `cli_help_text` and `cli_bin_name` are non-empty, extract every backticked invocation `` `<cli_bin_name> <subcommand>` `` from `public_docs` where `<subcommand>` is a lowercase alphanumeric/hyphen token not starting with `-`. For each distinct documented `<subcommand>` absent from `cli_help_text` (word-boundary match), emit a `high` finding citing the doc `path` and missing `<subcommand>`.

Sort findings by severity rank (`critical` `0`, `high` `1`, `medium` `2`, `low` `3`, `info` `4`), then `category`, then `evidence[0].source`, then `title`. Assign sequential IDs `BA-001`, `BA-002`, ..., set each finding's `repro` to `{ status: "not-required" }`, and compute `summary` (`outcome: "Failed"` and `exit_code: 1` when `critical + high > 0`; `outcome: "Proved"` and `exit_code: 0` otherwise).

For example: a probe to `GET /sse` returning `status_code: 404` in `6200` ms with `cold_start_sla_ms: 5000` emits one `high` `cold-start-sla` finding and one `high` `surface-missing` finding (`summary.high: 2`, `summary.outcome: "Failed"`, `summary.exit_code: 1`).

## Executable reproducer gate

### `evaluate_repro_gate`

Applies the optional `--require-repro` admission gate over candidate findings and returns `{ findings, admitted, rejected_unreproduced, summary }`.

**When `require_repro` is `true`, a `critical` or `high` finding is admitted only when a standalone reproducer deterministically exits non-zero against `HEAD`.**

- When `require_repro` is `false`: leave every finding's `repro.status` as `not-required`, set `admitted` to the total finding count, and set `rejected_unreproduced` to `0`.
- When `require_repro` is `true`:
  - `medium`, `low`, and `info` findings keep `repro.status: "not-required"` and count as admitted.
  - Each `critical` or `high` finding looks up a matching `finding_id` in `repro_results`. If found and `exit_code != 0`, set `repro` to `{ status: "verified-fails-head", command, script_path, exit_code }` and increment `admitted`. If missing, set `repro.status` to `rejected-no-repro` and increment `rejected_unreproduced`. If found and `exit_code == 0`, set `repro` to `{ status: "rejected-did-not-fail", command, script_path, exit_code: 0 }` and increment `rejected_unreproduced`.
- Compute `summary` strictly over admitted findings (`repro.status` is `not-required` or `verified-fails-head`): `outcome` is `Failed` (`exit_code: 1`) if admitted `critical + high > 0`, else `Proved` (`exit_code: 0`).

For example: with `require_repro: true`, 1 `critical` finding whose repro exits `1` and 1 `high` finding with no repro produce `admitted: 1`, `rejected_unreproduced: 1`, `summary.critical: 1`, `summary.high: 0`, and `summary.exit_code: 1`.

## Verification receipt integrity

### `verify_blind_audit_receipt`

Validates a cached `.pdd/cache/blind-audit.json` receipt for `pdd prove` against the live repository `HEAD` commit and freshly recomputed blind surface manifest SHA-256, returning `{ valid, status, manifest_sha256?, reason? }`.

**A dry-run preview, stale commit, tampered surface manifest, or unverified isolation receipt can never prove the `adversarial (blind-consumer)` tier.**

Check these rules from top to bottom and stop at the first failure:

| # | Condition | Result |
|---|---|---|
| 1 | `receipt` is missing, `null`, not an object, or `receipt.schema_version != "pdd.blind-audit.v1"` | `{ valid: false, status: "Invalid", reason: "invalid-schema" }` |
| 2 | `receipt.dry_run` is `true` | `{ valid: false, status: "DryRun", reason: "dry-run-cannot-prove" }` |
| 3 | `receipt.blind_surface_manifest.isolated_ok` is not `true` or `receipt.blind_surface_manifest.sha256` is not 64 lowercase hex characters | `{ valid: false, status: "Invalid", reason: "isolation-unverified" }` |
| 4 | `receipt.head_sha` is missing or does not equal `current_head_sha` | `{ valid: false, status: "Stale", manifest_sha256: receipt.blind_surface_manifest.sha256, reason: "head-sha-mismatch" }` |
| 5 | `receipt.blind_surface_manifest.sha256` does not equal `current_manifest_sha256` | `{ valid: false, status: "Stale", manifest_sha256: receipt.blind_surface_manifest.sha256, reason: "manifest-sha-mismatch" }` |
| 6 | `receipt.summary.outcome != "Proved"` or `receipt.summary.critical > 0` or `receipt.summary.high > 0` | `{ valid: false, status: "Failed", manifest_sha256: receipt.blind_surface_manifest.sha256, reason: "blocking-findings" }` |
| 7 | Otherwise | `{ valid: true, status: "Proved", manifest_sha256: receipt.blind_surface_manifest.sha256 }` |

For example: editing `contracts/api.md` after a passing audit changes `current_manifest_sha256`, so `verify_blind_audit_receipt` returns `{ valid: false, status: "Stale", reason: "manifest-sha-mismatch" }`.

## Running the isolated CLI audit

### `run_blind_audit`

Orchestrates `pdd audit --blind` end to end from CLI flags through read-only sandbox creation, live black-box discovery, optional read-only AI review, reproducer gating, receipt persistence, and JSON or human-readable output.

**The AI reviewer runs with its working directory rooted inside the read-only blind temp sandbox, scrubbed of repository secrets and completely separated from internal source, tests, prompts, and `.git`.**

- Reject missing `blind: true`, `cold_start_sla_ms` outside `1..300000`, `timeout_minutes` outside `1..120`, invalid `--provider` (allowed: `auto`, `codex`, `claude`, `agy`, `pdd-codex`, `pdd-claude`, `pdd-agy`), or malformed `--model`/`--effort` (leading `-`, whitespace, or control chars) → `invalid_args` (exit `2`).
- When `base_ref` is set, read candidate files from `git.show` at that ref instead of the working tree to prevent Phase-2 prompt-amendment laundering; invalid refs fail with `invalid_base_ref` (exit `2`).
- Reject any `export_bundle` or `receipt_out` path containing NUL, `..` traversal, `.git` segments, or user symlink components (allowing only OS-managed canonical system temp prefixes such as macOS `/tmp -> /private/tmp` and `/var -> /private/var` as strict ancestor prefixes while still failing closed on any symlink beneath them) → `unsafe_export_path` (exit `2`).
- Materialize only admitted files from `select_blind_surface` into a fresh read-only temp directory (`fs.mkdtemp_readonly`) and copy to `export_bundle` only when requested (`fs.copy_export`). Always clean up the temp sandbox (clearing read-only attributes before removal on Windows) before returning.
- When `--dry-run` is set, skip AI reviewer invocation (`oracle.mode: "offline-dry-run"`, `oracle.status: "skipped-dry-run"`) and never write `.pdd/cache/blind-audit.json`.
- When `--dry-run` is not set and a live AI provider runs (`readonly_agent.run` with `--provider`, `--model`, `--effort` and `cwd` set to the read-only blind temp directory), verify every cited finding source exists in the blind manifest or discovered probes (dropping unverified citations) and merge with deterministic probe findings. If an explicitly requested provider is unavailable or fails, return `outcome: "Not proved"` with exit `3` (`provider_unavailable`).
- On non-dry-run runs inside a repository, atomically persist the `pdd.blind-audit.v1` receipt (including `include_stories`) to `.pdd/cache/blind-audit.json` (gitignored) so `pdd prove` recomputes the live surface with the receipt's `include_stories` flag and surfaces `adversarial (blind-consumer)=Proved` with the manifest SHA-256 while still invalidating to `Stale` if any included story or public deliverable changes.
