# Verification records and staleness

Records what was present when a prompt passed verification and identifies changes that merit a fresh check.

A maintainer can commit the records and review the same evidence in another worktree. Working-tree file contents reveal edits even before a commit.

**In short**
- A passing code, hosted prompt, or combined run can save evidence after it verifies every related Story for a prompt.
- Each prompt has one JSON record under `.pdd/records/`.
- Status gives an offline warning for each kind of change and keeps its regular exit code.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/verification-records](../../.pdd/cards/cli/verification-records.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors |
|---|---|---|---|
| `record_verification` | `{ prompt, scope, outcome, before, after, record? }` | `{ record_path, record?, write: bool }` | — |
| `inspect_staleness` | `{ prompt, current, record? }` | `{ staleness }` | — |

## Dependencies

- [VerificationRecord](../../contracts/verification-records.md#verificationrecord)
- [VerificationSnapshot](../../contracts/verification-records.md#verificationsnapshot)
- [StalenessWarning](../../contracts/verification-records.md#stalenesswarning)
- [File owner lookup](file-owner.prompt.md)

</details>

## From a pass to a warning

Maya runs `pdd test --target code quote`. The prompt has one related Story, and all its checks pass. PDD saves `.pdd/records/prompts/quote.json` for `prompts/quote.prompt.md`. She runs `pdd status` and sees no warning. After editing the prompt, she runs status again and sees `prompt changed -> update code & re-run pdd test --target code`. **Each warning identifies the change and the next check to run.**

## Saving passing evidence

### `record_verification`

A run provides its prompt, scope, outcome, and file snapshots from before and after verification. **PDD saves fresh evidence for a prompt only when every related Story scenario completes with passing checks and the relevant files still match.**

- Map `prompts/quote.prompt.md` to `.pdd/records/prompts/quote.json`, retaining the full repository-relative path and replacing the final `.prompt.md` with `.json`.
- Use schema version `1`. Save the `code_verification` snapshot for scope `code`, the `prompt_verification` snapshot for scope `prompt`, and both snapshots for scope `both`. Each saved snapshot has the run's scope. A single-scope pass preserves the other snapshot. For `prompt`, ignore code changes during the run and save `code_files: {}`.
- A `failed`, `dry_run`, `no_checks`, or `partial` outcome returns `write: false` and preserves the supplied record. Passing with identical evidence also returns `write: false`. A complete pass with new evidence returns `write: true`.

Relate each Story to its prompt entries, including per-step entries and all scenario companions. Use the same fixture discovery rules before and after the run. One passing Story leaves the record unchanged when another Story for the prompt is unrun. A selected companion that yields a `partial` run and a code run with skipped steps also leave the affected record unchanged. Each verified scenario must execute its steps and have at least one passing check. Collect owned code via the shared owner rules and include linked contract files (including contracts linked from transitive dependency prompts), transitive dependency prompts (`dependency_prompts`), repository config (`pdd.json` in `config_files`), unowned product code (`unowned_code` for code-tracking scopes), related Story files, and related scenario JSON files (`scenarios`) once each. Hash files according to the snapshot contract so LF and CRLF checkouts agree. Older schema version `1` records that omit `scenarios` (or optional fields) deserialize cleanly with `None` so `pdd status` does not report false staleness while `pdd test --stale` reports that the legacy record lacks scenario hashes. Local failure outcomes are recorded separately under gitignored `.pdd/cache/verification-failures.json` (and cleared on pass) without mutating committed `.pdd/records/`.

Plans, report lookups (including `--request` and `--read`), `--scenario-only` partial runs, `--step` diagnostic subsets, `--lf`, retries of unstarted work, blind builds, and Client JIT runs leave verification records alone. Full passing default `pdd test` runs (including repos with local proof clauses) save eligible `prompt` verification records once all Story checks and local proof pass.

Before a record write, make records visible to Git in a missing or earlier PDD-generated `.pdd/.gitignore`. Preserve custom ignore rules and warn if they hide records. Leave records from newer schema versions and files with Git conflict markers intact.

On disk, replacement of a record is atomic. Create the record lock only when there is eligible evidence to save. Keep temporary files outside the tracked records directory and save records with Unix mode `0644`. Format JSON with sorted keys, two-space indentation, and a trailing newline. Use repository-relative paths with forward slashes. Reject traversals and symlinks in the record destination, and restrict source reads to regular files inside the canonical repository root. A failed record write gives a warning and preserves the verification exit code.

## Checking for changes

### `inspect_staleness`

Compare the current files with the saved hashes offline. **Status uses the code snapshot when available and falls back to the prompt snapshot.**

With no usable record for the prompt, return `staleness: []`. Missing records, malformed or unreadable records, unsupported schema versions, and records for another prompt cannot provide evidence. Compare all paths and digests in each applicable group, including additions and removals. Return at most one warning of each kind in the following order.

| Kind | Change | Message |
|---|---|---|
| `prompt` | The prompt digest differs from the code snapshot | `prompt changed -> update code & re-run pdd test --target code` |
| `prompt` | The prompt digest differs from the prompt snapshot, with no code snapshot | `prompt changed -> re-run pdd test` |
| `code` | Owned code changed, with a code snapshot | `code changed -> verify prompt matches & re-run pdd test` |
| `contract` | Linked contracts changed | `contract changed -> verify prompt & code, re-run pdd test` |
| `story` | Related Story files changed | `Story changed -> check tests` |
| `scenario` | Related scenario JSON files changed (when the code snapshot is active) | `scenario changed -> re-run pdd test --target code` |
| `scenario` | Related scenario JSON files changed (with no code snapshot) | `scenario changed -> re-run pdd test` |

The `paths` list contains the affected relative paths. For example, deleting `src/quote.rs` puts that path in the `code` warning, and editing only an expected value in `tests/quote.json` puts that path in the `scenario` warning. Return an empty list when all applicable files match. Staleness uses file contents independently of Git history and never changes a status exit code.

### Stale and unproved Story selection (`pdd test --stale`)

`pdd test --stale [--files] [--target code|both] [PATH|STORY...] [--json]` evaluates the same content-hash verification records offline to select only complete Stories whose owning prompts have missing, stale, or incomplete verification evidence (including scenario-only JSON edits, transitive dependency prompt edits, `pdd.json`/unowned-code edits, added/removed companion scenarios, untested Stories without scenario JSON, and newer failed runs recorded under `.pdd/cache/verification-failures.json`), keeping all companion scenarios for each selected Story and expanding to all sibling Stories required to re-prove any stale prompt. `--stale --target both` strictly requires current `verification_scope: "both"` parity snapshots (never accepting separate `code` and `prompt` passes). Before exiting early on `0` outstanding Stories, `--stale` validates every requested operand (exiting `2` on any unknown or untested name), enforces all incompatible flag combinations (including local-proof options, `--scenario-only`, `--target code/both` disallowed flags, and `--no-jit`/`--interpreter-only` forced refusals), and runs Code-Space blocker checks (`--ci`). It resolves operands relative to the caller directory, preserves original fixture exclusion when running from the repo root, delegates execution through the regular execution dispatcher, and reports `total_stories`, `proved_stories`, and `outstanding_stories` in both preview and JSON execution output.
