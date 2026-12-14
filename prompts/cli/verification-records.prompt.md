# Verification records and staleness

Records what was present when a prompt passed verification and identifies changes that merit a fresh check.

A maintainer can commit the records and review the same evidence in another worktree. Working-tree file contents reveal edits even before a commit.

**In short**
- A passing code, hosted prompt, or combined check can save evidence for the prompts it verified.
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

Maya runs `pdd test --target code quote` and the selected Story passes. PDD saves `.pdd/records/prompts/quote.json` for `prompts/quote.prompt.md`. She runs `pdd status` and sees no warning. After editing the prompt, she runs it again and sees `prompt changed -> update code & re-run pdd test --target code`. **Each warning identifies the change and the next check to run.**

## Saving passing evidence

### `record_verification`

A check provides its verified prompt, scope, outcome, and file snapshots from before and after the run. **A record is eligible for a write only for an actual pass with the same relevant files and hashes before and after verification.**

- Map `prompts/quote.prompt.md` to `.pdd/records/prompts/quote.json`, retaining the full repository-relative path and replacing the final `.prompt.md` with `.json`.
- Use schema version `1`. Save the `code_verification` snapshot for scope `code`, the `prompt_verification` snapshot for scope `prompt`, and both snapshots for scope `both`. Each saved snapshot has the run's scope. A single-scope pass preserves the other snapshot. For `prompt`, ignore code changes during the run and save `code_files: {}`.
- A `failed`, `dry_run`, or `no_checks` outcome returns `write: false` and preserves the supplied record. Passing with identical evidence also returns `write: false`. A new or changed record from a pass returns `write: true`.

In the project, evidence covers entry prompts used by the executed checks, including per-step entries. Collect current code ownership via the shared owner rules. Include contract files linked by the prompt and Story files associated with it via scenario entries, with each file represented once. Reuse the project discovery and ownership rules for additions and removals. A selection, plan, report lookup, retry of unstarted work, blind build, or Client JIT run leaves verification records alone.

Before the first record write, make records visible to Git in a missing or earlier PDD-generated `.pdd/.gitignore`. Preserve custom ignore rules and warn if they hide records.

On disk, replacement of a record is atomic. Format JSON with sorted keys, two-space indentation, and a trailing newline. Use repository-relative paths with forward slashes. Reject traversals and symlinks in the record destination, and restrict source reads to regular files inside the canonical repository root. A failed record write gives a warning and preserves the verification exit code.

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

The `paths` list contains the affected relative paths. For example, deleting `src/quote.rs` puts that path in the `code` warning. Return an empty list when all applicable files match. Staleness uses file contents independently of Git history and never changes a status exit code.
