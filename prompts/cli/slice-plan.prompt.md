# Parallel slice wave planner

Parses `product/plan.md ## Runs` offline to validate the slice dependency DAG and disjoint `Owns` path boundaries, then builds deterministic topological execution waves with per-slice and post-wave rollup commands.

Multi-part products stall when one agent authors every slice sequentially, yet parallel slice workers collide if two concurrent slices claim the same file, modify frozen Stage 0 contracts, or form a dependency cycle. Deriving waves and ownership checks directly from `product/plan.md ## Runs` keeps one source of truth with zero extra config files and zero AI or network calls.

**In short**
- Starts when offline `pdd lint` validates `product/plan.md` or when `pdd status --slices [--json]` builds the wave plan.
- Limits: 100% pure and offline with zero filesystem, Git, or AI calls; `frozen_stage0_paths` is fixed (zero extra config files); overlap matching is case-sensitive (on case-insensitive filesystems, authors should use consistent casing); plans that omit the `Owns` column stay backward compatible with zero ownership findings.
- When it says no: any DAG cycle, duplicate run, unknown `Needs` reference, empty/invalid `Owns`, frozen Stage 0 claim, or concurrent `Owns` overlap returns `valid: false`, `mode: "invalid"`, empty `waves: []`, empty `rollup_commands: []`, and sorted error findings.

![Inputs, outputs and dependencies of cli/slice-plan](../../.pdd/cards/cli/slice-plan.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_slices` | `{ plan_text?: text, plan_path?: text, existing_stories?: text[] }` | [SlicePlan](../../contracts/lint-and-prove.md#sliceplan) | — | `patterns_overlap` |
| `patterns_overlap` | `{ a: text, b: text }` | `{ overlap: bool }` | — | — |

## Dependencies

- [SlicePlan](../../contracts/lint-and-prove.md#sliceplan)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## One wave plan from start to finish

Elena finishes Stage 0 of her multi-part app and locks `product/plan.md` with three rows under `## Runs`. `R1-catalog` and `R2-checkout` both list `plan PR` under `Needs` and declare disjoint `Owns` patterns (`prompts/web/catalog*, prompts/api/catalog*, user_stories/catalog*, tests/catalog*` versus `prompts/web/checkout*, prompts/api/checkout*, user_stories/checkout*, tests/checkout*`), while `R3-journeys` lists `R1-catalog, R2-checkout` under `Needs` and owns `user_stories/journeys/, tests/J*.json`. Calling `plan_slices` validates the DAG and disjoint ownership with zero errors, schedules `R1-catalog` and `R2-checkout` in Wave `1` and `R3-journeys` in Wave `2`, attaches per-slice verification commands, and returns post-wave rollup commands including `pdd test --journeys --no-open`.

## Parsing `product/plan.md ## Runs` and validating waves

### `plan_slices`

Parses `plan_text` (defaulting `plan_path` to `"product/plan.md"`) and returns a deterministic [SlicePlan](../../contracts/lint-and-prove.md#sliceplan) with `schema_version: "pdd.slices.v1"`.

**Every defect fails closed with `valid: false`, `waves: []`, and `rollup_commands: []` so no runner ever launches parallel workers on a broken or overlapping plan.**

```mermaid
flowchart TD
    S["Read Runs table"] --> H{"Has Run rows?"}
    H -->|No| E["Return empty valid plan"]
    H -->|Yes| D["Check duplicate runs and Needs DAG"]
    D --> O{"Owns column present?"}
    O -->|No| V{"Any findings?"}
    O -->|Yes| C["Check empty, valid, frozen Stage 0, and concurrent overlap"]
    C --> V
    V -->|Yes| F["Fail closed with empty waves"]
    V -->|No| W["Compute topological waves and commands"]
```

The `## Runs` section begins after the first unfenced ATX H2 heading `## Runs` (matched case-insensitively, ignoring headings inside `` ``` `` or `~~~` fenced code blocks) and ends at the next unfenced ATX H1/H2 heading (`# ` or `## `) or end of file. Skip blank or prose lines before the first pipe-delimited table in that section, and ignore any second table later in the section. When `plan_text` is missing, `null`, blank, has no unfenced `## Runs` heading, has no pipe table under `## Runs` whose header row includes `Run`, or has zero non-blank run rows, return `present: false`, `has_owns: false`, `valid: true`, the fixed `frozen_stage0_paths`, `waves: []`, `rollup_commands: []`, and `findings: []` (matching `arch-graph` without guessing malformed tables).

Split each table row on unescaped `|` (treating `\|` as a literal `|` inside a cell and stripping optional outer `|`). Match table header columns case-insensitively after trimming: `Run` (required), `Part`, `Slice`, `Stories`, `Needs`, `Owns` (sets `has_owns: true` when present), and `Shared surfaces` (alias `Shared`). Ignore separator rows (`|---|---|`) and rows whose `Run` cell is blank, `-`, or `—`. Rows with fewer cells than the header treat missing trailing cells as `""` (so an omitted `Owns` cell when `has_owns` is `true` triggers `slice-empty-owns`); extra cells beyond the header count are ignored. Record each row's 1-based line number in `plan_text`.

For each data row:

- `run`: trimmed `Run` cell with surrounding backticks stripped (`Run` IDs are exact and case-sensitive; backtick stripping happens before duplicate and `Needs` matching so `` `R1` `` and `R1` are identical).
- `part`, `shared_surfaces`: comma-separated trimmed tokens (stripping surrounding backticks and dropping empty, `-`, and `—` tokens).
- `stories`: when `has_owns` is `false`, preserve legacy comma-separated trimmed tokens (stripping surrounding backticks and dropping empty, `-`, and `—` tokens) with zero `slice-stories-unparseable` warnings for backward compatibility. When `has_owns` is `true`, split on commas or semicolons (stripping surrounding backticks and dropping empty, `-`, `—`, and `none` tokens). Unwrap Markdown links of the form `[label](target)` to their normalized repo-relative target path (stripping `#fragment` and leading `./` or `../` segments while rejecting URL schemes, whitespace, wildcards, leading `/`, or interior `..`) so linked Stories such as `[api-inventory](../user_stories/api-inventory.md)` parse cleanly and match authored files on disk. Expand inclusive Story ID ranges of the form `<prefix><start><sep><opt_prefix><end>` where `<prefix>` is ASCII letters optionally followed by a single `-` or `_` separator (e.g. `S`, `US-`, `STAGE-`, `US_`), `<start>` and `<end>` are unsigned 64-bit integers of at most `20` digits, `<sep>` is an explicit range separator (`–`, `—`, `..`, or spaced ` - `) or an unspaced single ASCII `-` when `<opt_prefix>` repeats `<prefix>` case-insensitively, `<start> <= <end>`, and span `<= 200`, preserving `<prefix>` and any zero-padding width from `<start>` (for example, `S01–S18` and `S01-S18` expand to `S01, S02, ..., S18`; `US-1–4` and `US-1-US-4` expand to `US-1, US-2, US-3, US-4`; `STAGE-001-STAGE-005` expands to `STAGE-001` through `STAGE-005`; and `J1-J3` expands to `J1, J2, J3`). Deduplicate expanded tokens by normalized Story ID identity (case-insensitive `<prefix><number>` so `S01-S05, s1` counts as 5 distinct Stories) preserving first-appearance spelling and order. Emit a non-blocking `slice-stories-unparseable` warning (`severity: "warn"`, `valid: true`) at the row's `line` for any unparseable `Stories` token: a reversed range (`S18-S01`, `US-4-US-1`), mismatched Story ID range prefixes (`S01-J05`, `US-1-J05`, or any mismatched prefix across an explicit separator), prefixless numeric range (`01-18`, `01-S18`), overflowing endpoint or digit length above `20`, range span above `200`, malformed double-hyphen or chained Story ID range (`S01--S18`, `S01-S18-S20`, `S01-J05-S20`, `US-1-US-4-US-8`), dangling range separator (`S01-`, `-S18`, `S01–`, `S01..`), wildcard/glob (`S*`, `user_stories/*.md`, `S01+`), or multi-word prose (`18 stories`, `S01 through S18`), while keeping legitimate hyphenated Story slugs such as `S01-auth-flow`, `S01-oauth2-login`, `S01-v2`, `S01-oauth2`, `S01-http2`, `S01-v2-m1`, and `S01-404`.
- `slice`: trimmed `Slice` cell (`""` when omitted, blank, `-`, or `—`).
- `needs`: comma-separated trimmed tokens (stripping surrounding backticks). Drop empty tokens; drop a case-insensitive foundation placeholder (`-`, `—`, `none`, `plan pr`, `stage 0`, `stage-0`, `foundation`) only when no declared `Run` in `## Runs` has that exact ID (so a real run named `Stage-0` or `foundation` preserves its dependency edges and never silently falls into Wave `1`). Deduplicate preserving first appearance order.
- `owns`: when `has_owns` is `false`, always `[]`. When `has_owns` is `true`, if the trimmed cell is empty, `-`, or `—`, record `owns: []`; otherwise split on commas, trim each token, strip surrounding backticks, and normalize by stripping repeated leading `./`.
- `is_journey`: `true` when any token in `part` equals `"all"` (case-insensitive) or any token in `stories` starts with `J` followed by a digit (case-insensitive, e.g., `J1`, `J2-flow`) or contains `journeys/` (case-insensitive); otherwise `false`.

Always set `frozen_stage0_paths` to `["product/", "contracts/", "pdd.json", "AGENTS.md", "CLAUDE.md", ".gitattributes", ".pdd/"]`.

Check all validation rules and collect every finding with `path: plan_path`, `category: "slice plan"`, `severity: "error"`, and `rerun: "pdd lint"`:

- Duplicate `run` ID in `## Runs` → `slice-duplicate-run` at each duplicate row's `line`. Keep only the first occurrence as the canonical run node; skip duplicate rows from all subsequent `Needs`, cycle, and `Owns` checks, and resolve any `Needs` reference to that ID against the canonical first occurrence without a second error.
- Any token in `needs` that does not match any declared `run` ID (exact case) → `slice-unknown-need` at that row's `line`, naming the run and unknown dependency.
- Directed cycles in `needs` (over canonical runs with edges `run -> need` to known runs): partition the graph into strongly connected components (SCCs) with either `>= 2` runs or a `1`-run self-loop (`R1 -> R1`). Emit exactly one `slice-dependency-cycle` finding per cyclic SCC, anchored at the lowest `line` among runs in that SCC. Walk from that lowest-line run following the first `needs` edge (in `needs` list order) that stays inside the SCC until revisiting a run, and format the closed cycle in `Needs` direction (such as `R1 -> R2 -> R1`).
- Only when `has_owns` is `true`:
  - Empty `Owns` cell (blank, omitted trailing cell, `-`, or `—`) → `slice-empty-owns` at that row's `line`, naming the run.
  - Malformed or unsafe `Owns` token → `slice-invalid-owns-path` at that row's `line`. A token is invalid if after trimming, stripping surrounding backticks, and stripping leading `./`, it is empty, contains `\`, `?`, `[`, `]`, `{`, `}`, `!`, internal whitespace (` ` or `\t`), or an ASCII control character (`< 0x20` or `0x7F`), starts with `/`, `~`, or a Windows drive prefix (`[A-Za-z]:`), contains an empty segment `//`, `.`, or `..`, is a bare repo-root wildcard (`*`, `**`, or `**/*`), or embeds `**` inside a segment alongside other characters (such as `a**b`). Standalone `**` segments inside a scoped path (such as `prompts/**` or `prompts/**/views/*.ui.svg`) are valid.
  - Any valid normalized `Owns` pattern that overlaps any entry in `frozen_stage0_paths` (tested in list order with `patterns_overlap(pattern, frozen_path)`, where folder entries `product/`, `contracts/`, and `.pdd/` normalize to `product/**`, `contracts/**`, and `.pdd/**` so they match both the bare folder name and any descendant path, and exact root-file entries `pdd.json`, `AGENTS.md`, `CLAUDE.md`, and `.gitattributes` match that exact file) → `slice-claims-frozen-stage0` at that row's `line`, naming the run, the offending pattern, and the first matched frozen Stage 0 path. For example: `contracts`, `contracts/orders.md`, `*.md`, `pdd.json*`, and `**/CLAUDE.md` all overlap a frozen path and are rejected, while `prompts/**` overlaps zero frozen paths and is allowed.
  - Any pair of distinct unordered (concurrent) runs `(A, B)` — meaning `A` does not transitively need `B` and `B` does not transitively need `A` — where a valid normalized pattern `p` in `A.owns` overlaps a valid normalized pattern `q` in `B.owns` (checked with `patterns_overlap`) → `slice-owns-overlap` at `max(A.line, B.line)`, naming both runs and both overlapping patterns. Two ordered runs where one transitively `Needs` the other never emit `slice-owns-overlap`.

Sort `findings` by `(line, code, message)`. When `findings` is non-empty, return `valid: false`, `mode: "invalid"`, `ready: []`, `blocked: []`, `waves: []`, and `rollup_commands: []`.

When `findings` is empty and `present` is `true`, compute each run's 1-based wave: `wave = 1` if `needs` is empty, otherwise `1 + max(wave(dep) for dep in needs)`. Group runs into `waves[].slices` by ascending `wave`, preserving table declaration order within each wave. Attach worker-scoped `verify_commands` to each slice:

- Lint command: when `has_owns` is true, derive worker-scoped `pdd lint <targets>` strictly from concrete prompt/view/design paths or non-glob directory prefixes in `owns` (never unexpanded `*`/`?` globs, never not-yet-authored Stories/tests during the prompt-drafting step, and never falling back to repo-wide `pdd lint --diff` when `has_owns` is true; contract-only slices omit the lint command or target only concrete owned paths). Fall back to `pdd lint --diff` only on legacy plans where `has_owns` is false.
- Test command: derive worker-scoped `pdd test --no-open <targets>` strictly from the slice's own Story/test paths in `owns` (or concrete Story slugs when no own Story/test paths exist), running ordinary Stories even when a slice also includes journey Stories; emit `"pdd test --journeys --no-open"` only when a slice is dedicated exclusively to journeys (`Part: All` or only journey Stories); never fall back to repo-wide `pdd test --stale --no-open` (omit the test command if a slice owns no Story/test targets).

Per-slice verification and worker `brief` instructions intentionally run worker-scoped `pdd lint <own targets>` (never repo-wide `pdd lint --diff` when `Owns` is declared, and never `pdd draw` or `pdd lint --fix`) because `.pdd/` is frozen to prevent concurrent card conflicts; scoped slice workers stay strictly read-only (never auto-fixing `.pdd/cards/` and suppressing local missing/stale prompt-card `Info` advisories), and the post-wave `rollup_commands` regenerate all cards cleanly with `pdd draw` / `pdd lint` before full checks.

Set `rollup_commands` to `["pdd draw", "pdd lint", "pdd test --no-open", "pdd test --journeys --no-open"]` when any run has `is_journey: true`, or `["pdd draw", "pdd lint", "pdd test --no-open"]` otherwise.

For example: a legacy plan with `| Run | Part | Slice | Stories | Needs |` (no `Owns` column), two rows needing `plan PR`, and one `journeys` row needing both returns `present: true`, `has_owns: false`, `valid: true`, `findings: []`, Wave `1` with the two rows (each having `owns: []`), Wave `2` with `journeys`, and `rollup_commands` including `pdd test --journeys --no-open`.

## Checking whether two ownership patterns overlap

### `patterns_overlap`

Decides whether two normalized repo-relative ownership patterns `a` and `b` can match at least one common non-empty repo-relative path, returning `{ overlap: bool }`.

**Pattern overlap is exact, case-sensitive, and handles folders, exact files, single-segment `*`, and multi-segment `**` without false positives.**

Normalize any trailing `/` on a pattern `P/` to `P/**` (collapsing `/**/` into `/**`) so a folder pattern matches both the bare folder path `P` (preventing POSIX file-vs-directory collisions like `prompts/orders` vs `prompts/orders/` or bare `contracts` vs `contracts/`) and any descendant under `P`, while never matching an unrelated sibling prefix like `prompts/orders2/`. Split both patterns on `/` into segment sequences and decide overlap by exact segment-sequence intersection:

- A standalone `**` segment matches `0` or more arbitrary non-empty segments (so `a/**/b*` matches `a/b.md` and `a/x/y/box.md`, and `contracts/**` matches both `contracts` and `contracts/orders.md`).
- Any other segment matches one non-empty path segment (containing no `/`), where `*` matches `0` or more non-`/` characters and all other characters match literally with exact case. Two single-segment patterns `s1` and `s2` overlap iff:
  - neither contains `*` and `s1 == s2`; or
  - exactly one contains `*` and the literal segment matches that glob; or
  - both contain `*`, one of their literal prefixes before the first `*` is a prefix of the other, AND one of their literal suffixes after the last `*` is a suffix of the other (taking the longer prefix + interior literals of both + longer suffix constructs a valid common witness; for example, `a*b` and `*c*` share witness `acb` → `overlap: true`, while `inbox*` and `settings*` or `*.prompt.md` and `*.json` → `overlap: false`).
- Two patterns overlap iff there exists a valid non-empty repo-relative path matched by both segment sequences.

For example: `prompts/web/catalog*` and `prompts/web/checkout*` return `{ overlap: false }`; `prompts/web/` and `prompts/web` return `{ overlap: true }`; `prompts/**/order*` and `prompts/api/orders.prompt.md` return `{ overlap: true }`; `*.md` and `AGENTS.md` return `{ overlap: true }`; `prompts/**` and `contracts/` return `{ overlap: false }`; and `a*b` and `*c*` return `{ overlap: true }`.


## Mode planner, flat splitting, and contract-name ownership

`plan_slices` also returns `mode` (`"serial" | "split" | "slices" | "invalid"`, with `"invalid"` whenever `valid` is `false`), `max_workers` (`5`), `ready` (Wave 1 entries sorted heaviest-first with per-slice `weight`, `owns`, `contract_owns`, and verbatim flat `depth <= 1` `brief` referencing the slice's own scoped lint command), and `blocked` (Wave 2+ entries with `blocked_by`). When Wave 1 has fewer than 5 entries, a Wave 1 slice owning `>= 3` distinct prompt patterns splits flat into disjoint sub-slices (`split_from`) under cap 5 (`depth = 1`) only after grouping each prompt with its matching owned files, Stories, tests, and contract tokens into atomic ownership groups AND verifying via `patterns_overlap` that the resulting halves (and final worker graph) have zero overlapping patterns or colliding contract tokens; ambiguous slices stay intact. Split child IDs are reserved against all declared run IDs, and downstream `needs`/`blocked_by` references to a split parent are rewritten to its generated child IDs. `Needs` accepts `N/A`/`NA` as no-dependency markers, legacy plans without an `Owns` column emit warnings rather than failing `valid: false` on prose `Needs`, `is_journey` is determined strictly from `Part` (`All`) and `Stories` (never from `Owns` substrings like `tests/Jobs.json`), and line numbers preserve leading blank lines. `Owns` also accepts `port:<name>`, `record:<name>`, and `state:<key>` tokens, and `pdd lint --contracts` validates both `product/plan.md ## Runs` and cross-contract ownership tables (`contract-owner-collision`, `port-kind-collision`) offline in `<1s` before Wave 1 spawns.
- Count **pending** Stories for each unsplit slice (`split_from` absent) with `Owns`: expanded Story tokens in that slice not yet authored in `existing_stories` (ignoring test fixture directories and matching case-insensitively across repo Stories by repo-relative path, filename stem, or normalized `<prefix><number>` ID prefix (including optional `-`/`_` prefix separators) such as `S01`/`S1` matching `user_stories/s01-auth.md` or `user_stories/server/S01_auth.md`, `US-1` matching `user_stories/studio/US-1-create-scene.md`, and `STAGE-001` matching `user_stories/server/STAGE-001-work.md` without matching `s10-auth.md` or `US-10-other.md`; when `existing_stories` is omitted or empty, every expanded Story is pending). Across all waves and lint modes, emit one non-blocking `slice-overloaded` warning (`severity: "warn"`, `valid: true`) at the row's `line` when an unsplit slice with `Owns` has `>= 6` pending Stories so oversized slices fire before spawning, stay quiet once authored on disk, and still catch brownfield PRs adding new oversized slices.
