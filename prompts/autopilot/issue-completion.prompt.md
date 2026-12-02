# Autopilot issue completion guard

Own `src/autopilot/issue-completion.mjs`. It provides deterministic Markdown
parsing of multi-phase issue structure and acceptance checklists, fail-closed
issue-closure evaluation after `SOLVE`, closing-keyword neutralization, and
redacted pull request title/body assembly so incomplete multi-phase issues are
never auto-closed by GitHub on merge.

## Domain decisions

- **Deterministic issue scope parser (`analyzeIssueCompletionScope`).** Accepts
  a raw Markdown string or a plain issue object carrying an own string `body`
  (any other input resolves to `""`; never reads inherited prototype fields).
  Scans lines once after normalizing CRLF/CR to LF while skipping CommonMark
  fenced code blocks (3+ leading `` ` `` or `~`, requiring a matching closing
  fence of equal-or-greater length and rejecting inline backtick spans on
  opening backtick fences) and HTML comments (`<!-- ... -->`, single-line or
  multi-line outside code fences).
- **Phase and checklist extraction rules.**
  - Extracts GFM task-list items (`-`, `*`, `+`, or numbered `1.`/`1)` followed
    by `[ ]` / `[x]` / `[X]` and non-empty text) into `uncheckedItems` and
    `checkedItems` with normalized single-space text.
  - Detects structural phase declarations for `Phase`, `Stage`, `Milestone`, and
    `Part` followed by a numeric (`1`, `2a`, `2.1`, `0`) or Roman numeral
    (`I`..`X`, case-insensitive; lowercase Roman requires an explicit trailing
    delimiter or end-of-line so prose like `Phase i want` never matches).
  - Accepts phase declarations in ATX Markdown headings (stripping optional
    trailing `#` and leading list/number prefixes), task-list items, bold
    headers (`**...**` / `__...__`), Markdown table rows (`| Phase 1 | ... |`,
    excluding separator rows), or plain lines/list items carrying an explicit
    delimiter (`:`, `-`, `–`, `—`, `.`, `)`, `/`) or end-of-line after the phase
    identifier (rejecting casual prose sentences like `Phase 1 was already
    merged` or `- Part 1 of the log`).
  - Deduplicates phases by normalized `<kind>:<id>` key while preserving first
    appearance order, keeping the longest cleaned `label` and fail-closed
    `checked` state (`false` overrides `true`/`null`; `true` overrides `null`).
    Sets `isMultiPhase = phases.length >= 2` and
    `hasUncheckedChecklist = uncheckedItems.length > 0`.
- **Fail-closed completion guard (`evaluateIssueCompletion`).** Evaluates
  whether the primary issue `#N` may be auto-closed and which `bundledChildren`
  remain closed (normalizing integer or `"#N"` strings in `solveMeta.closed_issues`).
  - Marks `partialCompletion = true` (`reason: 'solver-partial'`) whenever
    `solveMeta` explicitly signals partial work: `partial_completion` /
    `partialCompletion` is `true`, `closes_issue` / `closesIssue` is `false`,
    `all_phases_completed` / `allPhasesCompleted` is `false`,
    `remaining_phases` / `remainingPhases` / `remaining_criteria` /
    `remainingCriteria` contains non-empty string(s), or an explicit
    `closed_issues` array omits primary issue `#N`.
  - On multi-phase issues (`scope.isMultiPhase`) with uncompleted phases
    (`checked !== true`), requires explicit confirmation (`!explicitPartial`
    plus `partial_completion === false`, `all_phases_completed === true`, an
    explicit empty `remaining_phases` array, or `completed_phases` covering
    every uncompleted phase by exact key or boundary-safe phase ID match so
    `Phase 10` never satisfies `Phase 1`). Without explicit confirmation, fails
    closed with `partialCompletion = true` and `reason: 'unconfirmed-multiphase'`.
  - Single-phase issues (including normal issues with standard acceptance
    checklists) without an explicit partial signal preserve `closesPrimary = true`
    (`reason: 'complete'`). Bundled children fully listed in `closed_issues`
    remain in `closedChildren` even when the primary issue is partial.
  - When partial, `closedIssues` omits `#N` (retaining only `closedChildren`)
    and `remainingPhases` prefers solver-reported remaining items, then
    uncovered uncompleted phases, then `scope.uncheckedItems`, then a generic
    remaining-scope fallback.
- **Closing-keyword neutralization (`neutralizeClosingKeywords`).** Replaces
  every GitHub auto-closing keyword (`close`/`closes`/`closed`,
  `fix`/`fixes`/`fixed`, `resolve`/`resolves`/`resolved` with optional `:`)
  targeting `#N`, `<repoFullName>#N`, or
  `http(s)://github.com/<repoFullName>/issues/N` (with word-start and `(?!\d)`
  boundaries so `#42` never rewrites `#420` or bundled children) with
  `Part of <target>`.
- **Redacted PR metadata (`buildPrMetadata`).** Builds mode-aware PR titles
  (`Fix`/`Feat`/`Docs`/`Chore #N: ...` when closing, or
  `<Prefix> (Part of #N): ...` when partial so squash merges never auto-close
  `#N`), redacted and neutralized before slicing to 120 chars and trimming.
  Builds redacted PR bodies with diff, verification, `BREAK-IT`, blind review,
  design choices, `Not proved:`, `- **Remaining phases:** ...` when remaining
  items exist, and footer links (`Closes #N` when `closesPrimary`, else
  `Part of #N`, plus `Closes #child` per `closedChildren`). Runs
  `redactOutbound` before neutralizing closing keywords on partial PRs so
  ANSI/bidi-obfuscated closing keywords cannot survive.

| Condition | `closesPrimary` | PR footer & title | `closedIssues` |
|---|---|---|---|
| Single-phase, no partial signal | `true` | `Closes #N`, `<Prefix> #N: ...` | `[N, ...closedChildren]` |
| Multi-phase + explicit full confirm | `true` | `Closes #N`, `<Prefix> #N: ...` | `[N, ...closedChildren]` |
| Multi-phase without explicit confirm | `false` | `Part of #N` + `Remaining phases`, `<Prefix> (Part of #N): ...` | `[...closedChildren]` |
| Any issue + solver partial signal | `false` | `Part of #N` + `Remaining phases`, closing keywords neutralized | `[...closedChildren]` |

## Public contract

- `IssueCompletionScope = { isMultiPhase: boolean, phases: Array<{ key: string, id: string, label: string, checked: boolean | null }>, uncheckedItems: string[], checkedItems: string[], hasUncheckedChecklist: boolean }`
- `IssueCompletionResult = { scope: IssueCompletionScope, closesPrimary: boolean, partialCompletion: boolean, reason: 'complete' | 'solver-partial' | 'unconfirmed-multiphase', remainingPhases: string[], closedChildren: number[], closedIssues: number[] }`
- `analyzeIssueCompletionScope(input = '') -> IssueCompletionScope`
- `neutralizeClosingKeywords(text: string, issueNumber: number, repoFullName = '') -> string`
- `evaluateIssueCompletion({ issue = null, issueNumber = null, bundledChildren = [], solveMeta = null } = {}) -> IssueCompletionResult`
- `buildPrMetadata({ issue, mode = 'bug', bundledChildren = [], changedFiles = [], diffLine = '', summary = '', solveMeta = null, verifyReceipt = null, breakIt = null, reviewMeta = null, repoFullName = '', completion = null } = {}) -> { title: string, body: string, completion: IssueCompletionResult }`

## Dependencies

- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)
