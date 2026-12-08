# Referenced contract cap

Check the Runtime hybrid frame budget per prompt before a test request is sent. Offline lint and test preflight report the same Runtime refusal for this check.

## Domain decisions

- Use an inclusive limit of 65,536 bytes of UTF-8 content per checkable prompt. Native-only prompts bypass this check. Read only visible, workspace-allowed, safe regular files. Missing or unreadable references contribute zero bytes to this check.
- Discover direct references in runtime-client 2.1.0 order. Read Markdown links, `$contract` references, explicit `contracts/…md#anchor` aliases, bare contract paths, and then filename/stem and PascalCase heading mentions from the sorted root `contracts/` index. Resolve local links relative to the current file first, then use a visible repository-root spelling. JSON targets must be under `contracts/`. Only explicit Markdown links can bring in an inline policy prompt. An executable prompt has its own frame check.
- Count cleaned Markdown and trimmed JSON. A whole-file link wins over selectors. Otherwise, use recognized selected sections with their table-of-contents note. A partial match counts the matched excerpt with its note. An entirely unmatched set counts the whole file. A PascalCase heading mention without a whole-file reference or explicit selector only narrows a file when the whole file would exceed the remaining budget.
- Count each referenced file once and continue after a file exceeds the remaining bytes. Discover transitive links from accepted content only, in breadth-first order, and preserve same-file anchors. When a nested anchored link adds content to an already accepted section-scoped file, include the delta and visit the added section only when it fits. Preserve the reference client's behavior when that expansion does not fit.

## Public contract

- `ContractCapCache::problem(root: &Path, visible: &HashSet<String>, workspace: &WorkspacePolicy, prompt: &PromptRead) -> Option<PreflightProblem>` reuses safe reads and verdicts for a single preflight. Return `None` when everything fits. Otherwise return a `referenced-contract-cap-exceeded` problem for the prompt path in `referenced contracts`, with a byte total, omitted paths and guidance to link sections or split oversized contracts. Refuse before any model call.

## Dependencies

- [Markdown contract sections](contract-markdown-sections.prompt.md) defines shared section selection and the table-of-contents accounting.
