# Review: reader check, AI lint, premise challenge, and blind review

Read for high-stakes Prompt-Space premise challenges, Code-Space independent blind review, or brownfield prompt audits. The quick newcomer check runs inline in [SKILL.md §2](../SKILL.md#2-prompt-space).

## 1. 30-second human reader check

Read each changed `.prompt.md` as a newcomer and verify five things:

1. Purpose and scope: the first screen states why the module exists and what it owns.
2. Public contract: operations, inputs, outputs, and linked contracts are visible without digging.
3. Exact values: operation names, non-contract fields, units, error codes, and visible strings are explicit.
4. Behavior, not code: free of pseudocode, driver plumbing, and duplicated contract tables.
5. Clarity at scale: multi-state lifecycles or 4+ branches use a compact diagram or table.

## 2. Advisory AI lint (`pdd lint --ai`)

Run offline `pdd lint --fix` first; for multi-prompt or multi-part work, pair it with one advisory `pdd lint --ai` pass covering `contracts`, `coverage`, and `security` (exits `0` on warnings when offline lint passes; see `pdd lint --help` for subagent flags).

## 3. External-premise challenge (high-stakes prompts)

`pdd test` proves internal consistency, not external premises. Run a clean-context challenger before Code Space when a prompt encodes pricing, billing, quotas, allocation, auth, trust, multi-tenancy, escrow, baseline claims, or multi-party protocols. Skip as `not-applicable` on docs, copy/layout, simple CRUD, or internal refactors.

Give a fresh challenger only the prompt, Stories, linked contracts, and cited sources (zero author chat) and test four questions:

1. Abuse and arbitrage: can callers game rules via relabeling, splitting, batching, reordering, or replay, or break isolation/conservation across steps? Pair with unhappy-path Interpreter probes.
2. Naive baseline fairness: does any claimed gain hold against the simplest static baseline (fixed threshold or schedule)?
3. Pinned constants and hidden premises: external figures cite pinned sources rather than memory; surface hidden environment assumptions (clock skew, OS/filesystem differences, unanchored patterns, cross-layer checks).
4. Falsification criteria: record at least one concrete real-world threshold that invalidates the design before coding.

## 4. Blind read-only reviewer brief (Step 4)

For non-trivial Code Space changes, give a strictly read-only reviewer clean file paths only (`git diff`, owning prompts/Stories, test outputs, and the Deliberate-Break Probe result — zero builder chat). The reviewer edits nothing, inspects changed Stories in full (flagging leaked code/plumbing while allowing exact user-visible values), verifies 1-to-1 criterion coverage on the real surface, and checks whether a stub or weakened test could pass.

### Security-posture delta and boundary checks

Audit the full diff against the `security` checklist (`base -> head` prompt-amendment laundering, confused-deputy/IPC privilege separation, fail-open checks, lifecycle/revocation races, mocked-away boundaries, erased negative probes) before approving Code Space changes.

### Production entrypoint reachability

- Trace each new module from a real production caller; test-only code needs wiring or removal.
- Follow optional dependencies and default/null values through constructors so fallbacks stay reachable.
- Follow native adapters on a real host; emulator stubs or mocked platform layers cannot prove OS boundaries.
- Trace telemetry fields back to live runtime measurements or events rather than hardcoded constants.

## 5. Brownfield convergence guardrails

When auditing prompts for an existing codebase whose code is not regenerated yet:

- Observable boundary first: audit observable requirements, trust boundaries, external premises, and shared contracts in Prompt Space; leave private helpers, internal layouts, and legacy signatures to compilers, native tests, and `pdd prove`.
- Freeze `Low` findings: defer low-severity style items until Critical, High, and Medium findings close.
- Lock clean slices: once a slice has zero blocking findings (Critical/High/Medium) and green tests, lock it and re-audit only when its files or a shared contract change.
- Stop at a plateau: after initial remediation, stop prose-only rounds when tests pass, Critical is 0, and blocking findings do not fall across two consecutive rounds; fix novel gaps once, confirm green, and move to Code Space.
