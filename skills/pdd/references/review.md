# Review: reader check, AI lint, premise challenge, and blind review

Use this reference during Step 3 (Prompt Space review) and Step 4 (independent read-only review).

## 1. 30-second human reader check (Step 3)

Before asking for approval, read each changed `.prompt.md` as a newcomer and verify five things:

1. **Why & scope:** Can a new reader tell why this module exists and what it owns on the first screen?
2. **Inputs & outputs:** Are public operations, inputs, outputs, and linked contract types visible without digging through prose?
3. **Exact contract:** Are exact operation names, non-contract field names, units, error codes, and visible strings explicit?
4. **What, not how:** Is the prompt free of pseudocode (`===`, `if`/`else`), storage-driver plumbing, and duplicated contract field blobs?
5. **Clarity at scale:** Do multi-state lifecycles or 4+ branches use a compact diagram or table rather than a wall of prose?

## 2. Advisory AI lint (`pdd lint --ai`)

- Run `pdd lint --ai [TARGETS...]` (or `pdd lint --ai --diff`) for adaptive, read-only semantic review.
- Built-in checklists (`contract`, `interfaces`, `trace`, `abuse`, `design`, `architecture`) are compiled into `pdd` and selected automatically — no separate checklist files are needed.
- AI lint is strictly advisory (exits `0` on warnings when offline structural checks pass). Inside `/pdd` subagent hosts, use `--ai-emit-pack`, `--ai-emit-verify`, and `--ai-apply` with a fresh read-only subagent to avoid nested CLI spawns.

## 3. External-premise challenge (Step 3, high-stakes prompts only)

`pdd test` proves internal consistency, not whether external premises hold. Run a clean-context challenger pass **before codegen** when a prompt encodes pricing/billing/quotas/allocation, auth/trust/multi-tenant/escrow, benchmark/economic claims over a baseline, or stateful multi-party protocols. Skip as `not-applicable` on docs, UI copy/layout, simple CRUD, or internal refactors.

Give a fresh challenger only the prompt, Stories, linked contracts, and cited sources (zero author chat history) and check four things:

1. **Abuse & arbitrage:** Can a caller game rules by relabeling, splitting, batching, reordering, or replaying inputs, or break isolation/conservation in multi-step sequences? Pair static review with live unhappy-path Simulator probing.
2. **Naive baseline fairness:** Does any claimed improvement survive comparison against the simplest static baseline (e.g., fixed threshold or static schedule)?
3. **Pinned constants & hidden premises:** Every external figure (prices, quotas, rates) must cite a pinned source artifact rather than model memory. Enumerate hidden environment assumptions (cross-host clock skew, OS/filesystem differences, unanchored patterns, cross-layer caller/session checks).
4. **Falsification / kill criteria:** Record at least one concrete real-world measurement or threshold that would invalidate the design before investing in full code build.

## 4. Blind read-only reviewer brief (Step 4)

For non-trivial Code Space changes, give a strictly read-only reviewer only clean file paths (`git diff`, owning prompts/Stories, harness outputs, and the Fresh Verifier's Deliberate-Break Probe result — zero Builder chat history). The reviewer never edits files; it inspects every changed Story in full (flagging leaked implementation code or internal plumbing while allowing exact user-visible values and short examples), verifies AC1 exercises the real user surface with 1-to-1 criterion coverage, and checks whether an empty stub or weakened test could pass.
