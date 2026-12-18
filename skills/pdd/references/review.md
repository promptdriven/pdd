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

1. **Abuse & arbitrage:** Can a caller game rules by relabeling, splitting, batching, reordering, or replaying inputs, or break isolation/conservation in multi-step sequences? Pair static review with live unhappy-path Prompt Interpreter probing.
2. **Naive baseline fairness:** Does any claimed improvement survive comparison against the simplest static baseline (e.g., fixed threshold or static schedule)?
3. **Pinned constants & hidden premises:** Every external figure (prices, quotas, rates) must cite a pinned source artifact rather than model memory. Enumerate hidden environment assumptions (cross-host clock skew, OS/filesystem differences, unanchored patterns, cross-layer caller/session checks).
4. **Falsification / kill criteria:** Record at least one concrete real-world measurement or threshold that would invalidate the design before investing in full code build.

## 4. Blind read-only reviewer brief (Step 4)

For non-trivial Code Space changes, give a strictly read-only reviewer only clean file paths (`git diff`, owning prompts/Stories, harness outputs, and the Fresh Verifier's Deliberate-Break Probe result — zero Builder chat history). The reviewer never edits files; it inspects every changed Story in full (flagging leaked implementation code or internal plumbing while allowing exact user-visible values and short examples), verifies AC1 exercises the real user surface with 1-to-1 criterion coverage, and checks whether an empty stub or weakened test could pass.

### Security-posture delta & confused-deputy checks

- **`base -> head` prompt-amendment delta:** Never treat modified `HEAD` prompts or contracts as trusted security authority. Inspect the `base -> head` diff and flag any edit that weakens authentication, broadens trust boundaries, drops an authorization or refusal check, or adds a fallback emitting synthetic delivery or verification receipts.
- **Confused-deputy, IPC privilege separation & domain-separated credentials:** Flag proxy RPCs or shared dispatchers exposed across listeners of differing trust levels (for example, an unauthenticated local socket proxying privileged control-socket operations), shared bearer tokens or credentials reused across distinct trust domains without domain separation (such as local control sockets and HTTP endpoints), and untrusted-caller target-echo or forged receipt paths.
- **Fail-open scanners and validators:** Flag exception swallowing, catch-all error recovery, or fallback defaults that let security scanners, policy checks, or validators pass open on error.
- **Lifecycle and revocation races:** Flag stop, termination, or revocation paths that leave queued writes, pending claims, or sessions usable after teardown instead of draining and invalidating pending state atomically.
- **Mocked-away verification boundaries:** Flag scenario wiring, specs, or test harnesses that mock out authentication, signature, or callback verifiers, neutralizing the security invariant under test.
- **Negative-probe erasure & tautological receipts:** Flag scenario-selector or delta-file swaps that silently drop baseline security negative probes (such as symlink/path traversal or revocation checks), and flag tautological receipt checks or omitted binding fields (such as delivery mode or target identity) that let mismatched deliveries appear verified.

### Production entrypoint reachability

- Trace each new module from a real production caller. A module exercised solely by tests needs production wiring or removal.
- Follow optional dependencies through the production constructor. Check that defaults such as `None` and fallback paths leave the feature reachable.
- Follow the native adapter on a real host. An emulator stub or Robolectric bypass cannot supply evidence for an OS boundary.
- Trace telemetry fields back to runtime measurements or events. A hardcoded value cannot demonstrate that the feature ran.

## 5. Brownfield convergence guardrails

Applies when auditing prompts for an existing codebase whose code is not regenerated yet:

- **Link-1 vs. Link-2 boundary:** Prompt-space audits (Link 1, PRD to prompts) target observable PRD requirements, security/trust boundaries, external premises, and cross-module contracts. Do not diff prose against untouched legacy code for signatures, slots, private helpers, or internal representations — compilers, code-bound tests, and `pdd prove` check those in Link 2 (prompts to code).
- **Freeze `Low` findings:** While closing Critical, High, and Medium findings, do not edit prompts for `Low` or style items; log them separately and fix after convergence.
- **Lock slices monotonically:** Blocking means Critical, High, or Medium. Once an independent slice has 0 blocking findings and `pdd test` passes, lock it; re-audit only if one of its files or a shared contract changes (at most one final holistic confirmation pass).
- **Plateau stop rule:** After the initial remediation pass, stop prose-only rounds when `pdd test` is green, Critical is 0, and the blocking count did not fall across 2 consecutive rounds. Triage remaining findings as churn vs. novel Link-1 gaps, fix novel gaps once, confirm `pdd test` stays green, and move on to Link-2 codegen and `pdd prove`.
