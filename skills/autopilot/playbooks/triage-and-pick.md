# Triage and pick against North-Star `PRD.md`

Recompute every open issue cleanly against `origin/<base>:PRD.md` and `.pdd/autopilot/triage.md` on every tick. Never maintain a `seen_issues` cursor and never truncate pagination (`per_page=100` across all `Link: rel="next"` pages).

**Product authority rule:** `origin/<base>:PRD.md` is the primary authority for product direction, principles, and scope — always outranking noisy, vague, or unaligned GitHub issue prose. Resolve ambiguity from `PRD.md` and existing owning prompts first; adapt aligned goals to simpler PRD-compliant surfaces (`adapted: true`, 0 pings) rather than guessing from issue text or bouncing routine questions back to a person.

## 1. Decision order (first match wins)

| # | Test | Verdict | Human pings |
|---|---|---|---|
| 0 | Open PR, active assignee, or unmet dependency (deterministic, 0 AI calls) | `waiting` with `wait_on` | 0 |
| 1 | Every criterion already holds on `origin/<base>`, or duplicate | `settled` with commit/PR evidence | 0 |
| 2 | Another repo owns it in `PRD.md` Ownership table, or must change first | `cross-repo` with public-safe `target` alias | 0 |
| 3 | Breaks a documented promise (prompt, Story, doc, PRD) and reproduces | `ready`, `kind: "bug"` (requires non-empty `repro`) | 0 |
| 4 | Serves a `PRD.md` Core Loop and conflicts with no clause | `ready`, `kind: "enhancement"` | 0 |
| 5 | Goal aligns with `PRD.md`, but proposed surface breaks a principle (e.g. new verb/flag) | `ready`, `kind: "enhancement"`, `adapted: true` (build simpler form, `surface_delta: []`) | 0 |
| 6 | Contradicts a `PRD.md` clause with no aligned version, or maintainer demanded the conflicting form | `needs-person` (exact quote + options `A`/`B`/`C`) | 1 card |
| 7 | No PR can do it (live ops, IAM, billing, credentials) | `needs-person`, `kind: "ops"` | 1 card |

- **Split issues:** populate `parts[]` with independent sub-verdicts.
- **Protected files are a merge hold, not a question:** build and prove them, then let `check-policy` hold merge for a person.
- **Decision key:** hash `title`, `body`, `state`, sorted `labels`, `trusted_comments`, `dependency_states`, `prd_blob_sha`, `triage_blob_sha`, and `prompt_version`. Exclude `base_short_sha`, `updated_at`, and Autopilot comments so moving `main` never livelocks triage.

## 2. Code-enforced `pdd.autopilot.triage.v2` schema

```json
{
  "schema": "pdd.autopilot.triage.v2",
  "issue": 3852,
  "decision_key": "sha256:...",
  "verdict": "ready",
  "kind": "enhancement",
  "adapted": true,
  "cites": [{ "file": "PRD.md", "clause": "P2", "quote": "Fix or extend an existing command before adding a verb" }],
  "evidence": [{ "path": "prompts/cli/prove.prompt.md", "finding": "existing surface" }],
  "goal": "Catch defects using a reviewer that cannot see the code",
  "plan": "Extend `pdd prove` rather than adding a new subcommand",
  "surface_delta": [],
  "wait_on": [],
  "target": null,
  "parts": [],
  "ask": null
}
```

- **Exact quotes:** every `cites[].quote` for `PRD.md` must be an exact substring of `origin/<base>:PRD.md`.
- **No weak escalations:** `needs-person` without a valid conflicting `PRD.md` quote or all three `A`/`B`/`C` options is rejected in code and retried once by another model family.
- **No disguised features:** `kind: "bug"` requires a cited promise/evidence and non-empty `repro`.
- **Zero private leaks:** public repositories use aliases only (`hosted-runtime`, `cloud-platform`, `downstream-product`). Mentioning a mapped private repo name fails closed with `private_name_leak`.
- **Allowed verdicts only:** `waiting`, `settled`, `cross-repo`, `ready`, `needs-person` (retired labels like `paused-design` or `needs-beef` are rejected).

## 3. `[DECIDE]` choice cards (`<= 10` lines)

```text
[DECIDE] #<issue>: <goal>
Wants: <requested change>
Conflicts with PRD.md <clause>: "<exact quote>"
A) Update PRD.md with <clause> and build.
B) Build simpler aligned alternative (<details>).
C) Close as won't-do.
Recommended: B. <one-line rationale>
Reply A, B or C. Until then this issue waits and other work continues.
```

Only repo owner or `stage_approvers` logins count as replies. Choosing `A` opens a one-line `PRD.md` PR for human merge.
