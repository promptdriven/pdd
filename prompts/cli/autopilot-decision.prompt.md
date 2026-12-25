# Autopilot PRD decision validator and choice card renderer

Validates structured `pdd.autopilot.triage.v2` issue decisions against `origin/<base>:PRD.md` (the primary authority for product direction and scope over noisy or vague issue prose) and `.pdd/autopilot/triage.md`, rejects unsupported escalations or private repository leaks, and renders compact three-option `[DECIDE]` cards.

Without code-enforced citation checks, models invent nonexistent `PRD.md` rules, escalate routine enhancements instead of adapting them to a simpler surface, disguise features as bugs without reproductions, or leak private repository names onto public issues. Checking quotes, options, reproductions, and alias leaks in code keeps every escalation grounded and silent adaptations safe.

**In short**
- Starts after a read-only triage agent emits a `pdd.autopilot.triage.v2` decision JSON and before any action or `[DECIDE]` card is posted.
- Limits: every `PRD.md` quote must be an exact substring of `origin/<base>:PRD.md`, `needs-person` requires a conflicting quote plus exact options `A`, `B`, and `C`, and rendered `[DECIDE]` cards stay within `10` lines.
- When it says no: returns `ok: false` with exact violation codes (`invalid_schema`, `invalid_verdict`, `invalid_kind`, `invalid_prd_quote`, `invalid_triage_quote`, `missing_conflict_quote`, `invalid_choice_options`, `missing_bug_repro`, `missing_settled_evidence`, `missing_cross_repo_target`, `private_name_leak`, or `not_a_choice_card`) and sets `retry_other_family: true` when a `needs-person` decision lacks valid conflict proof.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/autopilot-decision](../../.pdd/cards/cli/autopilot-decision.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `validate_decision` | `{ decision: DecisionRecord, prd_md?: text, triage_md?: text, private_aliases?: object, is_public_repo?: bool }` | `{ ok: bool, violations: { code: text, message: text }[], retry_other_family: bool }` | — | — |
| `render_card` | `{ decision: DecisionRecord, private_aliases?: object, is_public_repo?: bool }` | `{ ok: bool, card?: text, error?: text }` | — | — |

## Dependencies

- [DecisionRecord](../../contracts/autopilot.md#decisionrecord)

</details>

## Verifying issue triage against the North-Star PRD

Maya triages issue `#3852`, which asks for a new `pdd audit` subcommand to run blind probes. Because `PRD.md` clause `P1` says `"Extend an existing command before adding a verb"`, her triage decision sets `verdict: "ready"`, `kind: "enhancement"`, `adapted: true`, `surface_delta: []`, `ask: null`, and cites `P1` verbatim. `validate_decision` verifies that the cited quote appears verbatim inside `prd_md`, confirms no private repository name leaked, and returns `ok: true` with zero human pings. On issue `#3935`, where a maintainer explicitly requests a new config section in `pdd.json`, her decision sets `verdict: "needs-person"`, cites `P1` verbatim, and supplies options `A`, `B`, and `C` with `recommended: "B"`. `validate_decision` passes, and `render_card` returns a concise `[DECIDE]` card ready to post. **Every citation is checked verbatim against `origin/<base>:PRD.md`, and unsupported `needs-person` verdicts are rejected in code.**

### `validate_decision`

**Verifies schema, allowed verdict/kind labels, verbatim PRD and triage quotes, conflict and 3-option rules for `needs-person`, bug reproduction evidence, and public-repo private-name leak protection.**

```mermaid
flowchart TD
  A["Receive triage v2 decision"] --> B{"Schema and verdict allowed?"}
  B -- No --> N1["Reject invalid label"]
  B -- Yes --> C{"All quotes exact substrings?"}
  C -- No --> N2["Reject bad quote"]
  C -- Yes --> D{"Verdict rules satisfied?"}
  D -- No --> N3["Reject and flag retry if ask unsupported"]
  D -- Yes --> E{"Any private name leaked?"}
  E -- Yes --> N4["Block private leak"]
  E -- No --> F["Accept decision"]
```

Check every rule below and append each failing code to `violations`. Set `ok` to `true` only when `violations` is empty. Set `retry_other_family` to `true` when `decision.verdict` is `"needs-person"` and violations include `missing_conflict_quote`, `invalid_prd_quote`, or `invalid_choice_options`; otherwise set `retry_other_family` to `false`.

- `decision.schema` is not `"pdd.autopilot.triage.v2"` → `invalid_schema`
- `decision.verdict` is not one of `"waiting"`, `"settled"`, `"cross-repo"`, `"ready"`, `"needs-person"` (for example retired or invented labels such as `"paused-design"`, `"has-open-pr"`, or `"already-fixed"`) → `invalid_verdict`
- `decision.kind` is not `null` and not one of `"bug"`, `"enhancement"`, `"ops"`, or `decision.verdict` is `"ready"` while `decision.kind` is neither `"bug"` nor `"enhancement"` → `invalid_kind`
- Any citation in `decision.cites` has `file: "PRD.md"` and either `prd_md` is missing/empty, `quote` is blank, or `quote` is not an exact substring of `prd_md` → `invalid_prd_quote`
- Any citation in `decision.cites` has `file: ".pdd/autopilot/triage.md"` and either `triage_md` is missing/empty, `quote` is blank, or `quote` is not an exact substring of `triage_md` → `invalid_triage_quote`
- `decision.verdict` is `"needs-person"` and `decision.kind` is not `"ops"`:
  - Must include at least one `cites` entry with `file: "PRD.md"` whose `quote` is a valid exact substring of `prd_md`; otherwise → `missing_conflict_quote`
  - Must include `ask` with non-empty `wants`, non-empty `conflict`, `options` containing exact non-empty string keys `A`, `B`, and `C` (and no missing option), non-empty `rationale`, and `recommended` equal to `"A"`, `"B"`, or `"C"`; otherwise → `invalid_choice_options`
- `decision.verdict` is `"ready"` and `decision.kind` is `"bug"`:
  - Must include a non-empty `repro` string and at least one non-empty citation or `evidence` entry; otherwise → `missing_bug_repro`
- `decision.verdict` is `"ready"` and `decision.kind` is `"enhancement"` with `adapted: true`:
  - Allowed with `ask: null` and `surface_delta: []` so an aligned goal is built in a simpler form without escalating to a person.
- `decision.verdict` is `"settled"`:
  - Must include at least one `evidence` entry with non-empty `path` and `finding`; otherwise → `missing_settled_evidence`
- `decision.verdict` is `"cross-repo"`:
  - Must include a non-empty `target` string; otherwise → `missing_cross_repo_target`
- **Private name leak guard:** When `is_public_repo` is `true` and `private_aliases` is provided (mapping public aliases such as `"cloud-platform"` to private repository names such as `"example-org/private-service"`), inspect all text fields in `decision` (`goal`, `plan`, `target`, `repro`, `evidence`, `cites`, `ask`). If any mapped private repository name (case-insensitive substring, or its repo basename after `/`) appears anywhere in the decision, add violation `private_name_leak`.

For example: a `needs-person` decision with `cites: []` returns `{ ok: false, retry_other_family: true }` with `missing_conflict_quote`, and mentioning `"example-org/private-service"` on a public repo with alias map `{"cloud-platform": "example-org/private-service"}` returns `{ ok: false }` with `private_name_leak`.

### `render_card`

**Renders a sanitized, concise `[DECIDE]` three-option choice card from a valid `needs-person` decision while blocking private repository leaks.**

It says no when:

- `decision.verdict` is not `"needs-person"`, or `decision.ask` is missing required `wants`, `conflict`, `options.A`, `options.B`, `options.C`, `recommended` (`A`/`B`/`C`), or `rationale` → `not_a_choice_card`
- `is_public_repo` is `true` and any mapped private repository name from `private_aliases` appears anywhere in the rendered card → `private_name_leak`

When valid, collapse newlines and control characters in every interpolated field, and return `ok: true` with `card` formatted in at most `10` lines:
- Line 1: `[DECIDE] #<issue>: <goal>`
- Line 2: `Wants: <ask.wants>`
- Line 3: `Conflicts with <ask.conflict>`
- Line 4: `A) <ask.options.A>`
- Line 5: `B) <ask.options.B>`
- Line 6: `C) <ask.options.C>`
- Line 7: `Recommended: <ask.recommended>. <ask.rationale>`
- Line 8: `Reply A, B or C. Until then this issue waits and other work continues.`

**Every rendered `[DECIDE]` card fits within `10` lines, lists all three options `A`, `B`, and `C`, and ends with the exact reply instruction.** For example: issue `#3935` renders `[DECIDE] #3935: ...`, options `A)`, `B)`, `C)`, `Recommended: B. ...`, and `Reply A, B or C. Until then this issue waits and other work continues.`
