# Prompting guide

Each owned module has one `.prompt.md`. It says **what the module promises and why**. It never says how: helpers, data structures, and algorithms stay free.

You do not have to write prompts by hand. Tell `/pdd` (`$pdd` in Codex) what you want in plain English. Your coding agent authors the prompt, draws its visual card with `pdd draw`, and pauses for your review.

**Have 2 minutes?** Read [How to ask](#how-to-ask) and [The fixed top and plain body](#the-fixed-top-and-plain-body). Read the rest when you review your first prompt.

## The core files

Before writing product code, your agent creates small authored files and deterministic visual cards:

| File | What it answers |
|---|---|
| **Story** (`user_stories/play-tictactoe.md`) | What does a person do, and what do they see? |
| **Prompt** (`prompts/tictactoe.prompt.md`) | What does this module promise, and why? |
| **Prompt card** (`.pdd/cards/tictactoe.prompt.svg`) | Visual card of inputs, outputs, and dependencies drawn offline by `pdd draw`. |
| **UI mockup** (`prompts/views/ready__board.ui.svg`) | Realistic SVG screen layout for a UI screen prompt. |
| **Test** (`tests/play-tictactoe.json`) | Which exact cases prove the Story? |

The prompt is the source of truth. Your agent builds code from it and places one ownership line in the first 4 KiB of each owned file:

```js
// Prompt: prompts/tictactoe.prompt.md
```

When behavior changes, update the prompt first and let the code follow.

## How to ask

Type `/pdd` in Claude Code or Antigravity (`$pdd` in Codex), then state **who** does **what** and **what they see**:

| Weak ask | Strong ask |
|---|---|
| Make a game | Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button |
| Fix the export | The export button does nothing on Safari. It must download `orders.csv`. |
| Add validation | Refuse an order with 0 items. Show "Add at least one item" and save nothing. |

Four habits make a strong ask:

1. **Use real values.** Write `"Sam"`, `"08:30"`, and `"$9.00"` instead of `"a user"` or `"some amount"`.
2. **State the failure case.** Say what happens on bad input and what stays unchanged.
3. **Say what must not change.** Example: `"Clicking a filled square does nothing."`
4. **Ask for one thing at a time.** Two features are two separate asks.

## What a Story looks like

A Story covers one cohesive user loop (`<= 35` lines, 1–6 criteria) so you can read and approve it in under a minute:

```markdown
# Play a game of Tic-Tac-Toe

As a player sharing a screen with a friend, I want to take turns placing X and O on a 3x3 board, so that we see who wins and can start a new game cleanly.

## Acceptance criteria

1. **open-board** Opening the game shows an empty 3x3 grid, status "Player X's turn", and a "New Game" button.
2. **first-move** Clicking the top-left square places "X" there and changes the status to "Player O's turn".
3. **filled-square** Clicking an already filled square does nothing and keeps the current player's turn.
4. **win-line** Completing a row, column, or diagonal highlights the three winning squares, shows "Player X wins!" (or "Player O wins!"), and ignores further board clicks.
5. **draw-board** Filling all 9 squares with no winner shows "Draw!".
6. **new-game** Clicking "New Game" clears all 9 squares and resets the status to "Player X's turn".
```

<details>
<summary>Non-UI example: a tiny CLI Story</summary>

PDD works the same way for CLIs, HTTP APIs, and pure logic modules:

```markdown
# Finish a task

As a person keeping a to-do list in the terminal, I want to mark a task as done, so that I see what is left.

## Acceptance criteria

1. **done-task** `todo done 4` prints "Done #4: Call mom", exits with code 0, and saves task #4 as done.
2. **other-tasks-unchanged** Task #1 stays not done.
3. **missing-task** `todo done 9` prints "todo: no task #9" to stderr, exits with code 1, and saves nothing.
```

Run `pdd finish-a-task` to run `todo done 4` in a real shell before writing code.

</details>

## The fixed top and plain body

A prompt serves two readers at once: a person who must understand the module in 30 seconds, and tools (`pdd draw`, `pdd lint`, `pdd test`) that extract exact wiring and verify every rule. To serve both cleanly, **the top of the page has a fixed order for the tools, and the body below `</details>` is plain human writing**.

### Worked domain example

````markdown
# Order placement

Takes coffee orders at the counter and keeps them for the kitchen.

The kitchen cooks from this list. A bad order or a repeated order must never reach it.

**In short**
- Starts when a barista sends a new order, or when the kitchen marks one ready.
- Limits: 1 to 10 items in one order.
- When it says no: the barista or kitchen gets one code, and nothing is saved.

<!-- Run pdd draw to insert the prompt card image here. -->

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `place_order` | [OrderRequest](../../contracts/orders.md#orderrequest) | `{ ok, order?, error? }` | `empty_customer`, `invalid_items`, `duplicate_order` | `orders_store.get`, `orders_store.put` |
| `mark_ready` | `{ id: text }` | `{ ok, order?, error? }` | `not_found`, `already_ready` | `orders_store.get`, `orders_store.put` |

## Shared state

- `orders` — `r/w` — [Order](../../contracts/orders.md#order) records

## External ports

- `orders_store.get`
- `orders_store.put`

## Dependencies

- [Order](../../contracts/orders.md#order)
- [OrderRequest](../../contracts/orders.md#orderrequest)

</details>

## One order from counter to pickup

At 08:15 barista Sam sends order `ord-42` for Riley with `Flat white` and `Croissant`. The order is saved as `Ordered`. At 08:19 the kitchen marks `ord-42` ready. Its status becomes `Ready`, and Riley picks up the coffee.

## Counter and kitchen rules

An order starts as `Ordered`. The kitchen marks it `Ready`. **An order never moves back from `Ready` to `Ordered`.**

When an operation says no, it saves nothing. It answers `ok: false` with one code in `error`.

### `place_order`

**A barista sends a new order with a customer name and 1 to 10 items, and it is saved as `Ordered`.**

```mermaid
flowchart TD
  A["A barista sends an order"] --> B{"Customer name given?"}
  B -- No --> N1["Refuse a blank name"]
  B -- Yes --> C{"Item count allowed?"}
  C -- No --> N2["Refuse the item count"]
  C -- Yes --> D{"Order identifier in use?"}
  D -- Yes --> N3["Refuse a repeated order"]
  D -- No --> E["Save the order"]
```

It says no in the first of these cases that is true:

1. the customer name is blank after trimming → `empty_customer`
2. there are no items, or more than 10 → `invalid_items`
3. the `id` is already taken → `duplicate_order`

The saved order comes back with `ok: true`. The limit of 10 keeps the kitchen queue short. Sam sends order `ord-43` for Riley with 11 drinks and gets `invalid_items`.

### `mark_ready`

**The kitchen says that an order is ready for pickup.** The order becomes `Ready` and comes back with `ok: true`.

It says no when:

- no order has this `id` → `not_found`
- the order is already `Ready` → `already_ready`

For example: the kitchen marks `ord-42` ready a second time at 08:20. The answer is no, with `already_ready`, and nothing changes.
````

### Fixed top order (five structural rules)

1. **Top order:**
   - Optional YAML frontmatter for `kind: native-only` adapters (`kind`, `reason`, optional `owns`, and optional `prompt_svg: true|false`) or `prompt_svg: true|false` alone.
   - `# Title`
   - **One self-contained plain sentence** saying what the module does. Never open with `"Own crates/..."` or jargon that requires another page. If a part's name is not self-explanatory, define it right there (for example, `"the relay is the server between the phone and the computers"`).
   - **One or two plain reason sentences** naming the harm the rules prevent. Never put a `"Why:"` label in front.
   - **Bold `**In short**` summary** with three crisp bullets so a reader scanning only the top knows the essentials:
     - `Starts when ...`
     - `Limits: ...` (with concrete numbers)
     - `When it says no:` / `When it fails:` (what a person notices)
   - **UI screens only:** visible `## Appearance` (`Fidelity: Relational|Measured|Exact` + `.ui.svg` mockup links) between `**In short**` and the SVG card.
   - **Prompt card image:** Run `pdd draw` to insert the image link and write the SVG under `.pdd/cards/`. Tiny helpers with nothing for a table omit both the card and `<details>`.
   - **ONE collapsed `<details><summary>Inputs, outputs &amp; dependencies</summary>` block** with one blank line directly after `</summary>` and one blank line directly before `</details>` so GitHub renders tables cleanly.
2. **The `<details>` block holds names, shapes, and links — never rules.** Any sentence with `"never"`, `"must"`, or `"only when"` is a rule and belongs in the body.
   - Include one table with `Takes` and `Returns` columns (plus `Errors` for caller codes and `Calls` for ports and peer operations). Link contract sections in cells when a shape is a shared record.
   - Pick the table heading by module kind:
     - `## Interface` — testable domain or logic module
     - `## Commands` — testable CLI, with `Entry: main({ argv, stdin? })` on its own line above the table
     - `## Controls` — UI screen (with `Tag#id` column and a `Display-only:` line below the table)
     - `## Routes` or `## Port bindings` — `kind: native-only` adapter
   - The first column names the row (`Operation`, `Command`, `Control`, `Route`, `Trigger`, `Port`, or `Function`). Put operation, command, and route names in backticks; give controls their visible label.
   - After the table come `## Screen state` (screens), `## Shared state` (`key` — `reads` or `r/w` — linked record), `## External ports` (names, plus short shape when no contract holds it), `## Port bindings` (ports an adapter provides), and `## Dependencies` **last**. Omit any empty section.
3. **Natural body headings:** Start the body below `</details>` with any natural `##` heading of your choice. Never write `## Domain decisions` or engineer headings such as `Boundary and runtime contract`, `Error mapping and failure behavior`, or `Real-host verification cases`. Never start a body heading with a reserved plumbing word (even with `Public` in front): `Operations`, `Interface`, `API`, `Commands`, `Functions`, `Methods`, `Handlers`, `Ports`, `External ports`, `Port bindings`, `Resources`, `Tools`, `Calls`, `Dependencies`, `Appearance`.
4. **Operation sections:** Every operation of a testable module gets a `` ### `op_name` `` section using the exact lowercase name from the table (letters, digits, and `_`) and nothing else on the heading line, placed under whatever `##` chapters fit naturally.
5. **Be exact where a test looks:** Every code, number, unit, and visible string checked by a Story goes in backticks, word for word. Every code in `Errors` has its case in the body. Be explicit about missing vs. `null` vs. empty vs. `0` vs. `false`, trimmed vs. raw, and before vs. at a limit.

### Each fact has one home

| Home | Owns |
|---|---|
| `contracts/<topic>.md` | What each shared record is: field names, types, allowed values, starting values, and formats. Name and link the record once in the body instead of re-listing its fields. |
| `<details>` block | Wiring: operation/control/route names, `Takes`/`Returns` shapes, error code list, calls, `Tag#id` selectors, screen state first values, state keys, port names, and dependency links. |
| Plain body | Decisions: who acts, limits, check order, the case behind each refusal, what changes afterward, exact visible texts, and reasons. A reader never has to open `<details>` or a contract to follow the body, so restate headline numbers in plain words where they matter. |

## Writing the plain-English body

Everything below `</details>` is yours to shape around the module: a lifecycle tells its lifecycle, a screen tells what the person sees and then what each tap does, and a larger module groups operations into natural chapters named after what people do.

- **Open every body with one short real run.** Start the first chapter by walking one named person (such as Sam) through the good path in 4 to 8 short sentences using real values (`"At 12:01 Sam's computer studio-mac says Claude waits..."`). Show only the good path; the sections below hold the rules, refusals, and edge examples without repeating the whole run.
- **Put one bold takeaway sentence in each section.** Bold exactly one complete rule sentence per section so someone reading only the bold lines learns every rule that matters most. Remove stray bold emphasis from running prose.
- **Give one `For example:` sentence wherever a rule has numbers or an order.** Place one concrete example with real values right after the rule (`"For example: Sam sends a second, blank reply at 12:05. The answer is no, with \`already_replied\`, not \`empty_reply\`."`).
- **Write plain refusal lines or a top-to-bottom table.** State shared refusal behavior once near the top (`"When an operation says no, it saves nothing..."`), then write `case in plain words → \`code\``. When check order decides the answer or a refusal still saves something, use a numbered list or a top-to-bottom table (`# | Case | Answer`) and state that the first matching row wins.
- **Use short sentences and common words.** One idea per sentence, active voice. Split sentences that need brackets, semicolons, or a third comma. Write **"save"** (not "persist"), **"doing it twice changes nothing"** (not "idempotent"), and **"it says no"** (not "is refused with").
- **Say the value, not the field.** Write `"its summary reads \`Disconnected by owner\`"`, not `"sets \`status_summary\` to \"Disconnected by owner\""`. Name a field only when two fields could be confused.
- **Say the fact, not the plan label.** Readers do not know internal plan labels (`Slice 1`, `Premise P1`, `bound ports`, `pdd test`). Write the plain fact instead (`"For now, only Claude raises a question."`).
- **One word, one meaning.** Pick one term per concept (`refusal` or `failure`, `status` or `state`) and keep it consistent across the page. When two rules could appear to clash, draw the line in one sentence.
- **Say what, never how.** Keep imperative load-and-save plumbing, pseudocode, `===`, `&&`, helper names, and port signatures out of domain prompts.
- **Give the reason for any surprising rule** in one short sentence next to the rule.

### When to draw a Mermaid diagram

- **Use one clean `flowchart TD` (4–10 boxes) — at most one diagram per prompt.** Prefer `flowchart TD` over `stateDiagram-v2` (state diagrams crowd labels and cross arrows on GitHub).
- **When to draw it (non-UI prompts only):** draw one `flowchart TD` when the module manages **3+ states**, has **fallback/multi-tier routing**, or has **4+ ordered checks**. Put it right after the main operation'''s bold sentence, showing the main decision path with crisp diamonds, short 1–2 word arrow labels (`Yes`/`No`), and grouped simple checks (`"Request valid?"`).
- **No codes, numbers or field names in boxes** (plain words and state names are fine). Use short IDs (`A`, `B`, `N1`, never `end`), quote punctuation, omit styles/`classDef`.
- **Skip UI screens (`.ui.svg`) and simple helpers** (< 3 states and < 4 ordered checks, even with 2 refusals).

### Four tests before you finish

Run every prompt through these four checks:

1. **The 30-second test.** Read only headings, bold sentences, diagrams, and the first sentence of each section. Do you know what the module does and what it never does? Cut any paragraph a reader would not miss.
2. **The stranger test:** Can a new teammate understand every sentence on first read without opening `<details>` or reading code? Any sentence that reads like field-assignment plumbing fails.
3. **The test-writer test:** Can someone write the exact expected value of every Story check from this page and its linked contract sections alone? `"Handles bad input"` fails — name the case and the exact answer.
4. **The twin test:** Delete any sentence that repeats `<details>`, a contract, or the sentence before it unless a person needs it to follow a rule. If sections all share the same mechanical skeleton, merge small sections and give space to the hard rules.

The stranger test removes machine detail; the test-writer test stops you from removing required facts. A prompt must pass both.

- **Bad:** `"A blank \`customer\` (after trimming whitespace) is refused with \`empty_customer\`. Otherwise sets \`status\` to \"Ordered\", sets \`created_at\` to \`now\`, calls \`orders_store.put\` and returns \`ok: true\` with \`order\`."`
- **Good:** the `place_order` section in the worked example above.

## UI screens

A UI screen follows the same fixed top and plain body with two screen-specific rules:

1. **Visible `## Appearance` before the card:** Place `## Appearance` (with `Fidelity: Relational|Measured|Exact` and `![...](views/<state>__<layout>.ui.svg)` links) directly between `**In short**` and the `<stem>.prompt.svg` card.
2. **Selectors and state stay inside `<details>`; the body speaks only in what the person sees.** Put every interactive control in `## Controls` (`Tag#id` column, plus a `Display-only:` line below the table) and every screen state field in `## Screen state`. Below `</details>`, name controls by their visible labels (`**New Game**`, `Send`) and put exact visible text in backticks — keep `button#id`, `span#id`, and `state.*` names completely out of body prose.

Give every action a button whose `value` matches its action name, and read button actions from `event.value` (falling back to `event.target` when `value` is null). Keys may repeat actions (name them by browser key name such as `ArrowUp`, `Enter`, `Escape`, or `p`). State what a tap never does when that is the point of the screen (`"Opening a card never sends a reply"`). When a screen spawns or orders varying items, state the exact deterministic rule or accept a seed.

Screens are **responsive by default** across phone, tablet/iPad, and desktop: paint the page canvas (`body`) full-bleed across the viewport, keep the inner layout fluid (centered `~480–600px` max-width for focused single-column tools, or responsive multi-column layouts for dashboards and boards), and treat `.ui.svg` mockups as design references rather than frozen pixel boxes (draw separate `__phone`, `__tablet`, or `__desktop` views when desktop and mobile genuinely diverge; in Try preview, `__phone` opts into a phone frame automatically while other layouts render full-width responsive). Style error states and banners in clear red/danger styling (never green or neutral success styling — reserve green for success/online and amber for warnings/pending) and map internal port, mock, fixture, or runtime failures to short, plain, actionable user-facing copy. See [Screens, mockups, and diagrams](../skills/pdd/references/screens.md) for the screen layout and mockup rules.

### Worked UI screen example

````markdown
# Tic-Tac-Toe

Shows a 3x3 Tic-Tac-Toe board where two friends take turns placing X and O on one screen.

A move on a taken square or after the game ends breaks a fair match. Clearing the board must start a clean round with no leftover marks.

**In short**
- Starts when two players open the screen for a match, with player `X` to move first.
- Limits: 9 squares on one 3x3 board, and one mark per square.
- When a click is ignored: the square and the turn stay unchanged.

## Appearance

Fidelity: Relational

![Empty board, X to play](views/ready__board.ui.svg)

<!-- Run pdd draw to insert the prompt card image here. -->

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Board squares | `button#cell-0` .. `button#cell-8` | `click` (`value`: `cell-0` .. `cell-8`) | `state.board`, `state.turn`, `state.outcome` | — |
| **New Game** | `button#new-game` | `click` (`value`: `new-game`) | `state.board`, `state.turn`, `state.outcome` | — |

Display-only: status line `p#status`.

## Screen state

| Field | First value | What the person sees |
|---|---|---|
| `state.board` | 9 empty squares | the 3x3 grid |
| `state.turn` | `"X"` | status line `Player X's turn` |
| `state.outcome` | `"playing"` | winning highlight or draw status once the match ends |

</details>

## One round with Sam and Riley

Sam plays `X` and Riley plays `O`. They open the game and see an empty 3x3 grid with `Player X's turn`. Sam clicks the top-left square, which shows `X`, and the status switches to `Player O's turn`. After five more turns, Sam completes the top row. The three top squares highlight, the status reads `Player X wins!`, and further board clicks do nothing. Riley clicks `New Game` to clear all nine squares and start again with `Player X's turn`.

## What the players see

At first open, all nine squares are blank, the status reads `Player X's turn`, and `New Game` sits below the board. **The status line always shows one of five exact texts.** It reads `Player X's turn`, `Player O's turn`, `Player X wins!`, `Player O wins!`, or `Draw!`.

## Taking turns

Players alternate `X` and `O`, starting with `X`. **Clicking a taken square or any square after a win or draw does nothing.** Winning lines are the three rows, three columns, and two diagonals. When a move completes a line, those three squares highlight and the board stops taking moves. When all nine squares fill with no winning line, the status shows `Draw!`.

For example: Sam places `X` in the top-left square, and Riley clicks that same square next. The square stays `X` and the status stays `Player O's turn`.

## `New Game`

**Clicking `New Game` resets the match at any moment.** All nine squares clear, any winning highlight disappears, and the turn returns to `Player X's turn`.
````

## Adapters (`kind: native-only`)

An adapter touches the real world — live HTTPS sockets, pseudo-terminals, OS signals, session cookies, or database files — so `pdd test` cannot fake it and it has `0` Stories. Start the file with YAML frontmatter holding only `kind` and `reason`:

```yaml
---
kind: native-only
reason: live HTTPS sockets, session cookies, and OS cryptographic randomness cannot be faked by simulated ports
---
```

Keep dependency direction clean: a checkable domain prompt never lists a `kind: native-only` adapter under `## Dependencies`. Instead, the adapter depends on the checkable domain prompt(s) it wires.

An adapter must be complete enough for an engineer to build from it alone, yet written for a person first:

1. **Use `## Routes` or `## Port bindings` inside `<details>`.** Keep the same fixed top (`# Title`, plain sentence, reason, `**In short**`, card image, `<details>`).
2. **Never use engineer labels as headings** (never `"Boundary and runtime contract"`, `"Error mapping and failure behavior"`, or `"Real-host verification cases"`).
3. **Tell the adapter as one real run.** Walk one named person (such as Sam) through a complete end-to-end run with real values — real routes, real headers, real IDs, real timings, and exact wire formats or file permissions at the step where they occur. Follow with any rules the run did not cover.
4. **Give failures as one table:** `What goes wrong | What the person or caller sees | What the adapter does next`.
5. **Finish with `## Checks on a real machine`:** a short numbered list of unmocked probes on a real host and what each must show.

## How prompts share contracts

Under `## Dependencies` at the end of `<details>`, link each required shared contract section by exact heading anchor — for example `[Order](../../contracts/orders.md#order)` for `### Order`. A link without a `#section` anchor loads the entire file, even when another link names a specific section. Every contract link anywhere in the prompt counts toward the **64 KiB per-prompt contract cap** (`referenced-contract-cap-exceeded`).

Group 3–8 related entities in each `contracts/<topic>.md` with a compact Mermaid `erDiagram` under `## Entity map`, saved records (with one `Writer:`) under `## Records`, and unsaved messages under `## Messages` using the four-column table (`Field | Type | Req | Rules`). Index writers and topic sections in `contracts/world.md`. See [Build a whole product](build-a-whole-product.md) and the [product reference](../skills/pdd/references/product.md#1-stage-0-map-plan-contracts-and-architecture).

## What a test looks like

A test pairs concrete inputs with the exact results promised by your Story:

| Case | Input | Expected result |
|---|---|---|
| Open board | Open the game | Empty 3x3 grid, status `"Player X's turn"`, `"New Game"` button visible. |
| First move | X clicks top-left square | Top-left square shows `"X"`. Status shows `"Player O's turn"`. |
| Filled square | O clicks top-left square | Nothing changes. Turn stays with O. |

Your agent writes these cases in `tests/<slug>.json`, verifies them offline with `pdd draw --check` and `pdd lint`, and shows you a concise summary table before coding.

<details>
<summary>See the compact JSON scenario file your agent writes</summary>

```json
{
  "entry_path": "prompts/tictactoe.prompt.md",
  "steps": [
    {
      "id": "open-board",
      "op": "render",
      "input": { "state": {} },
      "checks": {
        "open-board": [
          ["html_text", "p#status", "=", "Player X's turn"],
          ["html_exists", "button#new-game"]
        ]
      }
    },
    {
      "id": "x-plays-top-left",
      "op": "handle_event",
      "input": {
        "state": { "$step": "open-board#/state" },
        "event": { "kind": "button", "target": "cell-0", "value": "cell-0" }
      },
      "checks": {
        "first-move": [
          ["html_text", "button#cell-0", "=", "X"],
          ["html_text", "p#status", "=", "Player O's turn"]
        ]
      }
    }
  ]
}
```

</details>

## What to check when you review (60-second checklist)

When your agent pauses before coding, check five things:

1. **Is every rule your decision?** Read `**In short**` and the bold takeaway sentences first; correct anything the agent guessed.
2. **Are expected results exact?** Verify wording, numbers, units, and error codes in backticks.
3. **Are failure cases covered?** Bad input must leave state clean and return the right code or message.
4. **Run it yourself.** Run `pdd .` (or `pdd prompts/<app>.prompt.md`) and interact with the live preview on the Prompt Interpreter.
5. **Is the scope small?** One Story covers one clear user loop.

## How to reply

Reply in plain English — no special approval phrase is needed:

```text
Looks good. Build it.
```

Or ask for a change:

```text
Change this: when X wins, let O move first in the next round. Show me again.
```

A question or change request is never treated as approval. Your agent updates the prompts, refreshes cards with `pdd draw`, and shows you again. *(To skip the pre-code pause, add `"all the way"` to your ask.)*

**Expected values always come from you.** If a test fails, your agent fixes the prompt or the code — it never quietly weakens expected values to make a test pass.

## Words on this page

| Word | Meaning |
|---|---|
| **Prompt** | A `.prompt.md` file stating what one module promises and why. It is the source of truth. |
| **Prompt card** | A `<stem>.prompt.svg` card rendered offline by `pdd draw` from the `<details>` block. |
| **Story** | A short file stating what a person does and sees (`1–6` numbered criteria). |
| **Criterion** | One numbered observable check inside a Story. |
| **Prompt Interpreter** | Runs prompts live (`pdd .`) and verifies Stories (`pdd test`) before code exists. |
| **`pdd prove`** | Automated check that the real code matches the prompts on real user paths. |

## Full agent specification

Your coding agent follows the canonical references bundled inside `/pdd`:

- Prompt layout, clear rules, ports, and approvals. [Prompting guide for agents](../skills/pdd/references/prompting.md)
- Stories, compact JSON scenarios, worlds, and simulation bindings. [Story guide](../skills/pdd/references/stories.md)
- [Screens, mockups, and diagrams](../skills/pdd/references/screens.md) — Screens in prose, `.ui.svg` mockups, `Fidelity:`, timers, keys, and screen checks.
- [Multi-part products and contracts](../skills/pdd/references/product.md) — Maps, plans, topic contracts, and `product/architecture.md`.
- [Code Space](../skills/pdd/references/code-space.md) — `// Prompt:` ownership headers, `kind: native-only` adapters, brownfield adoption, and `pdd prove`.
- [Review checklist](../skills/pdd/references/review.md) — Reader checks, `pdd lint --ai`, premise checks, and blind review.
- [The `/pdd` skill](../skills/pdd/SKILL.md) — Step-by-step workflow your agent follows.

In your terminal, `pdd help prompting` prints a short reminder and the paths to the installed guides.
