# Prompting guide

You do **not** have to write prompt files by hand. Tell `/pdd` what you want in plain English. Your coding agent writes the files, and you review them.

**Have 2 minutes?** Read [How to ask](#how-to-ask). Read the rest when you review your first prompt.

## The three small files

Your agent writes three kinds of files before it writes any code:

| File | What it answers |
|---|---|
| **Story** (`user_stories/play-tictactoe.md`) | What does a user do, and what do they see? |
| **Prompt** (`prompts/tictactoe.prompt.md`) | What must this module do, and why? |
| **Test** (`tests/play-tictactoe.json`) | Which exact cases prove the Story? |

The prompt is the source of truth. Your agent builds code from it and adds a single link at the top of each owned file:

```js
// Prompt: prompts/tictactoe.prompt.md
```

When behavior changes, update the prompt first and let the code follow.

## How to ask

Type `/pdd` (`$pdd` in Codex), then say **who** does **what** and **what they see**:

| Weak ask | Strong ask |
|---|---|
| Make a game | Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button |
| Fix the export | The export button does nothing on Safari. It must download `orders.csv`. |
| Add validation | Refuse an order with 0 items. Show "Add at least one item" and save nothing. |

Four habits make a strong ask:

1. **Use real values.** Write `"Sam"`, `"08:30"`, and `"$9.00"` instead of `"a user"` or `"some amount"`.
2. **State the failure case.** Say what happens on invalid input and what must stay unchanged.
3. **Say what must not change.** Example: `"Clicking a filled square does nothing."`
4. **Ask for one thing at a time.** Two features are two separate asks.

You do not need special syntax. Whenever a product decision is yours, your agent asks.

## What a Story looks like

A Story takes under a minute to read. Here is the Story for Tic-Tac-Toe:

```markdown
# Play a game of Tic-Tac-Toe

As a player sharing a screen with a friend, I want to take turns placing X and O on a 3x3 board, so that we see who wins and can start a new game cleanly.

## Acceptance criteria

1. Opening the game shows an empty 3x3 grid, status "Player X's turn", and a "New Game" button.
2. Clicking the top-left square places "X" there and changes the status to "Player O's turn".
3. Clicking an already filled square does nothing and keeps the current player's turn.
4. Completing a row, column, or diagonal highlights the three winning squares, shows "Player X wins!" (or "Player O wins!"), and ignores further board clicks.
5. Filling all 9 squares with no winner shows "Draw!".
6. Clicking "New Game" clears all 9 squares and resets the status to "Player X's turn".
```

A good Story has one person, one goal, 1 to 6 observable criteria with exact text and numbers, and zero code jargon.

## What a prompt looks like

A prompt holds the rules for one module:

```markdown
# Tic-Tac-Toe

Own the Tic-Tac-Toe game state and screen for two players sharing one device.

**Why these rules exist:** Sharing one screen makes accidental double-taps and post-game clicks easy, so the board enforces strict turn order, ignores filled squares, and locks immediately on a win or draw.

## Appearance

![Empty board, X to play](views/board__stacked.ui.svg)

## Rules

- The board has 9 squares (`0` to `8`, left-to-right, top-to-bottom), initially empty.
- Player `X` always goes first. Turns alternate between `X` and `O`.
- Clicking a filled square or clicking any square after a win or draw does nothing.
- Winning lines are the 3 rows, 3 columns, and 2 diagonals. When a move completes a line, highlight the 3 winning squares and stop accepting board moves.
- When all 9 squares are filled with no winning line, show `"Draw!"`.
- Clicking **New Game** clears the board and sets the turn back to `X`.

## Controls

| Control | Tag#id | State / Action |
|---|---|---|
| Status line | `p#status` | Shows `"Player X's turn"`, `"Player O's turn"`, `"Player X wins!"`, `"Player O wins!"`, or `"Draw!"` |
| Board squares | `button#cell-0` .. `button#cell-8` | Places current mark on click |
| New Game | `button#new-game` | Clears the board and resets turn to `X` |
```

A good prompt:

- **Says why first, and shows inputs and outputs first.** Open with 2–3 sentences explaining why the module exists, then put an at-a-glance inputs and outputs summary near the top (linking shared contracts instead of repeating fields).
- **Says what, never how.** State observable rules in plain English — zero pseudocode (`===`, `if`/`else`), zero storage-driver plumbing, and let your agent choose internal helpers and data structures.
- **Uses exact values.** Name units, defaults, error text, and empty/missing/zero behavior.
- **Uses exact public names.** Match operation names and input and output field names to the Story's tests.
- **Owns one module completely.** Most prompts are 40 to 120 lines.
- **Keeps each rule in one place.** Link peer prompts instead of copying rules.
- **Clarifies states and branching.** Use a compact Markdown table when an operation has 4 or more branches or guards. Mermaid stays in `product/architecture.md` and `contracts/<topic>.md`; inside a `.prompt.md`, add an optional tiny `stateDiagram-v2` only for a genuine multi-state lifecycle.

<details>
<summary>Non-UI example: a tiny CLI Story</summary>

PDD works the same way for CLIs, APIs, and pure logic modules:

```markdown
# Finish a task

As a person keeping a to-do list in the terminal, I want to mark a task as done, so that I see what is left.

## Acceptance criteria

1. `todo done 4` prints "Done #4: Call mom", exits with code 0, and saves task #4 as done.
2. Task #1 stays not done.
3. `todo done 9` prints "todo: no task #9" to stderr, exits with code 1, and saves nothing.
```

Run `pdd finish-a-task` to try `todo done 4` in a real shell before writing code.

</details>

## How prompts share contracts

Under `## Dependencies`, use one relative Markdown link per required contract section. For example, `[Order](../contracts/orders.md#order)` selects `### Order` for a prompt in `prompts/`. A link without a heading anchor loads the whole file, even if another link selects a section of the same file. Every Markdown link to a contract file anywhere in the prompt counts toward the 64 KiB cap; use section anchors in those links too.

Keep loaded contract text within **64 KiB per prompt**; oversized prompts are refused before execution (`referenced-contract-cap-exceeded`).

Group 3–8 related entities in each `contracts/<topic>.md`. Write a compact Mermaid `erDiagram` directly under `## Entity map` so GitHub renders it inline. Use solid `--` for embedded structs and arrays and dashed `..` for references across records. Give saved records a single `Writer:` under `## Records` and put unsaved messages under `## Messages`. Link related entities in the field table's `Rules` column using `#entity` anchors or relative links across topics. Index writers and topic sections in `contracts/world.md` under `## Who writes what` and `## Contract files`. See the [topic contract layout and diagram conventions](../skills/pdd/references/product.md#4-topic-contracts).

For multi-part products, people write `product/architecture.md` as concise, diagram-first Markdown: a short plain-English **System overview** (with a Mermaid `flowchart LR` showing parts, data stores, and external systems for 3+ parts), concise **Journeys** per `product/map.md` journey ID, and one-line **Design rules**. PDD never overwrites this file. Use `pdd lint --ai product/architecture.md` for advisory semantic review.

## What a test looks like

A test pairs concrete inputs with the exact results promised by your Story:

| Case | Input | Expected result |
|---|---|---|
| Open board | Open the game | Empty 3x3 grid, status `"Player X's turn"`, `"New Game"` button visible. |
| First move | X clicks top-left cell | Top-left cell shows `"X"`. Status shows `"Player O's turn"`. |
| Filled cell | O clicks top-left cell | Nothing changes. Turn stays with O. |

Your agent writes these cases in `tests/<slug>.json` and shows you a plain summary table like this before writing code.

<details>
<summary>See the JSON test file your agent writes</summary>

```json
{
  "entry_path": "prompts/tictactoe.prompt.md",
  "steps": [
    {
      "id": "open-board",
      "op": "render",
      "input": { "state": {} },
      "checks": {
        "1": [
          ["html_text", "p#status", "=", "Player X's turn"],
          ["html_exists", "button#new-game"]
        ]
      }
    },
    {
      "id": "x-plays-top-left",
      "op": "handle_event",
      "input": { "state": { "$step": "open-board#/state" }, "event": { "kind": "button", "target": "cell-0", "value": null } },
      "checks": {
        "2": [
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

1. **Can you read why, inputs, and outputs on the first screen?** If the purpose or I/O is buried under plumbing, ask your agent to tighten it.
2. **Is every rule your decision?** If the agent guessed a product choice, correct it.
3. **Are expected results and failure cases exact?** Check wording, numbers, units, error messages, and unchanged state on refusal.
4. **Try it with your hands.** Run `pdd .` (or `pdd prompts/<app>.prompt.md`) and click through the live preview.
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

A question or change request is never treated as approval. Your agent updates the prompts and shows you again. *(To skip the pre-code pause, add `"all the way"` to your ask.)*

**Expected values always come from you.** If a test fails, your agent fixes the prompt or the code — it never quietly weakens expected values to make a test pass.

## Words on this page

| Word | Meaning |
|---|---|
| **Prompt** | A Markdown file stating what one module must do. It is the source of truth. |
| **Story** | A short file stating what a user does and sees. |
| **Criterion** | One numbered observable check inside a Story. |
| **Live preview** | Your prompts running before code exists (via the PDD Prompt Interpreter). |
| **`pdd prove`** | Automated check that the real code matches the prompts. |

## Full agent specification

Your coding agent follows stricter technical contracts bundled inside `/pdd`. You do not need to memorize them, and you can read them anytime:

- [Prompting specification for agents](../skills/pdd/references/prompting.md) — Module ownership, `// Prompt:` headers, 100% Truth, `kind: native-only`, and approvals.
- [Story specification for agents](../skills/pdd/references/stories.md) — Stories, compact JSON test format, check targets, and operators.
- [UI screens](../skills/pdd/references/ui-and-screens.md) — Screens in plain prose with a `.ui.svg` mockup, timers and keys.
- [The `/pdd` skill](../skills/pdd/SKILL.md) — The workflow your agent follows.

In your terminal, `pdd help prompting` prints a short reminder and the paths to the installed guides.
