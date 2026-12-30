# Prompting guide

Give each module one `.prompt.md` a person can read in 30 seconds and test word for word. State what it promises and forbids in short, plain sentences; leave implementation to the builder.

## 1. Page layout

1. `# Title`, one sentence on what it does, and 1–2 sentences on the harm its rules prevent.
2. `**In short**` with three concise bullets: trigger, key limits, and visible failure. (UI screens put `## Appearance` right below; see [Screens](screens.md).)
3. One `<details><summary>Inputs, outputs &amp; dependencies</summary>` block (blank lines after `<summary>` and before `</details>`). `pdd lint --fix` generates and links `.pdd/cards/` SVGs automatically.
   - Include one primary table: `## Interface` (service/API/library), `## Commands` (terminal tool), `## Controls` (UI screen), or `## Routes` / `## Port bindings` (native adapter), with `Operation` (or `Command`/`Control`/`Route`/`Port`), `Takes`, `Returns`, `Errors`, `Calls`.
   - Add applicable sections in order (omit empty ones): `## Screen state`, `## Shared state` (`reads`/`r/w` + contract links), `## External ports`, `## Dependencies`.
4. **Plain body:** Start with a domain `##` heading and a short concrete run following a named person. Give each tested operation its own `` ### `op_name` `` heading (`snake_case` matching the table) with one bold takeaway sentence.

## 2. Clear, unambiguous rules

- Use domain headings in the body; keep technical headings (`## Interface`, `## External ports`, `## Dependencies`) inside `<details>`.
- Put checked error codes, visible strings, numbers, and units in backticks. Map refusals (`case -> code`), using a top-to-bottom table when order matters.
- Remove ambiguity: distinguish missing, `null`, empty, `0`, and `false`, trimmed vs. raw text, `<` vs. `<=`, and ordering or ties. Use integer minor units for money with explicit rounding.
- Link exact `#section` anchors in `contracts/` under `## Dependencies` (`[Order](../contracts/orders.md#order)`) to stay within the 64 KiB linked-contract budget.

## 3. Terminal tools, APIs, libraries, and ports

- **External effects:** Declare DBs, filesystems, HTTP calls, clocks, randomness, IDs, or subprocesses as inputs or `<port>.<op>` under `## External ports`, and list them in `Calls`.
- **Terminal tools:** Use `# <cmd>` (avoid `pdd`, `node`, `gh`, `git`). Put `` Entry: `main({ argv, stdin? })` `` above the `## Commands` table. Return `{ exit_code, stdout, stderr }` with `\n`-terminated lines (avoid exit `125`).
- **APIs & libraries:** Model handlers or pure functions under `## Interface` with JSON inputs/outputs; keep transport sockets outside domain prompts.

## 4. Minimal example

```markdown
# Shipping quote
`shipping-quote` prices parcels by weight and zone. Wrong quotes undercharge heavy parcels.

**In short**
- Runs on checkout quote; accepts `1`–`20000` g in `local`/`national`; rejects invalid weight with `invalid_weight`.

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface
| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `quote` | `{ grams, zone }` | `{ cents }` | `invalid_weight`, `invalid_zone` | — |

</details>

## Quoting a parcel
Tariq ships a `750` g book `local` and gets `500` cents.

### `quote`
**Postage is deterministic in integer cents.** `local` is `500` cents up to `1000` g plus `100` per extra started `1000` g (`national` is double). `grams <= 0` or `> 20000` -> `invalid_weight`; other `zone` -> `invalid_zone`.
```

Full examples: [terminal tool](../examples/cli-service/prompts/loan.prompt.md), [interactive screen](../examples/interactive-app/prompts/parking-meter.prompt.md).

## 5. Expected values and approvals

Derive expected values from the request or contract, never from your prompt or observed output. Share prompts and test results before Code Space; never invent approval. PDD has no merge command.
