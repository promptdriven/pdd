# loan

`loan` records book returns for a library in the terminal. Marking the wrong loan causes unfair late notices.

**In short**
- Runs when a librarian types `loan` and a command.
- Loan IDs are positive integers; valid commands exit `0`.
- Unknown IDs print `loan: no loan #ID` to stderr, exit `1`, and save nothing.

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

Entry: `main({ argv, stdin? })`

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `return ID` | positive integer `ID` | `Returned #ID: TITLE\n` | `no_loan` | `loans.get`, `loans.put` |

## External ports

| Port | Takes | Returns |
|---|---|---|
| `loans.get` | `{ key: "loans" }` | list of `{ id, title, returned }` |
| `loans.put` | `{ key: "loans", value }` | nothing |

</details>

## Returning a borrowed book

Mina types `loan return 4` and sees `Returned #4: Dune`. Loan #1 (`Beloved`) stays checked out.

### `main`

A librarian marks one loan returned by ID. **Only the named loan changes.**

- `return ID` sets `returned` to `true` for `ID`, saves the list, prints `Returned #ID: TITLE\n` to stdout, and exits `0`.
- Returning an already-returned loan prints the same line, saves nothing, and exits `0`.
- Unknown or non-integer `ID` -> `no_loan`: prints `loan: no loan #ID\n` to stderr, exits `1`, and saves nothing.
- Missing or unknown arguments print usage to stderr, exit `1`, and save nothing.
