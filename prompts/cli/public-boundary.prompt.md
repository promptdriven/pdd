# CLI route records and help rendering

Exposes route and option records and formats the built-in help for the terminal.

Argument parsing, completion, and documentation can share route metadata. Terminal help can show the forms relevant to the person’s command.

**In short**
- Starts when a caller reads the public routes or asks for root, focused, or prompting help.
- Generated form lines use an 80-column budget, with a 76-column description budget before indentation.
- An unmatched focused prefix yields the help heading. Prompting help gives setup guidance when the install path is empty.

![Inputs, outputs and dependencies of cli/public-boundary](../../.pdd/cards/cli/public-boundary.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `public_command_routes` | — | Public route records in catalog order | — | — |
| `render_topic` | Topic and package root | Prompting help text | — | — |
| `render_help` | Command prefix and package root | Help text | — | — |
| `render_help_with_options` | Command prefix, package root, and show-all flag | Help text | — | — |

## Dependencies

- [Route and help data](command-catalog.prompt.md)

</details>

## From the catalog to terminal help

Maya opens `pdd help` and finds the quick start and command groups. She asks for focused help on `test`. The renderer gives her the focused template. With `--all`, she can also see compatibility forms. **Help renders from the built-in catalog and templates without reading the filesystem.**

### `public_command_routes`

**The public route records carry the metadata that parsing, completion and help consume.** Each route provides its prefix, aliases by visibility, implied words, passthrough behavior, topics, operands, options, and published and hidden forms. Operands carry optional and repeatable flags. Options describe flags, text, repeatable or optional text, enumerated choices, bounded integers, optional bounded integers, UUIDs, and UUID-or-batch values. Text may supply completion choices without restricting input. Enumerated values also supply their choices to completion. Hidden options retain their parsing shape.

The command constants expose `test`, `lint` and `run`. Bundled workflow names appear in the order `feature`, `bug`, `small-change`, `product`.

### `render_topic`

**Topic help shows the prompting guide for any topic input.** Trim trailing slash and backslash characters from the package root. When a root remains, include `Skill: <root>/skills/pdd/SKILL.md` and `Prompting guide: <root>/skills/pdd/references/prompting.md`. Otherwise print ``Run `pdd setup` to install the /pdd skill and prompting guide.``

### `render_help`

**Ordinary help uses the default visibility.** Its text matches the result of requesting help with the show-all flag set to `false`.

### `render_help_with_options`

**Root help shows the quick start, command groups and focused-help pointers.** Show-all root help adds the advanced group and any compatibility forms. Focused help prefers a built-in template when show-all is off. Otherwise it matches the prefix against the words following `pdd` in each form, keeping their catalog order and including hidden forms when show-all is on. The lone prefixes `.` and `run` show the run and shorthand forms. When rendering catalog forms for the lone `accounts` prefix, insert the Antigravity account selector after the account-use form, or at the end if that form is absent.

Forms indent by `2` spaces and continuations by `6`. Bracketed groups stay together where possible and long choice lists can break at their separators. Descriptions indent by `4` spaces, keep blank lines, and preserve whole lines beginning with `pdd ` or `<`. A single long word or indivisible group can exceed the width budget.
