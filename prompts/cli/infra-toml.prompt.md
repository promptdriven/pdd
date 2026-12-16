# TOML to JSON values

Parses a TOML document into the JSON value tree used by PDD callers.

Callers can read configuration in a consistent value format and surface parse errors to the person.

**In short**
- Starts with TOML document text.
- Preserves integer and finite floating-point values, including values nested in arrays or tables.
- Invalid TOML returns the parser’s diagnostic.

![Inputs, outputs and dependencies of cli/infra-toml](../../.pdd/cards/cli/infra-toml.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_toml_to_json` | TOML text | JSON tree | TOML parse diagnostic | — |

</details>

## Reading configuration

Sam reads a TOML file containing `enabled = true`. The resulting JSON object has `"enabled": true`. A nested table becomes a nested object. A date is available as a string. **The parser converts the entire document while preserving its nested value structure.**

### `parse_toml_to_json`

**Strings, signed integers, booleans and finite floats retain their value types in the JSON tree.** A TOML date or time becomes its TOML display string. Nonfinite floats become `null`. Convert arrays in their original order and tables by key. Return the TOML parser’s error text when the document fails to parse.
