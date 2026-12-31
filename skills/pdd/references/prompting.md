# Prompting guide

Read when writing or editing any `.prompt.md`. Give each cohesive module one prompt whose first screen reads in 30 seconds and full page reads in a few minutes (~3–10 KB; split along state, lifecycle, or screen boundaries when it grows past one responsibility). State promises in short, plain sentences; leave implementation to Code Space.

## 1. The page: a fixed top and a plain body

1. Start with `# Title`, one sentence on what the module owns, and one or two sentences on the harm its rules prevent.
2. Add `**In short**` with three bullets: trigger, numbered limits, and visible failure. Screen prompts place `## Appearance` below `**In short**` ([UI and screens](ui-and-screens.md)).
3. Add `<details>` with `<summary>Inputs, outputs &amp; dependencies</summary>` (blank line after `<summary>` and before `</details>`). `pdd lint --fix` links the card SVG above it; helpers without a table omit `<details>`.
4. Inside `<details>`, put one interface table for the part type: names in backticks (visible labels for controls), `Takes`, `Returns`, `Errors`, and `Calls` columns, linking contract records in cells.

| Part type | Table | First col | Prompt Interpreter call shape |
|---|---|---|---|
| Screen app | `## Controls` | `Control` | `render`, `handle_event` |
| CLI | `## Commands` | `Command` | `main({ argv, stdin? })` → `{ exit_code, stdout, stderr }` |
| Service / API | `## Interface` / `## Routes` | `Operation` / `Route` | one op per row |
| Library / SDK | `## Interface` | `Function` | one function per row, JSON in/out |
| Worker / daemon / pipeline | `## Interface` | `Trigger` | one trigger (schedule, message, file) per row |
| Native adapter | `## Port bindings` | `Port` | none (`kind: native-only`) |

These shapes are Prompt-Space protocol in every language; real code keeps its native entry point (`fn main`, `func main`, `static void main`, `@main`, `int main`, framework handler, or exported API).

5. Follow with applicable sections in order: `## Screen state` (fields, first values, read-only selectors, pinned text), `## Shared state` (keys, `reads`/`r/w`, links), `## External ports`, `## Port bindings`, and `## Dependencies`. Omit empty sections.

Topic contracts own shared types, allowed values, and formats; link exact sections under `## Dependencies` (and cells) while repeating headline limits so body prose stands alone.

### Write the body for a new teammate

- Open with a domain `##` heading and a 4–8 sentence run following a named actor through concrete values.
- Use domain headings (`## Reserving stock`). Reserve structural headings (`Interface`, `Operations`, `Commands`, `Controls`, `Routes`, `Ports`, `External ports`, `Port bindings`, `Dependencies`, `Appearance`, `Domain decisions`) for `<details>` and top blocks.
- Non-screen checkable prompts give each `pdd test` op a `` ### `op_name` `` heading (lowercase, digits, underscores) opening with actor, success, and one bold takeaway sentence. Screen prompts omit op headings and keep selectors/`state.*` inside `<details>` ([UI and screens](ui-and-screens.md)).
- Spell out permissions, limits, state changes, and unchanged invariants. State shared refusals once, list every `Errors` code (`condition → code`, or a top-to-bottom table when order matters or refusal alters state), and put one concrete example near each numerical or ordered rule.
- Put checked codes, visible strings, numbers, and units in backticks verbatim; for composite text, write the exact template (e.g., `` `Sent to {email}` ``). Distinguish missing, `null`, empty, `0`, and `false`, trimmed vs raw text, and below vs at a limit.

### Show decisions with a diagram

For a non-UI module with 3+ states, fallback, or 4+ ordered checks, add one Mermaid `flowchart TD` after the main takeaway: 4–10 plain-word boxes, short IDs other than `end`, quoted punctuation, short arrow labels (`Yes`/`No`), no codes or styling (`pdd lint` checks syntax).

### Check the draft

Scan headings, bold rules, and diagrams; read as a newcomer seeing only the body; confirm expected values follow from this page and linked contracts; trim duplicates.

## 2. 100% Truth Rule, top-of-file headers, and Hybrid Brownfield PRs

Each prompt owns 100% of linked source files. Put the sole header `Prompt: prompts/<name>.prompt.md` in the first 4 KiB after any shebang, directive, build tag, or license, followed by a blank line.

Use the file's comment syntax: `//` (C, C++, C#, Go, Java, JS/TS, Kotlin, Rust, Swift, Dart, PHP), `#` (Python, Ruby, shell, YAML, TOML, Dockerfile, systemd), `--` (SQL, Lua, Haskell), `;` (INI, Lisp, asm), `%` (Erlang, Prolog, TeX), `/* ... */` (CSS), `<!-- ... -->` (HTML, XML, Markdown), or `{/* ... */}` (JSX/MDX).

Keep JSON, text, CSV, binaries, standalone tests, fixtures, CI, manifests, lockfiles, and docs unowned; inline unit tests inside an owned file belong to it. For brownfield adoption, hybrid PRs, and `owns:` on headerless artifacts, see [Ports and native code](ports-and-native.md).

## 3. Dependency declarations and `kind: native-only`

Link peers and exact contract sections under `## Dependencies` via relative anchors like `[Order](../../contracts/orders.md#order)` (unanchored links load the whole file). Linked contracts count toward `64 KiB`; split by topic ([Topic contracts](product.md#4-topic-contracts)). Checkable prompts link contracts and peers; adapters link checkable domain prompts they call.

## 4. Behavioral preservation and numerical meaning

Distinguish behavioral refinement (preserves named behavior and public interface with stated variation) from drop-in replacement (also preserves invocation, representation, identity, and side-effect order). Preserve domains, units, defaults, ties, duplicates, ordering, mutability, serialization, timestamps, and overflow/saturation or non-finite behavior. State money in integer minor units with rounding; for other non-integer results (scores, ratios, fixed-point, floats), state unit, rounding, and tolerance. Pure math ops take and return JSON without state.

## 5. Expected values, approvals, and merges

Derive expected values from the request, requirements doc, or contract; copying code or Interpreter output into checks, or weakening a check, invalidates evidence. Share changed prompts, Stories, and test results before Code Space; questions, change requests, or earlier unrelated messages do not grant approval. Merge only on explicit human request after required checks pass.
