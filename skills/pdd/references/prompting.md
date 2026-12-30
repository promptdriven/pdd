# Prompting guide

Give each owned module one `.prompt.md` a person can read in 30 seconds and test word for word. Write behavior in short, plain sentences. Use exact math or values where clearer. State what the module promises and what must stay true. Leave implementation to the builder.

## 1. The page: a fixed top and a plain body

1. Start with `# Title`, one self-contained sentence about the module, then one or two unlabelled sentences about the harm its rules prevent. Explain unfamiliar parts in place. Keep `Own` declarations out of the opening prose.
2. Add `**In short**` with three bullets for the trigger, numbered limits, and the visible failure. Screen prompts put visible `## Appearance` here with a Fidelity line and `.ui.svg` views. [UI and screens](ui-and-screens.md)
3. Let `pdd lint --fix` or `pdd draw` generate the card SVG under `.pdd/cards/` (mirroring the prompt folder) and insert or repair the relative card link automatically — do not hand-write `.pdd/cards/` paths. Put one `<details>` with `<summary>Inputs, outputs &amp; dependencies</summary>` directly below it. Leave a blank line after the summary and before `</details>`. Helpers without a table omit the block.
4. Put names, shapes, and links in the block. Use one table headed `## Interface` for a checkable module, `## Commands` for a CLI, `## Controls` for a screen, or `## Routes` or `## Port bindings` for a native adapter. The first column is `Operation`, `Command`, `Control`, `Route`, `Port`, `Trigger`, or `Function`. Put names in backticks and use visible labels for controls. Add `Takes`, `Returns`, `Errors`, and `Calls` for input and output shapes, error codes, and port or peer operations. Link contract records in the cells.
5. After the table put applicable sections in order: `## Screen state` (HTML IDs and starting values), `## Shared state` (keys, `reads` or `r/w`, record links), `## External ports`, adapter `## Port bindings` (bullets or a `Port` table), and `## Dependencies`. Omit empty sections. [Ports and native code](ports-and-native.md)

When editing, bring the whole prompt into this layout. A topic contract owns field meanings, types, allowed and starting values, and formats. Link it once in the body. Keep wiring in the block and decisions in the body. Repeat headline limits so the body stands alone.

### Write the body for a new teammate

- Start with a domain `##` heading and one short successful run. Follow a named person through concrete values in 4 to 8 short sentences. Choose chapters that fit the module. Split a chapter into its own prompt when it has its own state and reason to exist.
- Keep `Domain decisions` and plumbing headings out of the body: Operations, Interface, API, Commands, Functions, Methods, Handlers, Ports, External ports, Port bindings, Resources, Tools, Calls, Dependencies, and Appearance, including with the prefix `Public`.
- Give every operation that `pdd test` can run its own heading, exactly `` ### `op_name` `` using the table name in lowercase letters, digits, and underscores. Open each operation with who acts and what they get on success. Put one whole-sentence takeaway in bold per section.
- Spell out who may act, boundaries, what changes, and what stays true. State shared refusal behavior once. Give each `Errors` code a case on its own line (`case → code`). Use a top-to-bottom table when order matters or refusal changes state. Explain surprising rules and use one concrete example near a numerical or ordered rule per operation or screen state.
- Put every code, visible string, number, and unit a Story checks in backticks, even when linked from a contract. Distinguish missing, `null`, empty, `0`, and `false`, trimmed and raw values, and values below and at a boundary. Name a field when needed to disambiguate. Use consistent terms, explain special words and apparent rule conflicts, and describe the domain fact in place of plan labels and bookkeeping.

### Show decisions with a diagram

For a non-UI module with 3+ states, fallback or multi-tier routing, or 4+ ordered checks, put one Mermaid `flowchart TD` after the main operation's bold sentence. Use 4–10 boxes, short IDs other than `end`, quoted punctuation, grouped checks, and short arrow labels like `Yes` or `No`. Use plain words or state names in boxes. Omit codes, numbers, field names, and styling. Use prose for simpler helpers and mockups for screens.

### Read the draft four ways

1. Scan headings, bold rules, diagrams, and first sentences for what the module does and forbids.
2. Read as a stranger who has only the body. Move the good path up and cut details that do not help them approve it.
3. Derive every expected value from this page and its linked sections. Replace vague cases with exact answers.
4. Read for duplicates across the body, block, and contracts. Merge thin repeated sections and give hard decisions room.

## 2. 100% Truth Rule, top-of-file headers, and Hybrid Brownfield PRs

A prompt owns 100% of each file it owns. Put the sole code ownership header in the first 4 KiB, after any shebang, directive, build tag, or license, followed by a blank line.

- JS, TS, Go, Rust, C, Java: `// Prompt: prompts/<name>.prompt.md`
- CSS: `/* Prompt: prompts/<name>.prompt.md */`
- Python, shell, Ruby, YAML, TOML, Caddyfile, systemd services and timers: `# Prompt: prompts/<name>.prompt.md`
- HTML, Markdown, XML: `<!-- Prompt: prompts/<name>.prompt.md -->`. MDX and JSX: `{/* Prompt: prompts/<name>.prompt.md */}`.

Keep JSON, plain text, CSV, binary files, tests (`test/`, `tests/`, `*.test.*`), fixtures, CI configs, manifests, and docs unowned by code headers. For brownfield adoption, hybrid PRs, and native artifact declarations (`Own`, `owns:`), read [Ports and native code](ports-and-native.md).

## 3. Dependency declarations and `kind: native-only`

Document what the module uses under `## Dependencies`. Link required peers and exact contract sections with relative paths such as `[Order](../../contracts/orders.md#order)`. A link without an anchor loads the entire contract. All contract links anywhere in the prompt count toward `64 KiB` (`referenced-contract-cap-exceeded`). Split contracts by topic to fit and keep JSON and schemas readable. [Topic contracts](product.md#4-topic-contracts)

Checkable prompts use shared contracts and checkable peers. When a native adapter uses a checkable domain module, the adapter links the module. When writing an adapter, CLI, or external port contract, read [Ports and native code](ports-and-native.md). To bind ports or seed a Story, read [Story harnesses](story-harnesses.md).

## 4. Behavioral preservation and numerical meaning

Behavioral refinement preserves named behavior and public interfaces with explicit allowed variation. Use it when working from source alone. A drop-in replacement also preserves invocation forms, representation, identity, and side-effect order.

Preserve domains, units, defaults, ties, duplicates, ordering, mutability, serialization, publication time, source identity, and nonfinite and overflow behavior. Flag gaps in evidence. Specify money in integer minor units with explicit rounding. Pure math, pricing, and analytical operations take and return JSON without state.

## 5. Expected values, approvals, and merges

Derive expected values from the Story and person. Never copy observed code or Interpreter output into the oracle or silently alter a check to get a pass.

Share changed prompts and Stories with real check and live run results in chat or GitHub PR review. Get the person's approval for Code Space as described in [Step 3](../SKILL.md#3-prove-and-review-in-prompt-space). A question, change request, or earlier message does not grant approval. Never invent the person's decision.

PDD has no merge command. Merge only on explicit human request after required checks pass.
