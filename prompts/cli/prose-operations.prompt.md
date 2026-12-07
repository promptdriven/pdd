# Prose operation discovery

## Domain decisions

Discover the names a peer prompt declares so offline Rust preflight can make the
same decision as the Prompt Runtime. Use Prompt Runtime's
`prompt_runtime/prose_calls.py` (`_declared_prompt_operations`,
`extract_prose_operations`, and their parser helpers) as the authority for
operation declarations. The shared fixtures record results from that parser.

## Operations

`parse_plain_markdown_operations(prompt: &PromptRead) -> BTreeSet<String>`
returns distinct, case-preserved names sorted by string order. Prefer a parsed
details-style Runtime interface object. If there is none, read the first legacy
`<pdd-interface>` JSON object and use its `runtime` object when present, or its
top-level `entries` otherwise. A nonempty `entries` array takes precedence over
prose. Return only its nonempty string `operation` values, even if none of the
entries provide one. Otherwise read the prompt's raw Markdown.

Only level-two Operations, Interface, API, Commands, Functions, Methods, and
Handlers sections, with the authority's optional Public prefix and heading
suffixes, contribute prose declarations. A heading at level one or two ends the
previous section. Inside a supported section, accept operation subheadings and
skip the authority's metadata subtrees at their recorded heading depth.

Within active prose, accept the authority's operation bullets, operation tables,
Operations/Commands/Exports fields with their indented continuation bullets,
and explicit inline declarations and signatures. Table headers determine
whether their first column is eligible. Links and ordinary mentions do not
declare operations by themselves. Calls and port field lines and metadata
bullets contribute no names. Apply the authority's candidate rules for naming,
case, length, reserved words, file suffixes, and dotted handle methods.

Use the authority's preprocessing for leading frontmatter, runtime interface
blocks, and fenced code. Recognized details-style Runtime interface blocks allow
whitespace between the summary and the JSON fence, including an indented fence.
Preserve other source text for the declaration scan.

The parser reads its input only and returns an empty set when it finds no names.
A readable, resolved peer with an empty declaration set has no valid call
targets. The existing Calls validator uses this set to refuse any requested
operation absent from that peer, including when the set is empty. Call parsing,
port parsing, and target resolution remain in their existing modules.
