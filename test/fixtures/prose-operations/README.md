# Hosted operation discovery fixtures

Each Markdown file is an input. `expected.json` contains the sorted operation
sets returned by `_declared_prompt_operations` in Prompt Runtime. The script
uses the runtime's [interface extractor][interface-extractor] before calling its
[operation wrapper][interface]. Both modules come from the runtime source
checkout and run locally without network calls. The current answers were
generated from [prose_calls.py at b4e3785][authority].

```sh
python3 test/fixtures/prose-operations/regenerate.py /path/to/prompt-runtime
```

The authority's [line preprocessing][lines] blanks leading frontmatter,
recognized runtime interface blocks, and fenced code. HTML comments remain
visible to the operation scan. The [operation scanner][extract] recognizes
level-two operation section headings, deeper operation headings, eligible
first-column table cells, code-spanned bullets, operation fields, and explicit
inline declarations and signatures. It ignores headings outside an operation
section, skips metadata subtrees and Calls or Ports field lines, and does not
unwrap Markdown links as operation names. The [interface wrapper][interface]
gives a nonempty embedded entries array priority over prose. The fixtures
also cover an indented interface fence, CRLF with tab-indented continuation
bullets, and a target whose prose declares no operations.

[authority]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py
[lines]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py#L177-L211
[extract]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py#L264-L406
[interface]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py#L824-L836
[interface-extractor]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prompt_context_summary.py#L125-L148
