# Hosted operation discovery fixtures

Each Markdown file is an input. `expected.json` contains the sorted operation
sets returned by `extract_prose_operations` in Prompt Runtime. These answers
were generated from [prose_calls.py at b4e3785][authority]. The script imports that
standard-library module directly and makes no network calls.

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
gives a nonempty embedded entries array priority over prose.

[authority]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py
[lines]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py#L177-L211
[extract]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py#L264-L406
[interface]: https://github.com/promptdriven/prompt-runtime/blob/b4e3785ff729f31f7d9e58c00ad5a89d9be8fb66/prompt_runtime/prose_calls.py#L824-L836
