# Surface unresolved Markdown fragments in lint

As a prompt author who links sections of Markdown guides and contracts, I want `pdd lint` to report every unresolved `#fragment` even when another link to the same file resolves, so that broken anchors and HTML-only anchors do not disappear silently.

## Acceptance criteria

1. **html-anchor-before-valid** Linting `prompts/alias-first.prompt.md` with `../docs/guide.md#service-boundary` (an HTML-only `<a id="service-boundary"></a>`) on line 5 followed by `../docs/guide.md#small-section` on line 6 emits one `unresolved-markdown-fragment` warning at line 5 referencing `#service-boundary` and exits with code 0.
2. **valid-before-html-anchor** Linting `prompts/child-first.prompt.md` with `../docs/guide.md#small-section` on line 5 followed by `../docs/guide.md#service-boundary` on line 6 emits one `unresolved-markdown-fragment` warning at line 6 referencing `#service-boundary`.
3. **misspelled-heading** Linting `prompts/typo.prompt.md` with `../docs/guide.md#no-such-heading` on line 5 and `../docs/guide.md#small-section` on line 6 emits one `unresolved-markdown-fragment` warning at line 5 referencing `#no-such-heading`.
4. **valid-nested-and-whole** Linting `prompts/valid.prompt.md` linking `#service-scope` and `#small-section` and `prompts/whole.prompt.md` linking `../docs/guide.md` produces zero findings and exits with code 0.
5. **contract-anchor-no-duplicate** Linting `prompts/contract.prompt.md` with `../contracts/orders.md#missing` under `## Dependencies` emits one `contract-anchor-missing` error and no duplicate `unresolved-markdown-fragment` finding.
6. **partial-excerpt-returns-empty** Asking `accounted_excerpt` for `["service-boundary", "small-section"]` on `docs/guide.md` returns empty (`null`), while `["service-scope", "small-section"]` returns a non-empty excerpt.

## Rules to check

- Only ATX H1-H6 Markdown headings match `#fragment` selectors. HTML-only `<a id="...">` anchors and setext headings do not match.
- Forbidden: emitting both `contract-anchor-missing` and `unresolved-markdown-fragment` for the same dependency link under `contracts/`.
