# Warn when a UI screen prompt omits the design token link

As a UI screen author working in a multi-screen app, I want offline lint to warn when my screen prompt references a `.ui.svg` mockup without linking `product/design.md`, so that shared design tokens stay included when the screen runs.

## Acceptance criteria

1. **missing-design-link-warns** When `product/design.md` exists in `files` and `prompts/home.prompt.md` references `views/home__main.ui.svg` under `## Appearance` without linking `product/design.md` under `## Dependencies`, `collect_svg_layout_findings` emits one `warn` finding with code `ui-missing-design-link`, path `prompts/home.prompt.md`, and line `5`.
2. **linked-design-doc-passes** When `prompts/phone/inbox.prompt.md` links `../../product/design.md#palette` under `## Dependencies` and references `views/inbox.ui.svg` under `## Appearance`, `collect_svg_layout_findings` emits zero findings.
3. **non-ui-prompt-passes** When `product/design.md` exists in `files` and `prompts/billing.prompt.md` has no `.ui.svg` reference under `## Appearance`, `collect_svg_layout_findings` emits zero findings.
4. **no-design-doc-passes** When `product/design.md` is absent from `files`, checking `prompts/home.prompt.md` emits zero findings.

## What must not change

- The `ui-missing-design-link` check stays advisory (`warn`), runs offline with zero AI or network calls, and never warns on non-UI prompts or repositories without `product/design.md`.
