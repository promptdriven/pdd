# Warn when a UI screen prompt omits the product/design.md dependency link

As a UI screen author, I want offline lint to warn when a screen prompt omits the dependency link to `product/design.md`, so that the Prompt Interpreter always receives shared design tokens without false alarms on non-UI prompts.

## Acceptance criteria

1. **warn-missing-design-link** When `product/design.md` is in the workspace file list and `prompts/inbox.prompt.md` embeds `views/inbox.ui.svg` on line 7 under `## Appearance` without linking `product/design.md` under `## Dependencies`, `collect_svg_layout_findings` emits 1 `warn` finding with code `ui-missing-design-link`, path `prompts/inbox.prompt.md`, line 7, and a fix suggesting `[Design](../product/design.md)`.
2. **nested-relative-fix** For a nested screen prompt `prompts/phone/inbox.prompt.md` that embeds `views/inbox.ui.svg` on line 7 under `## Appearance` without linking `product/design.md` under `## Dependencies`, the `ui-missing-design-link` finding suggests `[Design](../../product/design.md)`.
3. **accept-valid-design-links** Screen prompts that link `product/design.md` under `## Dependencies` via a relative link (`../product/design.md`), an anchored link (`../../product/design.md#palette`), or a repository-rooted link (`product/design.md`) emit 0 `ui-missing-design-link` findings.
4. **reject-wrong-placement** Mentioning `product/design.md` in plain prose, placing the link inside a fenced code block, or linking `../product/design.md` under `## Appearance` instead of `## Dependencies` still emits `ui-missing-design-link` at the first `.ui.svg` line under `## Appearance`.
5. **zero-false-positives** Non-UI prompts with no `.ui.svg` under `## Appearance`, prompts under `.pdd/` or `fixtures/`, and repositories without `product/design.md` in the file list emit 0 `ui-missing-design-link` findings.

## Rules to check

- Emits at most one advisory `warn` finding per prompt without modifying any file. Forbidden: warning when `product/design.md` is absent or when a prompt has no `.ui.svg` reference under `## Appearance`.
