# SVG layout structural lint

Own `src/svg-layout.mjs` (thin re-export facade) and `src/core/ui/{svg-layout,svg-xml}.mjs`. Validate linked `.ui.svg` drawings structurally as inert XML and sane SVG geometry with zero AI calls, zero network calls, zero file writes, zero prose regex matching, and zero `app-map.json` or `Runtime interface` schema policing.

## Domain decisions

- **Workspace authority and exact-case safety:** Use `src/shared/workspace-policy.mjs` before reading any prompt or drawing. Files must stay inside `root`, match exact letter case on disk/Git (with NFC comparison on macOS `readdirSync`), and be regular non-symlink files with no symlink ancestors.
- **Upload-compatible link syntax (`svg-link-syntax`, default `warn`):** Scan relative `.ui.svg` Markdown links outside code fences, HTML comments, and inline code spans (supporting spaces inside `<...>`). When an inspected prompt links an in-repo `.ui.svg` drawing ONLY via plain non-image Markdown link syntax (`[label](...)`) outside `## Dependencies` (with no `![label](...)` image link and no link under `## Dependencies`), emit a coded `svg-link-syntax` warning.
- **Inert XML safety (`svg-invalid-xml` and `svg-unsafe-content`, default `error`):**
  - Decode XML entities strictly, reject malformed/nested comments, unsafe processing instructions, mismatched/malformed XML elements or duplicate attributes, text outside root, and non-`<svg>` or multiple roots.
  - Allow inert entity-free `<!DOCTYPE svg ...>` declarations (such as standard Inkscape/Illustrator exports) without internal DTD subsets (`[...]` / `<!ENTITY>`), rejecting any `<!DOCTYPE>` containing an internal subset or entity declarations as `svg-unsafe-content`.
  - Reject active/unsafe tags (`<script>`, `<foreignObject>`, `<iframe>`, `<object>`, `<embed>`), `on*` event handler attributes, and external resources (`href`/`xlink:href`/`src` not starting with `#` or `data:image/<subtype>;base64,`, or `@import`/external `url(...)` inside attributes or `<style>`) as `svg-unsafe-content`.
  - Allow safe embedded `data:image/*;base64,` data URIs (e.g., `data:image/png;base64,...`, `data:image/jpeg;base64,...`, `data:image/webp;base64,...`, `data:image/gif;base64,...`, excluding `data:image/svg+xml`) and local `#id` fragment references. Allow any standard CSS selectors inside `<style>`. CDATA stays literal text; valid comments are ignored.
- **Prompt comment syntax (`svg-invalid-xml`, part `source`, default `warn`):** When an inspected prompt mentions `.ui.svg`, warn once if its prose has an unterminated or malformed HTML comment. Skip code fences and inline code spans: text such as `` `<!--` `` inside an inline code span is not a comment. When a code span and a comment could both start, the one that starts first wins (CommonMark).
- **Finite & sane `viewBox` check (`svg-invalid-viewbox`, default `warn`):** When the root `<svg>` declares a `viewBox` attribute, require 4 finite numbers (`minX minY width height`) with `width > 0`, `height > 0`, `width >= 1e-3`, `height >= 1e-3`, aspect ratio `max(width/height, height/width) <= 50`, and coordinate magnitude within `[-1_000_000, 1_000_000]`.
- **Coded findings inside `lintRepoProject`:** Export `collectSvgLayoutFindings({ root, files, promptPaths, readCache, statsOut })` returning structured findings `{ filePath, line, order, code, category, defaultSeverity, detail, fix }` (with codes `svg-invalid-xml`, `svg-unsafe-content`, `svg-invalid-viewbox`, `svg-link-syntax`) and populating `statsOut.drawings`. Also export `lintSvgLayouts(...)` returning formatted strings for backwards-compatible callers.

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): shared Markdown fence/comment/inline-code scanners (`prompt-metadata.mjs`).
- [Screen rules](../../skills/pdd/references/ui-and-screens.md): authoring and verification context.
