# SVG layout structural lint

Own `src/svg-layout.mjs` (thin re-export facade) and `src/core/ui/{svg-layout,svg-xml}.mjs`. Check local appearance asset paths and validate linked `.ui.svg` drawings structurally as inert XML and sane SVG geometry with zero AI calls, zero network calls, zero file writes, zero prose regex matching, and zero `app-map.json` or `Runtime interface` schema policing.

## Domain decisions

- **Workspace authority and exact-case safety:** Use `src/shared/workspace-policy.mjs` before reading any prompt or drawing. Files must stay inside `root`, match exact letter case on disk/Git (with NFC comparison on macOS `readdirSync`), and be regular non-symlink files with no symlink ancestors.
- **Appearance asset paths:** In any section, accept relative `.ui.svg` and `.css` paths in inline links, image links, reference links, HTML image sources, and inline backtick spans. Ignore comments, fenced examples, and external URLs. Resolve against the prompt directory first and the repository root second. Report a missing asset at its reference and tell the author to add the file or correct its path. Link form alone never produces a finding. Apply XML and geometry checks only to drawings. Share `appearanceTarget(raw: string)`, which returns a decoded relative path or null, `appearanceReferences(rawPrompt: string)`, which maps each path to its first 1-based source line, and `appearancePathCandidates(path: string, prompt: string)`, which returns the two candidates in resolution order.
- **Inert XML safety (`svg-invalid-xml` and `svg-unsafe-content`, default `error`):**
  - Decode XML entities strictly, reject malformed/nested comments, unsafe processing instructions, mismatched/malformed XML elements or duplicate attributes, text outside root, and non-`<svg>` or multiple roots.
  - Allow inert entity-free `<!DOCTYPE svg ...>` declarations (such as standard Inkscape/Illustrator exports) without internal DTD subsets (`[...]` / `<!ENTITY>`), rejecting any `<!DOCTYPE>` containing an internal subset or entity declarations as `svg-unsafe-content`.
  - Reject active/unsafe tags (`<script>`, `<foreignObject>`, `<iframe>`, `<object>`, `<embed>`), `on*` event handler attributes, and external resources (`href`/`xlink:href`/`src` not starting with `#` or `data:image/<subtype>;base64,`, or `@import`/external `url(...)` inside attributes or `<style>`) as `svg-unsafe-content`.
  - Allow safe embedded `data:image/*;base64,` data URIs (e.g., `data:image/png;base64,...`, `data:image/jpeg;base64,...`, `data:image/webp;base64,...`, `data:image/gif;base64,...`, excluding `data:image/svg+xml`) and local `#id` fragment references. Allow any standard CSS selectors inside `<style>`. CDATA stays literal text; valid comments are ignored.
- **Finite & sane `viewBox` check (`svg-invalid-viewbox`, default `warn`):** When the root `<svg>` declares a `viewBox` attribute, require 4 finite numbers (`minX minY width height`) with `width > 0`, `height > 0`, `width >= 1e-3`, `height >= 1e-3`, aspect ratio `max(width/height, height/width) <= 50`, and coordinate magnitude within `[-1_000_000, 1_000_000]`.
- **Coded findings inside `lintRepoProject`:** Export `collectSvgLayoutFindings({ root, files, promptPaths, readCache, statsOut })` returning structured findings `{ filePath, line, order, code, category, defaultSeverity, detail, fix }` (with codes `svg-invalid-xml`, `svg-unsafe-content`, `svg-invalid-viewbox`, `broken-relative-link`) and populating `statsOut.drawings`. Also export `lintSvgLayouts(...)` returning formatted strings for backwards-compatible callers.

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): shared Markdown fence/comment/inline-code scanners (`prompt-metadata.mjs`).
- [Screen rules](../../skills/pdd/references/ui-and-screens.md): authoring and verification context.
