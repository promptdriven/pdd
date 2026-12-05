# SVG layout structural lint

Own `src/svg-layout.mjs` (thin re-export facade), `src/core/ui/{svg-layout,svg-xml}.mjs`, and the Rust appearance rules in `crates/pdd-lint/src/ui/svg_appearance.rs`. Validate linked `.ui.svg` drawings structurally as inert XML and sane SVG geometry with zero AI calls, zero network calls, zero file writes, zero prose regex matching, and zero `app-map.json` or `Runtime interface` schema policing.

## Domain decisions

- **Workspace authority and exact-case safety:** Use `src/shared/workspace-policy.mjs` before reading any prompt or drawing. Files must stay inside `root`, match exact letter case on disk/Git (with NFC comparison on macOS `readdirSync`), and be regular non-symlink files with no symlink ancestors.
- **Inert XML safety (`svg-invalid-xml` and `svg-unsafe-content`, default `error`):**
  - Decode XML entities strictly, reject malformed/nested comments, unsafe processing instructions, mismatched/malformed XML elements or duplicate attributes, text outside root, and non-`<svg>` or multiple roots.
  - In both offline CLIs, enforce the case-sensitive element, attribute, inline style property, and CSS function lists from the hosted appearance validator. Read the same [allowlist data](../../src/core/ui/svg-appearance-rules.json) in both CLIs. Every element must be in the SVG namespace. Attribute namespaces may be empty, XLink for `href`, or XML for `lang` and `space`.
  - Allow an initial XML declaration and reject DOCTYPE, entity declarations, and other processing instructions according to the hosted validator's scan of the original source. Report the declaration or instruction name and its one-based source line.
  - Follow the hosted attribute exceptions. Allow `dx` and `dy` only on `tspan` with finite numbers and an optional `px` suffix. Require `data-scope="context-only"`. Check `xml:lang`, `xml:space`, CSS-like attribute values, and inline and direct `text-decoration` against the hosted rules. Treat `aria-label` as plain text.
  - Report a refused declaration, element, or attribute as `svg-unsafe-content`. Name the feature in the detail and locate the finding at its one-based line in the drawing. Run these checks before the viewBox warning. Rust exposes these checks internally as `validate_declarations(&str)` and `validate_elements(&roxmltree::Document)`, each returning `Result<(), AppearanceError>` with a one-based `line: usize` and `message: String` on refusal.
  - Reject active tags, event handler attributes, and external resources as `svg-unsafe-content`. Require `href` and XLink `href` to use a nonempty fragment or, on `image`, a supported embedded raster URI. Refuse `@import` and external `url(...)` resources in attributes and stylesheets.
  - Allow safe embedded `data:image/*;base64,` data URIs (e.g., `data:image/png;base64,...`, `data:image/jpeg;base64,...`, `data:image/webp;base64,...`, `data:image/gif;base64,...`, excluding `data:image/svg+xml`) and local `#id` fragment references. Allow standard CSS selectors inside `<style>`. Refuse child elements and decoded `<` or `&` characters in a stylesheet, and report a stylesheet refusal at its opening element. CDATA stays literal text and valid XML comments leave the parsed content unchanged.
- **Finite & sane `viewBox` check (`svg-invalid-viewbox`, default `warn`):** When the root `<svg>` declares a `viewBox` attribute, require 4 finite numbers (`minX minY width height`) with `width > 0`, `height > 0`, `width >= 1e-3`, `height >= 1e-3`, aspect ratio `max(width/height, height/width) <= 50`, and coordinate magnitude within `[-1_000_000, 1_000_000]`.
- **Coded findings inside `lintRepoProject`:** Export `collectSvgLayoutFindings({ root, files, promptPaths, readCache, statsOut })` returning structured findings `{ filePath, line, order, code, category, defaultSeverity, detail, fix }` (with codes `svg-invalid-xml`, `svg-unsafe-content`, `svg-invalid-viewbox`) and populating `statsOut.drawings`. Also export `lintSvgLayouts(...)` returning formatted strings for backwards-compatible callers.

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): shared Markdown fence/comment/inline-code scanners (`prompt-metadata.mjs`).
- [Screen rules](../../skills/pdd/references/ui-and-screens.md): authoring and verification context.
