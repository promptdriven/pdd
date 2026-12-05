# Markdown contract sections

Provide shared section selection for Runtime source capture and per-prompt contract accounting. Match the Markdown section selection of runtime-client 2.1.0 and preserve section boundaries when the hosted Runtime reads the resulting upload.

## Domain decisions

- Read ATX levels 1 through 6 with 0–3 leading spaces, space or tab after the opening hashes, and optional closing hashes. Ignore headings inside backtick and tilde fences. Accept a UTF-8 BOM and LF, CRLF, or CR lines. A section includes its heading and ends before the next heading at the same or higher level.
- Recognize GFM slugs with Unicode letters and numbers, underscores, hyphens, and a hyphen for each space or tab. Normalize inline formatting, link labels, and HTML entities. Give duplicate slugs incrementing numeric suffixes. Resolve exact slugs before matching normalized titles, collapsed hyphens, or leading identifiers. Percent-decode a valid selector and accept a selector with leading hashes.
- Return matched titles and unmatched selectors in addition to the excerpt. Emit matched sections in document order and include nested text only once. Include the first H1 heading line as optional context when it is outside the selected sections. Trim the excerpt and join sections with a blank line.
- For upload, return a projection only when every requested selector matches and the projection is smaller in UTF-8 bytes. Keep an original final LF. Archive capture retains whole files for pinned paths, any unanchored reference, and when any included prompt mentions the on-demand `contract.read_section` or `contract.list_sections` tool. Capture follows links in the excerpt when it can slice a dependency and revisits that dependency when more selectors arrive.
- When joining disjoint upload ranges, read the projected outline as the runtime would. Before each range, emit the nearest omitted ancestor heading line that closes every open heading that is not an ancestor of that range, so no selected section nests under the wrong parent, even when an earlier range is deeper than the next one. Emit the first H1 context line at most once: before the first selected range that follows it, so a preamble section before the H1 never repeats it. When no selected range follows the H1, leave the H1 line out of the upload, so it never sits above ranges that come before it in the file. Include only the heading line, without its unselected body. Follow dependencies from that same projection. Accounting an original file keeps the existing excerpt and table-of-contents rules.
- The section table of contents used for size accounting lists unloaded H2 headings when present, otherwise unloaded H2–H6 headings. List at most 40, include heading titles and UTF-8 section lengths, and count the other unloaded headings. Match the runtime-client note and its separators because their bytes count against the cap. Omit the note when all headings have been loaded.

## Public contract

- `MarkdownSections::new(text: &str) -> MarkdownSections` indexes Markdown text for selection and byte accounting.
- `extract(selectors: &[String], include_h1: bool) -> SectionSelection` returns `text: Option<String>`, matched `titles: Vec<String>`, and `unmatched: Vec<String>`. Empty selectors select no text.
- `accounted_excerpt(path: &str, selectors: &[String]) -> Option<String>` adds the Runtime table of contents to the selected text, including for partial matches. An entirely unmatched selection returns `None`.
- `project_contract(text: &str, selectors: &[String]) -> Option<String>` returns a shorter upload excerpt or `None` for a whole-file fallback.
- `outline() -> Vec<OutlineHeading>` lists every heading in document order as `{ level, title, slug, line, end }`, where `line` is the 0-based heading line and `end` the line before which its section ends, counted in the lines the index reads. `select_heading(selector: &str) -> Option<usize>` returns the index in that outline of the first heading the selector matches with the same rules as `extract`. `heading_slug(title: &str) -> String` returns the GFM slug of a heading title before duplicate suffixes.
- `uses_section_tools(text: &str) -> bool` checks for the two case-sensitive tool names at ASCII word boundaries.

## What must not change

- `$contract` schema expansion remains a separate H3-only interface requiring exactly one JSON record. H1/H2 may end an H3 record, and both allow 0–3 leading spaces and optional closing hashes.
- Preserve the repository path and file safety checks used before capture or accounting reads local source.
