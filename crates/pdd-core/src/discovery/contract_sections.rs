// Prompt: prompts/cli/contract-markdown-sections.prompt.md

use super::markdown_refs::percent_decode_uri;
use regex::{Captures, Regex};
use std::collections::{BTreeSet, HashSet};
use std::sync::LazyLock;

static HEADING: LazyLock<Regex> =
    LazyLock::new(|| re(r"^ {0,3}(#{1,6})[ \t]+(.+?)(?:[ \t]+#+[ \t]*)?$"));
static CLOSING_HASHES: LazyLock<Regex> = LazyLock::new(|| re(r"[ \t]+#+[ \t]*$"));
static FENCE: LazyLock<Regex> = LazyLock::new(|| re(r"^ {0,3}(`{3,}|~{3,})(.*)$"));
static LINK: LazyLock<Regex> = LazyLock::new(|| re(r"\[([^\]]+)\]\([^)]+\)"));
static HTML: LazyLock<Regex> = LazyLock::new(|| re(r"<[^>]+>"));
static ENTITY: LazyLock<Regex> = LazyLock::new(|| re(r"&#(?:([0-9]+)|x([0-9a-fA-F]+));"));
static BOLD: LazyLock<Regex> = LazyLock::new(|| re(r"__([^_\n]+)__"));
static ITALIC: LazyLock<Regex> = LazyLock::new(|| re(r"_([^_\n]+)_"));
static LEADING_ID: LazyLock<Regex> =
    LazyLock::new(|| re(r"^`?([A-Za-z0-9][A-Za-z0-9_.-]*)`?(?:\s*(?:[:—–-]|[(\[]|$))"));
static NON_SLUG: LazyLock<Regex> = LazyLock::new(|| re(r"[^\p{L}\p{N}_ \t-]+"));
static NON_KEY: LazyLock<Regex> = LazyLock::new(|| re(r"[^\p{L}\p{N}]+"));
static HYPHEN_RUN: LazyLock<Regex> = LazyLock::new(|| re(r"-{2,}"));
static SECTION_TOOL: LazyLock<Regex> =
    LazyLock::new(|| re(r"(?-u:\b)contract\.(?:read_section|list_sections)(?-u:\b)"));

fn re(pattern: &str) -> Regex {
    Regex::new(pattern).expect("contract Markdown pattern")
}

fn strip_emphasis(text: &str, pattern: &Regex) -> String {
    let word = |b: &u8| b.is_ascii_alphanumeric() || *b == b'_';
    let mut out = String::new();
    let mut cursor = 0;
    let mut next = 0;
    while let Some(capture) = pattern.captures_at(text, next) {
        let matched = capture.get(0).unwrap();
        let start = matched.start();
        let end = matched.end();
        if !start
            .checked_sub(1)
            .and_then(|i| text.as_bytes().get(i))
            .is_some_and(word)
            && !text.as_bytes().get(end).is_some_and(word)
        {
            out.push_str(&text[cursor..start]);
            out.push_str(&capture[1]);
            cursor = end;
            next = end;
        } else {
            next = start + 1;
        }
    }
    out.push_str(&text[cursor..]);
    out
}

fn title(raw: &str) -> String {
    let text = CLOSING_HASHES.replace(raw, "");
    let text = LINK.replace_all(text.trim(), "$1");
    let text = HTML.replace_all(&text, "");
    let text = ENTITY.replace_all(&text, |caps: &Captures| {
        let number = caps.get(1).map_or_else(
            || u32::from_str_radix(&caps[2], 16),
            |value| value.as_str().parse(),
        );
        number
            .ok()
            .and_then(char::from_u32)
            .map_or_else(|| caps[0].to_owned(), |c| c.to_string())
    });
    let text = text
        .replace("&amp;", "&")
        .replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&#39;", "'")
        .replace("&apos;", "'")
        .replace(['*', '~', '`'], "");
    strip_emphasis(&strip_emphasis(&text, &BOLD), &ITALIC)
        .trim()
        .to_owned()
}

fn slug(raw: &str) -> String {
    let lower = title(raw).to_lowercase();
    NON_SLUG
        .replace_all(&lower, "")
        .replace([' ', '\t'], "-")
        .trim_matches('-')
        .to_owned()
}

fn key(raw: &str) -> String {
    NON_KEY
        .replace_all(&title(raw).to_lowercase(), "")
        .into_owned()
}

#[derive(Debug)]
struct Heading<'a> {
    level: usize,
    start: usize,
    end: usize,
    line: &'a str,
    title: String,
    slug: String,
    base_slug: String,
    key: String,
    lead: String,
}

pub struct MarkdownSections<'a> {
    lines: Vec<&'a str>,
    headings: Vec<Heading<'a>>,
    full_bytes: usize,
}

#[derive(Default)]
pub struct SectionSelection {
    pub text: Option<String>,
    pub titles: Vec<String>,
    pub unmatched: Vec<String>,
}

impl<'a> MarkdownSections<'a> {
    pub fn new(text: &'a str) -> Self {
        let lines: Vec<_> = text
            .trim_start_matches('\u{feff}')
            .split('\n')
            .flat_map(|part| part.strip_suffix('\r').unwrap_or(part).split('\r'))
            .collect();
        let mut headings = Vec::<Heading>::new();
        let mut open_headings = Vec::<usize>::new();
        let mut slugs = HashSet::new();
        let mut fence: Option<(u8, usize)> = None;
        for (line_no, &line) in lines.iter().enumerate() {
            if let Some(marker) = FENCE.captures(line) {
                let ch = marker[1].as_bytes()[0];
                let len = marker[1].len();
                if let Some((active, min_len)) = fence {
                    if ch == active && len >= min_len && marker[2].trim().is_empty() {
                        fence = None;
                    }
                    continue;
                }
                if ch != b'`' || !marker[2].contains('`') {
                    fence = Some((ch, len));
                    continue;
                }
            }
            if fence.is_some() {
                continue;
            }
            let Some(heading) = HEADING.captures(line) else {
                continue;
            };
            let level = heading[1].len();
            let raw_title = heading[2].trim();
            let heading_title = title(raw_title);
            if heading_title.is_empty() {
                continue;
            }
            while let Some(&last) = open_headings.last() {
                if headings[last].level < level {
                    break;
                }
                headings[last].end = line_no;
                open_headings.pop();
            }
            let base_slug = slug(&heading_title);
            let mut unique = base_slug.clone();
            if !base_slug.is_empty() {
                let mut suffix = 1;
                while !slugs.insert(unique.clone()) {
                    unique = format!("{base_slug}-{suffix}");
                    suffix += 1;
                }
            }
            open_headings.push(headings.len());
            headings.push(Heading {
                level,
                start: line_no,
                end: lines.len(),
                line,
                key: key(&heading_title),
                title: heading_title,
                slug: unique,
                base_slug,
                lead: LEADING_ID
                    .captures(raw_title)
                    .map_or_else(String::new, |m| m[1].to_lowercase()),
            });
        }
        Self {
            lines,
            headings,
            full_bytes: text.len(),
        }
    }

    fn section_text(&self, heading: &Heading) -> String {
        self.lines[heading.start..heading.end]
            .join("\n")
            .trim_end()
            .to_owned()
    }

    pub fn extract(&self, selectors: &[String], include_h1: bool) -> SectionSelection {
        self.select(selectors, include_h1, false)
    }

    fn match_sections(&self, selectors: &[String]) -> (Vec<&Heading<'a>>, Vec<String>) {
        let mut matched = BTreeSet::new();
        let mut unmatched = Vec::new();
        for selector in selectors.iter().map(|s| s.trim()).filter(|s| !s.is_empty()) {
            let raw = selector.trim_start_matches('#');
            let decoded = raw.contains('%').then(|| percent_decode_uri(raw)).flatten();
            let raw = decoded.as_deref().unwrap_or(raw);
            let sel_slug = slug(raw);
            if let Some(index) = self
                .headings
                .iter()
                .position(|h| !sel_slug.is_empty() && h.slug == sel_slug)
            {
                matched.insert(index);
                continue;
            }
            let name = title(raw).to_lowercase();
            let norm = key(raw);
            let collapsed = HYPHEN_RUN.replace_all(&sel_slug, "-");
            let mut found = false;
            for (index, heading) in self.headings.iter().enumerate() {
                if heading.title.to_lowercase() == name
                    || (!sel_slug.is_empty() && heading.base_slug == sel_slug)
                    || (!collapsed.is_empty()
                        && [&heading.slug, &heading.base_slug]
                            .iter()
                            .any(|s| HYPHEN_RUN.replace_all(s, "-") == collapsed))
                    || (!norm.is_empty() && (heading.key == norm || key(&heading.lead) == norm))
                    || (!heading.lead.is_empty() && heading.lead == name)
                {
                    matched.insert(index);
                    found = true;
                }
            }
            if !found {
                unmatched.push(selector.to_owned());
            }
        }
        let mut sections = Vec::<&Heading>::new();
        for index in matched {
            let heading = &self.headings[index];
            if sections
                .last()
                .is_none_or(|parent| parent.end < heading.end)
            {
                sections.push(heading);
            }
        }
        (sections, unmatched)
    }

    /// Return sorted, merged 0-indexed half-open `(start, end)` line ranges in the original
    /// document matching `selectors` (plus the H1 heading line when `include_h1` is true).
    pub fn section_line_ranges(
        &self,
        selectors: &[String],
        include_h1: bool,
    ) -> Vec<(usize, usize)> {
        let (sections, _) = self.match_sections(selectors);
        if sections.is_empty() {
            return Vec::new();
        }
        let mut raw_ranges: Vec<(usize, usize)> = Vec::with_capacity(sections.len() + 1);
        if include_h1 {
            if let Some(h1) = self.headings.iter().find(|h| h.level == 1) {
                raw_ranges.push((h1.start, (h1.start + 1).min(self.lines.len())));
            }
        }
        for section in sections {
            raw_ranges.push((section.start, section.end.min(self.lines.len())));
        }
        raw_ranges.sort_unstable();
        let mut merged: Vec<(usize, usize)> = Vec::new();
        for (start, end) in raw_ranges {
            if start >= end {
                continue;
            }
            if let Some(last) = merged.last_mut() {
                if start <= last.1 {
                    last.1 = last.1.max(end);
                    continue;
                }
            }
            merged.push((start, end));
        }
        merged
    }

    fn select(
        &self,
        selectors: &[String],
        include_h1: bool,
        preserve_boundaries: bool,
    ) -> SectionSelection {
        let (sections, unmatched) = self.match_sections(selectors);
        if sections.is_empty() {
            return SectionSelection {
                unmatched,
                ..Default::default()
            };
        }
        let h1 = include_h1
            .then(|| self.headings.iter().find(|h| h.level == 1))
            .flatten()
            .filter(|h1| {
                !sections
                    .iter()
                    .any(|h| h.start <= h1.start && h1.start < h.end)
            });
        // The H1 context line goes first. In an upload projection it goes before
        // the first selected section after it, and is left out when none follows.
        let h1_at = h1.and_then(|h1| {
            if preserve_boundaries {
                sections.iter().position(|h| h.start > h1.start)
            } else {
                Some(0)
            }
        });
        let mut parts = Vec::new();
        let mut outline = Vec::<&Heading>::new();
        for (index, &section) in sections.iter().enumerate() {
            if let Some(h1) = h1.filter(|_| h1_at == Some(index)) {
                parts.push(h1.line.to_owned());
                self.open(&mut outline, h1);
            }
            if preserve_boundaries {
                if let Some(boundary) = self.boundary(&outline, section) {
                    parts.push(boundary.line.to_owned());
                    self.open(&mut outline, boundary);
                }
            }
            parts.push(self.section_text(section));
            for heading in self
                .headings
                .iter()
                .filter(|h| section.start <= h.start && h.start < section.end)
            {
                self.open(&mut outline, heading);
            }
        }

        SectionSelection {
            text: Some(parts.join("\n\n").trim().to_owned()),
            titles: sections.iter().map(|h| h.title.clone()).collect(),
            unmatched,
        }
    }

    /// Track the outline the Runtime reads from the projection.
    fn open<'h>(&self, outline: &mut Vec<&'h Heading<'a>>, heading: &'h Heading<'a>) {
        while outline.last().is_some_and(|h| h.level >= heading.level) {
            outline.pop();
        }
        outline.push(heading);
    }

    /// The nearest omitted ancestor heading of `section` that closes every
    /// open heading that is not an ancestor, so `section` keeps its parent.
    fn boundary(&self, outline: &[&Heading<'a>], section: &Heading) -> Option<&Heading<'a>> {
        let contains = |h: &Heading| h.start < section.start && section.start < h.end;
        let stray = outline
            .iter()
            .find(|h| h.level < section.level && !contains(h))?;
        self.headings.iter().rfind(|h| {
            h.level <= stray.level
                && contains(h)
                && !outline.iter().any(|open| std::ptr::eq(*open, *h))
        })
    }

    pub fn accounted_excerpt(&self, path: &str, selectors: &[String]) -> Option<String> {
        let SectionSelection {
            text,
            titles,
            unmatched,
        } = self.extract(selectors, true);
        let mut text = text.filter(|_| unmatched.is_empty())?;
        let loaded: HashSet<_> = titles.iter().map(|title| key(title)).collect();
        let unloaded: Vec<_> = self
            .headings
            .iter()
            .filter(|h| h.level >= 2 && !loaded.contains(&h.key))
            .collect();
        if unloaded.is_empty() {
            return Some(text);
        }
        let has_h2 = unloaded.iter().any(|h| h.level == 2);
        let mut listing: Vec<_> = unloaded
            .iter()
            .filter(|h| !has_h2 || h.level == 2)
            .take(40)
            .map(|h| {
                let label = if h.slug.is_empty() { &h.title } else { &h.slug };
                format!(
                    "#{label} ({}, {} B)",
                    h.title,
                    format_bytes(self.section_text(h).len())
                )
            })
            .collect();
        let other = unloaded.len() - listing.len();
        if other > 0 {
            listing.push(format!(
                "... (+{other} nested/additional headings; call contract.list_sections)"
            ));
        }
        text.push_str(&format!(
            "\n\n[Section-scoped excerpt of `{path}` (full file {} B). Additional headings available on demand via `call_batch` `target: \"contract.read_section\"`, `args: {{\"path\": \"{path}\", \"heading\": \"<slug or title>\"}}`: {}]",
            format_bytes(self.full_bytes), listing.join(", ")
        ));
        Some(text)
    }
}

pub(super) fn format_bytes(bytes: usize) -> String {
    let digits = bytes.to_string();
    let first = (digits.len() - 1) % 3 + 1;
    let (prefix, rest) = digits.split_at(first);
    let mut out = prefix.to_owned();
    for index in (0..rest.len()).step_by(3) {
        out.push(',');
        out.push_str(&rest[index..index + 3]);
    }
    out
}

pub fn project_contract(text: &str, selectors: &[String]) -> Option<String> {
    let SectionSelection {
        text: selected,
        unmatched,
        ..
    } = MarkdownSections::new(text).select(selectors, true, true);
    let mut selected = selected.filter(|_| unmatched.is_empty())?;
    if text.ends_with('\n') {
        selected.push('\n');
    }
    (selected.len() < text.len()).then_some(selected)
}

pub fn uses_section_tools(text: &str) -> bool {
    SECTION_TOOL.is_match(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    const GUIDE: &str = "# Guide\n\n<a id=\"service-boundary\"></a>\n## Service scope\n\nParent rule.\n\n### Small section\n\nTwo words.\n\nSetext heading\n--------------\n\nUnderlined body.\n\n## Other notes\n\nEnd.\n";

    #[test]
    fn accounted_excerpt_returns_none_when_any_selector_misses() {
        let sections = MarkdownSections::new(GUIDE);
        for selectors in [
            vec!["service-boundary"],
            vec!["no-such-heading"],
            vec!["setext-heading"],
            vec!["service-boundary", "small-section"],
            vec!["small-section", "service-boundary"],
            vec!["no-such-heading", "small-section"],
        ] {
            let owned: Vec<String> = selectors.into_iter().map(str::to_owned).collect();
            assert!(
                sections
                    .accounted_excerpt("docs/guide.md", &owned)
                    .is_none(),
                "expected None for selectors {owned:?}"
            );
        }
    }

    #[test]
    fn accounted_excerpt_preserves_nested_section_deduplication() {
        let sections = MarkdownSections::new(GUIDE);
        let parent = sections
            .accounted_excerpt("docs/guide.md", &["service-scope".to_owned()])
            .expect("parent matches");
        let nested = sections
            .accounted_excerpt(
                "docs/guide.md",
                &["service-scope".to_owned(), "small-section".to_owned()],
            )
            .expect("parent + child match");
        assert_eq!(nested, parent);
        assert!(nested.contains("Two words."));
    }
}
