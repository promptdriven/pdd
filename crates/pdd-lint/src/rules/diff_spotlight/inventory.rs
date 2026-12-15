// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use pdd_infra::test_paths::is_js_test_path;
use regex::Regex;
use serde::Serialize;
use std::collections::HashSet;
use std::sync::OnceLock;

fn utility_test_dir_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:fixtures?|__fixtures__|helpers?|mocks?|__mocks__|testdata|snapshots?|__snapshots__)/")
            .expect("re")
    })
}

fn py_test_base_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^(?:test_.*|.*_test)\.py$").expect("re"))
}

fn build_line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (idx, b) in text.bytes().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn line_number_at(starts: &[usize], offset: usize) -> usize {
    match starts.binary_search(&offset) {
        Ok(i) => i + 1,
        Err(i) => i.max(1),
    }
}

fn mask_js_non_code(source: &str) -> String {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut prev = b'\0';
    while i < len {
        let ch = bytes[i];
        let next = if i + 1 < len { bytes[i + 1] } else { b'\0' };
        if ch == b'/' && next == b'/' {
            while i < len && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
            continue;
        }
        if ch == b'/' && next == b'*' {
            out.push_str("  ");
            i += 2;
            while i < len {
                if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    out.push_str("  ");
                    i += 2;
                    break;
                }
                out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            continue;
        }
        if ch == b'\'' || ch == b'"' || ch == b'`' {
            let quote = ch;
            out.push(if ch == b'`' { '`' } else { 'q' });
            i += 1;
            while i < len {
                let c = bytes[i];
                if c == b'\\' && i + 1 < len {
                    out.push(' ');
                    out.push(if bytes[i + 1] == b'\n' { '\n' } else { ' ' });
                    i += 2;
                    continue;
                }
                out.push(if c == b'\n' { '\n' } else { ' ' });
                i += 1;
                if c == quote {
                    break;
                }
            }
            prev = b' ';
            continue;
        }
        if ch == b'/' && (prev == b'\0' || b"=(,[!&|?:;{}\n".contains(&prev)) {
            let mut j = i + 1;
            let mut in_class = false;
            let mut closed = false;
            while j < len && bytes[j] != b'\n' {
                if bytes[j] == b'\\' {
                    j += 2;
                    continue;
                }
                if bytes[j] == b'[' {
                    in_class = true;
                } else if bytes[j] == b']' {
                    in_class = false;
                } else if bytes[j] == b'/' && !in_class {
                    closed = true;
                    break;
                }
                j += 1;
            }
            if closed {
                while i <= j {
                    out.push(' ');
                    i += 1;
                }
                while i < len && bytes[i].is_ascii_alphabetic() {
                    out.push(' ');
                    i += 1;
                }
                prev = b' ';
                continue;
            }
        }
        if ch.is_ascii() {
            out.push(ch as char);
            if !ch.is_ascii_whitespace() {
                prev = ch;
            }
            i += 1;
        } else {
            let s = &source[i..];
            if let Some(c) = s.chars().next() {
                out.push(c);
                i += c.len_utf8();
            } else {
                i += 1;
            }
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FocusHit {
    path: String,
    line: usize,
    marker: String,
}

impl FocusHit {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn marker(&self) -> &str {
        &self.marker
    }
}

fn only_doc_or_fixture_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:docs?|fixtures?|__fixtures__|testdata)/|\.md$").expect("re")
    })
}

fn ruby_spec_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:spec/.*\.rb|[^/]+_spec\.rb)$").expect("re"))
}

pub fn find_executable_only_markers(source: &str, file_path: &str) -> Vec<FocusHit> {
    if source.is_empty()
        || only_doc_or_fixture_re().is_match(file_path)
        || utility_test_dir_re().is_match(file_path)
    {
        return Vec::new();
    }
    let base = file_path.rsplit('/').next().unwrap_or(file_path);
    if py_test_base_re().is_match(base) {
        static PY_ONLY_RE: OnceLock<Regex> = OnceLock::new();
        let re = PY_ONLY_RE.get_or_init(|| Regex::new(r"^\s*@pytest\.mark\.only\b").expect("re"));
        let mut hits = Vec::new();
        for (idx, raw) in source.split('\n').enumerate() {
            let line = raw.strip_suffix('\r').unwrap_or(raw);
            if line.trim_start().starts_with('#') {
                continue;
            }
            if re.is_match(line) {
                hits.push(FocusHit {
                    path: file_path.to_string(),
                    line: idx + 1,
                    marker: "@pytest.mark.only".to_string(),
                });
            }
        }
        return hits;
    }
    if ruby_spec_path_re().is_match(file_path) {
        static RB_FOCUS_CALL: OnceLock<Regex> = OnceLock::new();
        static RB_FOCUS_OPT: OnceLock<Regex> = OnceLock::new();
        let call_re = RB_FOCUS_CALL.get_or_init(|| {
            Regex::new(r#"^\s*(fit|fdescribe|fcontext)(?:\s*\(\s*|\s+)['"]"#).expect("re")
        });
        let opt_re = RB_FOCUS_OPT.get_or_init(|| {
            Regex::new(r"^\s*(?:it|describe|context|example|specify|RSpec\.describe)\b.*(?:\bfocus\s*:\s*true\b|:focus\s*=>\s*true\b)").expect("re")
        });
        let mut hits = Vec::new();
        for (idx, raw) in source.split('\n').enumerate() {
            let line = raw.strip_suffix('\r').unwrap_or(raw);
            if line.trim_start().starts_with('#') {
                continue;
            }
            let code_only = line.split('#').next().unwrap_or(line);
            if let Some(cap) = call_re.captures(code_only) {
                hits.push(FocusHit {
                    path: file_path.to_string(),
                    line: idx + 1,
                    marker: cap[1].to_string(),
                });
                continue;
            }
            if opt_re.is_match(code_only) {
                hits.push(FocusHit {
                    path: file_path.to_string(),
                    line: idx + 1,
                    marker: "focus: true".to_string(),
                });
            }
        }
        return hits;
    }
    if !is_js_test_path(file_path) {
        return Vec::new();
    }
    static DOT_ONLY_RE: OnceLock<Regex> = OnceLock::new();
    static FIT_RE: OnceLock<Regex> = OnceLock::new();
    let dot_re = DOT_ONLY_RE.get_or_init(|| {
        Regex::new(r"(?:test|it|describe|suite|context)\s*\.\s*only(?:\s*\.\s*each)?\s*[(`]")
            .expect("re")
    });
    let fit_re = FIT_RE.get_or_init(|| {
        Regex::new(r"(?m)(?:^|[;{}])[ \t]*(fit|fdescribe)[ \t]*\([ \t]*[q`]").expect("re")
    });
    let masked = mask_js_non_code(source);
    let ls = build_line_starts(&masked);
    let bytes = masked.as_bytes();
    let mut hits = Vec::new();
    let mut seen: HashSet<usize> = HashSet::new();

    for m in dot_re.find_iter(&masked) {
        if m.start() > 0 {
            let prev = bytes[m.start() - 1];
            if prev.is_ascii_alphanumeric() || matches!(prev, b'.' | b'_' | b'$') {
                continue;
            }
        }
        let raw_match = m.as_str();
        let trimmed = raw_match.trim_end_matches(['(', '`', ' ', '\t', '\r', '\n']);
        if !trimmed.ends_with("each") && !raw_match.ends_with('(') {
            continue;
        }
        let line = line_number_at(&ls, m.start());
        if seen.insert(line) {
            let compact: String = trimmed.chars().filter(|c| !c.is_whitespace()).collect();
            hits.push(FocusHit {
                path: file_path.to_string(),
                line,
                marker: compact,
            });
        }
    }
    for cap in fit_re.captures_iter(&masked) {
        let Some(m_name) = cap.get(1) else { continue };
        let line = line_number_at(&ls, m_name.start());
        if seen.insert(line) {
            hits.push(FocusHit {
                path: file_path.to_string(),
                line,
                marker: m_name.as_str().to_string(),
            });
        }
    }
    hits.sort_by_key(|h| h.line);
    hits
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ConflictHit {
    path: String,
    line: usize,
}

impl ConflictHit {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }
}

fn conflict_fixture_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:fixtures?|__fixtures__|testdata)/").expect("re"))
}

fn markdown_ext_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)\.(?:md|mdx|markdown)$").expect("re"))
}

pub fn find_conflict_markers(source: &str, file_path: &str) -> Vec<ConflictHit> {
    if source.is_empty() || conflict_fixture_re().is_match(file_path) {
        return Vec::new();
    }
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re = FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("re"));
    let close_re = CLOSE_RE.get_or_init(|| Regex::new(r"^ {0,3}(?:`+|~+)[ \t]*$").expect("re"));

    let is_markdown = markdown_ext_re().is_match(file_path);
    let mut fence: Option<(char, usize)> = None;
    let mut state: u8 = 0; // 0 = outside, 1 = saw <<<<<<<, 2 = saw =======
    let mut start_line = 0usize;
    let mut hits = Vec::new();

    for (idx, raw) in source.split('\n').enumerate() {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        if is_markdown {
            if let Some((fch, flen)) = fence {
                if let Some(cap) = fence_re.captures(line) {
                    let tok = &cap[1];
                    if tok.starts_with(fch) && tok.len() >= flen && close_re.is_match(line) {
                        fence = None;
                    }
                }
                continue;
            }
            if let Some(cap) = fence_re.captures(line) {
                let tok = &cap[1];
                let rest = &cap[2];
                let fch = tok.chars().next().unwrap_or('`');
                if !(fch == '`' && rest.contains('`')) {
                    fence = Some((fch, tok.len()));
                    state = 0;
                    continue;
                }
            }
        }
        if line.starts_with("<<<<<<<")
            && (line.len() == 7 || line.as_bytes()[7].is_ascii_whitespace())
        {
            state = 1;
            start_line = idx + 1;
        } else if state == 1 && line == "=======" {
            state = 2;
        } else if state == 2
            && line.starts_with(">>>>>>>")
            && (line.len() == 7 || line.as_bytes()[7].is_ascii_whitespace())
        {
            hits.push(ConflictHit {
                path: file_path.to_string(),
                line: start_line,
            });
            state = 0;
        }
    }
    hits
}
