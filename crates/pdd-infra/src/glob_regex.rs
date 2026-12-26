// Prompt: prompts/cli/infra-glob-regex.prompt.md

use regex::Regex;
use sha2::{Digest, Sha256};
use std::collections::HashSet;

pub const MAX_GLOB_WILDCARDS: usize = 12;
const MAX_REGEX_GROUP_DEPTH: usize = 16;
const MAX_BRANCH_UNBOUNDED_QUANTIFIERS: usize = 3;

#[derive(Debug, Clone)]
pub struct GlobMatcher {
    raw: String,
    segments: Vec<String>,
    ascii_case_pairs: bool,
}

impl GlobMatcher {
    pub fn raw(&self) -> &str {
        &self.raw
    }

    pub fn matches(&self, candidate_path: &str) -> bool {
        if candidate_path.is_empty() {
            return false;
        }
        let norm = normalize_slashes(candidate_path);
        if norm.is_empty() {
            return false;
        }
        let path_segs: Vec<&str> = norm.split('/').collect();
        match_glob_segments(&self.segments, &path_segs, self.ascii_case_pairs)
    }
}

fn normalize_slashes(input: &str) -> String {
    let replaced = input.trim().replace('\\', "/");
    let stripped = replaced.strip_prefix("./").unwrap_or(&replaced);
    let mut out = String::with_capacity(stripped.len());
    let mut prev_slash = false;
    for ch in stripped.chars() {
        if ch == '/' {
            if !prev_slash {
                out.push('/');
            }
            prev_slash = true;
        } else {
            out.push(ch);
            prev_slash = false;
        }
    }
    out.trim_matches('/').to_string()
}

fn match_segment_linear(pattern: &str, text: &str, ascii_case_pairs: bool) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut star_idx: Option<usize> = None;
    let mut match_idx = 0usize;
    while ti < t.len() {
        let matched_width = match p.get(pi) {
            Some('[') if ascii_case_pairs && p[pi + 1].eq_ignore_ascii_case(&t[ti]) => Some(4),
            Some('[') if ascii_case_pairs => None,
            Some(&ch) if ch == '?' || (ch != '*' && ch == t[ti]) => Some(1),
            _ => None,
        };
        if let Some(width) = matched_width {
            pi += width;
            ti += 1;
        } else if p.get(pi) == Some(&'*') {
            star_idx = Some(pi);
            pi += 1;
            match_idx = ti;
        } else if let Some(si) = star_idx {
            pi = si + 1;
            match_idx += 1;
            ti = match_idx;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

fn match_glob_segments(glob_segs: &[String], path_segs: &[&str], ascii_case_pairs: bool) -> bool {
    let m = glob_segs.len();
    let n = path_segs.len();
    let mut prev = vec![false; n + 1];
    prev[0] = true;
    for i in 1..=m {
        let g = &glob_segs[i - 1];
        let mut curr = vec![false; n + 1];
        if g == "**" {
            curr[0] = prev[0];
            for j in 1..=n {
                curr[j] = prev[j] || curr[j - 1];
            }
        } else {
            for j in 1..=n {
                if prev[j - 1] && match_segment_linear(g, path_segs[j - 1], ascii_case_pairs) {
                    curr[j] = true;
                }
            }
        }
        prev = curr;
    }
    prev[n]
}

pub fn compile_glob_matcher(glob: &str) -> Option<GlobMatcher> {
    compile_glob(glob, false)
}

pub fn compile_glob_matcher_with_ascii_case_pairs(glob: &str) -> Option<GlobMatcher> {
    compile_glob(glob, true)
}

fn valid_ascii_case_pairs(glob: &str) -> bool {
    let mut bytes = glob.bytes();
    while let Some(byte) = bytes.next() {
        match byte {
            b'[' => {
                let (Some(first), Some(second), Some(b']')) =
                    (bytes.next(), bytes.next(), bytes.next())
                else {
                    return false;
                };
                if !first.is_ascii_alphabetic()
                    || first == second
                    || !first.eq_ignore_ascii_case(&second)
                {
                    return false;
                }
            }
            b']' => return false,
            _ => {}
        }
    }
    true
}

fn compile_glob(glob: &str, ascii_case_pairs: bool) -> Option<GlobMatcher> {
    let clean = normalize_slashes(glob);
    if clean.is_empty()
        || clean.len() > 256
        || (ascii_case_pairs && !valid_ascii_case_pairs(&clean))
    {
        return None;
    }
    let mut segments: Vec<String> = Vec::new();
    for raw_seg in clean.split('/') {
        let collapsed = if !raw_seg.is_empty() && raw_seg.chars().all(|c| c == '*') {
            if raw_seg.len() >= 2 {
                "**".to_string()
            } else {
                "*".to_string()
            }
        } else {
            let mut s = String::with_capacity(raw_seg.len());
            let mut prev_star = false;
            for c in raw_seg.chars() {
                if c == '*' {
                    if !prev_star {
                        s.push('*');
                    }
                    prev_star = true;
                } else {
                    s.push(c);
                    prev_star = false;
                }
            }
            s
        };
        if collapsed == "**" && segments.last().is_some_and(|last| last == "**") {
            continue;
        }
        segments.push(collapsed);
    }
    let mut wildcards = 0usize;
    for seg in &segments {
        if seg == "**" {
            wildcards += 1;
        } else {
            wildcards += seg.chars().filter(|&c| c == '*' || c == '?').count();
        }
    }
    if wildcards > MAX_GLOB_WILDCARDS {
        return None;
    }
    Some(GlobMatcher {
        raw: clean,
        segments,
        ascii_case_pairs,
    })
}

#[derive(Clone, Copy)]
struct Quantifier {
    len: usize,
    unbounded: bool,
    repeats: bool,
    nullable: bool,
}

fn read_regex_quantifier(chars: &[char], pos: usize) -> Option<Quantifier> {
    if pos >= chars.len() {
        return None;
    }
    let ch = chars[pos];
    if ch == '*' || ch == '+' {
        let lazy = usize::from(chars.get(pos + 1) == Some(&'?'));
        return Some(Quantifier {
            len: 1 + lazy,
            unbounded: true,
            repeats: true,
            nullable: ch == '*',
        });
    }
    if ch == '?' {
        let lazy = usize::from(chars.get(pos + 1) == Some(&'?'));
        return Some(Quantifier {
            len: 1 + lazy,
            unbounded: false,
            repeats: false,
            nullable: true,
        });
    }
    if ch == '{' {
        let mut idx = pos + 1;
        let min_start = idx;
        while idx < chars.len() && chars[idx].is_ascii_digit() {
            idx += 1;
        }
        if idx == min_start {
            return None;
        }
        let min: usize = chars[min_start..idx]
            .iter()
            .collect::<String>()
            .parse()
            .ok()?;
        let (max, has_unbounded) = if chars.get(idx) == Some(&',') {
            idx += 1;
            let max_start = idx;
            while idx < chars.len() && chars[idx].is_ascii_digit() {
                idx += 1;
            }
            if idx == max_start {
                (usize::MAX, true)
            } else {
                let parsed: usize = chars[max_start..idx]
                    .iter()
                    .collect::<String>()
                    .parse()
                    .ok()?;
                (parsed, false)
            }
        } else {
            (min, false)
        };
        if chars.get(idx) != Some(&'}') || max < min {
            return None;
        }
        idx += 1;
        if chars.get(idx) == Some(&'?') {
            idx += 1;
        }
        return Some(Quantifier {
            len: idx - pos,
            unbounded: has_unbounded,
            repeats: max > 1,
            nullable: min == 0,
        });
    }
    None
}

#[derive(Clone)]
struct Branch {
    first_char: Option<char>,
    pure_literal_prefix: bool,
    len: usize,
    prev_unbounded: bool,
    unbounded_count: usize,
}

impl Branch {
    fn new() -> Self {
        Self {
            first_char: None,
            pure_literal_prefix: true,
            len: 0,
            prev_unbounded: false,
            unbounded_count: 0,
        }
    }
}

struct Frame {
    is_lookaround: bool,
    is_root: bool,
    has_inner_quantifier: bool,
    has_unbounded_quantifier: bool,
    has_alternation: bool,
    has_ambiguous_alternation: bool,
    branches: Vec<Branch>,
}

impl Frame {
    fn new(is_root: bool, is_lookaround: bool) -> Self {
        Self {
            is_lookaround,
            is_root,
            has_inner_quantifier: false,
            has_unbounded_quantifier: false,
            has_alternation: false,
            has_ambiguous_alternation: false,
            branches: vec![Branch::new()],
        }
    }
}

fn is_safe_regex_pattern(pattern: &str, clean_flags: &str) -> bool {
    let ignore_case = clean_flags.contains('i');
    let unicode_ignore_case = ignore_case && clean_flags.contains('u');
    let norm_char = |ch: char| {
        if ignore_case {
            ch.to_lowercase().next().unwrap_or(ch)
        } else {
            ch
        }
    };
    let chars: Vec<char> = pattern.chars().collect();
    let mut stack = vec![Frame::new(true, false)];

    let record_atom =
        |stack: &mut Vec<Frame>, lit: Option<char>, quant: Option<Quantifier>| -> bool {
            let top = stack.last_mut().expect("root frame");
            let branch = top.branches.last_mut().expect("branch");
            if branch.len == 0 {
                if let Some(c) = lit {
                    if branch.pure_literal_prefix {
                        branch.first_char = Some(norm_char(c));
                    }
                } else {
                    branch.pure_literal_prefix = false;
                }
            }
            branch.len += 1;
            if let Some(q) = quant {
                top.has_inner_quantifier = true;
                if q.unbounded {
                    top.has_unbounded_quantifier = true;
                    if branch.prev_unbounded {
                        return false;
                    }
                    branch.unbounded_count += 1;
                    if branch.unbounded_count > MAX_BRANCH_UNBOUNDED_QUANTIFIERS {
                        return false;
                    }
                    branch.prev_unbounded = true;
                } else if !q.nullable {
                    branch.prev_unbounded = false;
                }
            } else {
                branch.prev_unbounded = false;
            }
            true
        };

    let mut in_char_class = false;
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        if in_char_class {
            if ch == '\\' {
                i += 2;
                continue;
            }
            if ch == ']' {
                in_char_class = false;
                i += 1;
                let q = read_regex_quantifier(&chars, i);
                if let Some(qv) = q {
                    i += qv.len;
                }
                if !record_atom(&mut stack, None, q) {
                    return false;
                }
                continue;
            }
            i += 1;
            continue;
        }

        if ch == '\\' {
            let Some(&esc) = chars.get(i + 1) else {
                return false;
            };
            if ('1'..='9').contains(&esc) || esc == 'k' {
                return false;
            }
            let mut step = 2usize;
            if matches!(esc, 'p' | 'P' | 'u') && chars.get(i + 2) == Some(&'{') {
                let Some(rel_close) = chars[i + 3..].iter().position(|&c| c == '}') else {
                    return false;
                };
                step = 3 + rel_close + 1;
            } else if esc == 'x'
                && i + 4 <= chars.len()
                && chars[i + 2..i + 4].iter().all(char::is_ascii_hexdigit)
            {
                step = 4;
            } else if esc == 'u'
                && i + 6 <= chars.len()
                && chars[i + 2..i + 6].iter().all(char::is_ascii_hexdigit)
            {
                step = 6;
            } else if esc == 'c' && i + 2 < chars.len() {
                step = 3;
            }
            if esc == 'b' || esc == 'B' {
                i += step;
                continue;
            }
            i += step;
            let q = read_regex_quantifier(&chars, i);
            if let Some(qv) = q {
                i += qv.len;
            }
            let lit = if matches!(
                esc,
                'd' | 'D' | 'w' | 'W' | 's' | 'S' | 'p' | 'P' | 'x' | 'u' | 'c' | '0'
            ) {
                None
            } else {
                Some(match esc {
                    't' => '\t',
                    'n' => '\n',
                    'r' => '\r',
                    'f' => '\x0c',
                    'v' => '\x0b',
                    other => other,
                })
            };
            if !record_atom(&mut stack, lit, q) {
                return false;
            }
            continue;
        }

        if ch == '[' {
            in_char_class = true;
            i += 1;
            continue;
        }

        if ch == '(' {
            if stack.len() > MAX_REGEX_GROUP_DEPTH {
                return false;
            }
            let mut is_lookaround = false;
            let mut step = 1usize;
            if chars.get(i + 1) == Some(&'?') {
                let rest = &chars[i + 2..];
                if rest.first() == Some(&':') {
                    step = 3;
                } else if matches!(rest.first(), Some('=' | '!')) {
                    is_lookaround = true;
                    step = 3;
                } else if rest.len() >= 2 && rest[0] == '<' && matches!(rest[1], '=' | '!') {
                    is_lookaround = true;
                    step = 4;
                } else if rest.first() == Some(&'<') {
                    let Some(close) = rest.iter().position(|&c| c == '>') else {
                        return false;
                    };
                    if close <= 1 {
                        return false;
                    }
                    step = 2 + close + 1;
                } else {
                    return false;
                }
            }
            stack.push(Frame::new(false, is_lookaround));
            i += step;
            continue;
        }

        if ch == '|' {
            stack
                .last_mut()
                .expect("frame")
                .branches
                .push(Branch::new());
            i += 1;
            continue;
        }

        if ch == ')' {
            if stack.len() <= 1 {
                return false;
            }
            let frame = stack.pop().expect("frame");
            if frame.is_lookaround && frame.has_unbounded_quantifier {
                return false;
            }
            i += 1;
            let group_has_alt = frame.branches.len() > 1 || frame.has_alternation;
            let mut ambiguous_alt = frame.has_ambiguous_alternation;
            if frame.branches.len() > 1 {
                if unicode_ignore_case {
                    ambiguous_alt = true;
                } else {
                    let mut starts = HashSet::new();
                    for br in &frame.branches {
                        if br.len == 0 || !br.pure_literal_prefix {
                            ambiguous_alt = true;
                            break;
                        }
                        if let Some(fc) = br.first_char {
                            starts.insert(fc);
                        } else {
                            ambiguous_alt = true;
                            break;
                        }
                    }
                    if !ambiguous_alt && starts.len() != frame.branches.len() {
                        ambiguous_alt = true;
                    }
                }
            }
            let q = read_regex_quantifier(&chars, i);
            if let Some(qv) = q {
                if frame.is_lookaround || frame.has_inner_quantifier {
                    return false;
                }
                if qv.repeats && (ambiguous_alt || (unicode_ignore_case && group_has_alt)) {
                    return false;
                }
                i += qv.len;
            }
            if !frame.is_lookaround && !frame.is_root {
                let effective = q.or_else(|| {
                    frame.has_unbounded_quantifier.then_some(Quantifier {
                        len: 0,
                        unbounded: true,
                        repeats: true,
                        nullable: false,
                    })
                });
                if !record_atom(&mut stack, None, effective) {
                    return false;
                }
                let parent = stack.last_mut().expect("parent");
                parent.has_inner_quantifier |= frame.has_inner_quantifier;
                parent.has_unbounded_quantifier |= frame.has_unbounded_quantifier;
                parent.has_alternation |= group_has_alt;
                parent.has_ambiguous_alternation |= ambiguous_alt;
            }
            continue;
        }

        if ch == '^' || ch == '$' {
            i += 1;
            continue;
        }

        if read_regex_quantifier(&chars, i).is_some() {
            return false;
        }
        i += 1;
        let q = read_regex_quantifier(&chars, i);
        if let Some(qv) = q {
            i += qv.len;
        }
        let lit = if ch == '.' { None } else { Some(ch) };
        if !record_atom(&mut stack, lit, q) {
            return false;
        }
    }

    !in_char_class && stack.len() == 1
}

pub fn parse_regex_safe(pattern: &str, flags: &str) -> Option<Regex> {
    if pattern.is_empty() || pattern.len() > 512 || flags.len() > 8 {
        return None;
    }
    let mut seen = HashSet::new();
    let mut clean_flags = String::new();
    for ch in flags.chars() {
        if ch == 'g' || ch == 'y' {
            continue;
        }
        if !matches!(ch, 'i' | 'm' | 's' | 'u') {
            return None;
        }
        if seen.insert(ch) {
            clean_flags.push(ch);
        }
    }
    if !is_safe_regex_pattern(pattern, &clean_flags) {
        return None;
    }
    let mut inline = String::new();
    for ch in clean_flags.chars() {
        if matches!(ch, 'i' | 'm' | 's') {
            inline.push(ch);
        }
    }
    let full = if inline.is_empty() {
        pattern.to_string()
    } else {
        format!("(?{inline}){pattern}")
    };
    Regex::new(&full).ok()
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}
