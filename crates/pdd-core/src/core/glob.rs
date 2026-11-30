// Prompt: prompts/pdd-core/paths-and-globs.prompt.md

use serde::{Deserialize, Serialize};

pub const MAX_GLOB_LEN: usize = 256;
pub const MAX_GLOB_WILDCARDS: usize = 12;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GlobError {
    Empty,
    TooLong,
    Backslash,
    ControlChar,
    TooManyWildcards,
}

impl GlobError {
    pub fn code(&self) -> &'static str {
        match self {
            GlobError::Empty => "empty-pattern",
            GlobError::TooLong => "pattern-too-long",
            GlobError::Backslash => "backslash-not-allowed",
            GlobError::ControlChar => "control-char",
            GlobError::TooManyWildcards => "too-many-wildcards",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GlobMatchResult {
    pub ok: bool,
    pub matched: bool,
    pub error: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PatSegment {
    DoubleStar,
    Segment(Vec<SegToken>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SegToken {
    Star,
    AnyChar,
    Literal(char),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GlobMatcher {
    segments: Vec<PatSegment>,
}

pub fn compile_glob_matcher(pattern: &str) -> Result<GlobMatcher, GlobError> {
    if pattern.is_empty() {
        return Err(GlobError::Empty);
    }
    if pattern.chars().count() > MAX_GLOB_LEN {
        return Err(GlobError::TooLong);
    }
    if pattern.contains('\\') {
        return Err(GlobError::Backslash);
    }
    if pattern.bytes().any(|b| b <= 0x1f || b == 0x7f) {
        return Err(GlobError::ControlChar);
    }

    let mut wildcard_count: usize = 0;
    let chars: Vec<char> = pattern.chars().collect();
    let mut idx = 0;
    while idx < chars.len() {
        if chars[idx] == '*' {
            wildcard_count += 1;
            if idx + 1 < chars.len() && chars[idx + 1] == '*' {
                idx += 2;
            } else {
                idx += 1;
            }
        } else if chars[idx] == '?' {
            wildcard_count += 1;
            idx += 1;
        } else {
            idx += 1;
        }
    }
    if wildcard_count > MAX_GLOB_WILDCARDS {
        return Err(GlobError::TooManyWildcards);
    }

    let mut segments = Vec::new();
    for raw_seg in pattern.split('/') {
        if raw_seg == "**" {
            if !matches!(segments.last(), Some(PatSegment::DoubleStar)) {
                segments.push(PatSegment::DoubleStar);
            }
        } else {
            let mut tokens = Vec::new();
            let seg_chars: Vec<char> = raw_seg.chars().collect();
            let mut i = 0;
            while i < seg_chars.len() {
                match seg_chars[i] {
                    '*' => {
                        if !matches!(tokens.last(), Some(SegToken::Star)) {
                            tokens.push(SegToken::Star);
                        }
                        while i < seg_chars.len() && seg_chars[i] == '*' {
                            i += 1;
                        }
                    }
                    '?' => {
                        tokens.push(SegToken::AnyChar);
                        i += 1;
                    }
                    c => {
                        tokens.push(SegToken::Literal(c));
                        i += 1;
                    }
                }
            }
            segments.push(PatSegment::Segment(tokens));
        }
    }

    Ok(GlobMatcher { segments })
}

fn match_segment_dp(tokens: &[SegToken], text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let p_len = tokens.len();
    let s_len = chars.len();
    let mut prev = vec![false; s_len + 1];
    let mut curr = vec![false; s_len + 1];
    prev[0] = true;

    for token in tokens {
        curr.fill(false);
        match token {
            SegToken::Star => {
                curr[0] = prev[0];
                for j in 1..=s_len {
                    curr[j] = prev[j] || curr[j - 1];
                }
            }
            SegToken::AnyChar => {
                curr[1..=s_len].copy_from_slice(&prev[..s_len]);
            }
            SegToken::Literal(c) => {
                for j in 1..=s_len {
                    curr[j] = prev[j - 1] && chars[j - 1] == *c;
                }
            }
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    let _ = p_len;
    prev[s_len]
}

impl GlobMatcher {
    pub fn is_match(&self, path: &str) -> bool {
        if path.is_empty() || path.contains('\\') || path.bytes().any(|b| b <= 0x1f || b == 0x7f) {
            return false;
        }
        let path_segs: Vec<&str> = path.split('/').collect();
        let n = self.segments.len();
        let m = path_segs.len();
        let mut dp = vec![vec![false; m + 1]; n + 1];
        dp[n][m] = true;

        for i in (0..n).rev() {
            match &self.segments[i] {
                PatSegment::DoubleStar => {
                    dp[i][m] = dp[i + 1][m];
                    for j in (0..m).rev() {
                        dp[i][j] = dp[i + 1][j] || dp[i][j + 1];
                    }
                }
                PatSegment::Segment(tokens) => {
                    for j in (0..m).rev() {
                        if dp[i + 1][j + 1] && match_segment_dp(tokens, path_segs[j]) {
                            dp[i][j] = true;
                        }
                    }
                }
            }
        }
        dp[0][0]
    }
}

pub fn matches_glob(pattern: &str, path: &str) -> GlobMatchResult {
    match compile_glob_matcher(pattern) {
        Ok(matcher) => GlobMatchResult {
            ok: true,
            matched: matcher.is_match(path),
            error: None,
        },
        Err(e) => GlobMatchResult {
            ok: false,
            matched: false,
            error: Some(e.code().to_string()),
        },
    }
}
