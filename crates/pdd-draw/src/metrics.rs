// Prompt: prompts/cli/prompt-draw.prompt.md

//! Font-free conservative text metrics and word wrapping matching `render_prompt_svg_v52.py` §3.

pub const SANS: &str = "-apple-system,BlinkMacSystemFont,'Segoe UI',Helvetica,Arial,sans-serif";
pub const MONO: &str = "ui-monospace,SFMono-Regular,Menlo,Monaco,Consolas,monospace";

#[derive(Debug, Clone, PartialEq)]
pub struct TextStyle {
    pub size: f64,
    pub mono: bool,
    pub bold: bool,
    pub fill: String,
}

impl TextStyle {
    pub fn new(size: f64, mono: bool, bold: bool, fill: impl Into<String>) -> Self {
        Self {
            size,
            mono,
            bold,
            fill: fill.into(),
        }
    }
}

fn char_width_units(c: char) -> f64 {
    match c {
        ' ' | '!' | ',' | '.' | ':' | ';' | '/' | '[' | ']' | '\\' | 'I' | 'f' => 278.0,
        'i' | 'j' | 'l' => 222.0,
        '\'' => 191.0,
        '|' => 260.0,
        't' => 340.0,
        'r' | '(' | ')' | '-' | '`' | '{' | '}' => 334.0,
        '"' => 355.0,
        '*' => 389.0,
        '^' => 469.0,
        'J' | 'c' | 'k' | 's' | 'v' | 'x' | 'y' | 'z' => 500.0,
        'a' | 'b' | 'd' | 'e' | 'g' | 'h' | 'n' | 'o' | 'p' | 'q' | 'u' | '#' | '$' | '?' | '_'
        | 'L' | '–' => 556.0,
        '0'..='9' => 610.0,
        '+' | '<' | '=' | '>' | '~' => 584.0,
        'F' | 'T' | 'Z' => 611.0,
        'A' | 'B' | 'E' | 'K' | 'P' | 'S' | 'V' | 'X' | 'Y' | '&' => 667.0,
        'C' | 'D' | 'H' | 'N' | 'R' | 'U' | 'w' => 722.0,
        'G' | 'O' | 'Q' => 778.0,
        'M' | 'm' => 833.0,
        '%' => 889.0,
        'W' => 944.0,
        '@' => 1015.0,
        '·' => 300.0,
        _ => 620.0,
    }
}

fn is_wide_glyph(c: char) -> bool {
    matches!(
        c,
        '→' | '←' | '↳' | '—' | '…' | '≤' | '≥' | '≠' | '×' | '±' | '•'
    )
}

fn is_east_asian_wide_or_full(cp: u32) -> bool {
    cp > 0x2E7F
        || matches!(
            cp,
            0x1100..=0x115F
                | 0x231A..=0x231B
                | 0x2329..=0x232A
                | 0x23E9..=0x23EC
                | 0x23F0
                | 0x23F3
                | 0x25FD..=0x25FE
                | 0x2614..=0x2615
                | 0x2648..=0x2653
                | 0x267F
                | 0x2693
                | 0x26A1
                | 0x26AA..=0x26AB
                | 0x26BD..=0x26BE
                | 0x26C4..=0x26C5
                | 0x26CE
                | 0x26D4
                | 0x26EA
                | 0x26F2..=0x26F3
                | 0x26F5
                | 0x26FA
                | 0x26FD
                | 0x2705
                | 0x270A..=0x270B
                | 0x2728
                | 0x274C
                | 0x274E
                | 0x2753..=0x2755
                | 0x2757
                | 0x2795..=0x2797
                | 0x27B0
                | 0x27BF
                | 0x2B1B..=0x2B1C
                | 0x2B50
                | 0x2B55
        )
}

/// Width of one character in em. Safe for SF Mono, Menlo, Consolas, DejaVu Sans Mono and faux bold.
pub fn em(c: char, mono: bool, bold: bool) -> f64 {
    if is_wide_glyph(c) {
        return 1.0;
    }
    let cp = c as u32;
    if is_east_asian_wide_or_full(cp) {
        return if cp >= 0x1F000 { 1.3 } else { 1.0 };
    }
    if mono {
        return if bold { 0.66 } else { 0.64 };
    }
    char_width_units(c) / 1000.0 * if bold { 1.20 } else { 1.12 }
}

/// Estimated rendered width in px (intentionally slightly wide for cross-OS safety).
pub fn tw(s: &str, size: f64, mono: bool, bold: bool, spacing: f64) -> f64 {
    let mut sum = 0.0;
    let mut count = 0usize;
    for c in s.chars() {
        sum += em(c, mono, bold);
        count += 1;
    }
    sum * size + spacing * (count as f64)
}

pub fn stw(s: &str, st: &TextStyle) -> f64 {
    tw(s, st.size, st.mono, st.bold, 0.0)
}

pub fn caps_w(s: &str) -> f64 {
    tw(&s.to_uppercase(), 10.5, false, true, 1.1)
}

const SOFT: &[char] = &['/', '_', '-', '.', ',', '?', '&'];
const VERBS: &[&str] = &[
    "GET", "POST", "PUT", "PATCH", "DELETE", "HEAD", "OPTIONS", "WS",
];

fn cut_chars(word: &[char], room: f64, size: f64, soft: bool, mono: bool, bold: bool) -> usize {
    if word.len() <= 2 {
        return if soft { 0 } else { 1.min(word.len()) };
    }
    for k in (2..word.len()).rev() {
        let soft_ok =
            !soft || (SOFT.contains(&word[k - 1]) && word[..k].iter().any(|c| c.is_alphanumeric()));
        if soft_ok {
            let prefix: String = word[..k].iter().collect();
            if tw(&prefix, size, mono, bold, 0.0) <= room {
                return k;
            }
        }
    }
    if soft {
        0
    } else {
        1
    }
}

/// Word-wrap with no line limit. Nothing is cut. A word wider than the box breaks after
/// `/ _ - . , ? &` when it can, in the middle only when it must. `POST` stays with the start of its path.
pub fn wrap(s: &str, maxw: f64, size: f64, mono: bool, bold: bool) -> Vec<String> {
    let mut lines: Vec<String> = Vec::new();
    let mut cur = String::new();
    for raw_word in s.split_whitespace() {
        let mut word = raw_word.to_string();
        loop {
            let trial = if cur.is_empty() {
                word.clone()
            } else {
                format!("{cur} {word}")
            };
            if tw(&trial, size, mono, bold, 0.0) <= maxw {
                cur = trial;
                break;
            }
            let fits = tw(&word, size, mono, bold, 0.0) <= maxw;
            if !cur.is_empty() && (!fits || VERBS.contains(&cur.as_str())) {
                let wchars: Vec<char> = word.chars().collect();
                let room = maxw - tw(&format!("{cur} "), size, mono, bold, 0.0);
                let k = cut_chars(&wchars, room, size, true, mono, bold);
                if k > 0 {
                    let head: String = wchars[..k].iter().collect();
                    let tail: String = wchars[k..].iter().collect();
                    lines.push(format!("{cur} {head}"));
                    cur.clear();
                    word = tail;
                    continue;
                }
            }
            if !cur.is_empty() {
                lines.push(cur);
                cur = String::new();
            }
            if fits {
                continue;
            }
            let wchars: Vec<char> = word.chars().collect();
            let k = {
                let s_k = cut_chars(&wchars, maxw, size, true, mono, bold);
                if s_k > 0 {
                    s_k
                } else {
                    cut_chars(&wchars, maxw, size, false, mono, bold)
                }
            };
            let head: String = wchars[..k].iter().collect();
            let tail: String = wchars[k..].iter().collect();
            lines.push(head);
            word = tail;
        }
    }
    if !cur.is_empty() {
        lines.push(cur);
    }
    if lines.len() > 1 && lines.last().unwrap().chars().count() <= 3 {
        let prev_idx = lines.len() - 2;
        if let Some((head, last)) = lines[prev_idx].rsplit_once(' ') {
            let merged = format!("{last} {}", lines[prev_idx + 1]);
            if tw(&merged, size, mono, bold, 0.0) <= maxw {
                let head_owned = head.to_string();
                lines[prev_idx] = head_owned;
                lines[prev_idx + 1] = merged;
            }
        }
    }
    if lines.is_empty() {
        lines.push(String::new());
    }
    lines
}

#[derive(Debug, Clone)]
pub struct StyledRun {
    pub x: f64,
    pub text: String,
    pub style: TextStyle,
}

/// Place styled words on lines. Returns lines of runs `[x, text, style]`. Nothing is cut.
pub fn flow_tokens(tokens: &[(String, TextStyle)], maxw: f64) -> Vec<Vec<StyledRun>> {
    let mut lines: Vec<Vec<StyledRun>> = Vec::new();
    let mut cur: Vec<StyledRun> = Vec::new();
    for (word, st) in tokens {
        let pieces = wrap(word, maxw, st.size, st.mono, st.bold);
        for (pi, piece) in pieces.into_iter().enumerate() {
            if !cur.is_empty() && pi == 0 {
                let last_same = cur.last().unwrap().style == *st;
                if last_same {
                    let last = cur.last().unwrap();
                    let trial = format!("{} {piece}", last.text);
                    if last.x + stw(&trial, st) <= maxw {
                        cur.last_mut().unwrap().text = trial;
                        continue;
                    }
                } else {
                    let last = cur.last().unwrap();
                    let x = last.x + stw(&last.text, &last.style) + stw(" ", st) + 0.5;
                    if x + stw(&piece, st) <= maxw {
                        cur.push(StyledRun {
                            x,
                            text: piece,
                            style: st.clone(),
                        });
                        continue;
                    }
                }
            }
            if !cur.is_empty() {
                lines.push(cur);
            }
            cur = vec![StyledRun {
                x: 0.0,
                text: piece,
                style: st.clone(),
            }];
        }
    }
    if !cur.is_empty() {
        lines.push(cur);
    }
    lines
}
