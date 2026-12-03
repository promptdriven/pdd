//! Numeric mismatch advisory warnings matching `runtime-preflight.mjs::numberWarnings`.
//! Flags check expectations whose numeric literal differs slightly (<= 10%) from a number
//! in the paired Story criterion, unless scoped out by `pdd-numeric-reviews.json`.

use pdd_infra::fs_safe::read_safe_utf8;
use regex::Regex;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const REVIEW_FILE: &str = "pdd-numeric-reviews.json";
const MAX_REVIEW_BYTES: usize = 16 * 1024;
const MAX_REVIEWS: usize = 100;

#[derive(Debug, Clone)]
pub(crate) struct NumericReview {
    test_path: String,
    test_sha256: String,
    step_id: String,
    criterion_id: String,
    target: String,
    path: String,
    value: f64,
}

#[derive(Debug, Clone)]
struct FoundNumber {
    index: usize,
    end: usize,
    text: String,
    value: f64,
}

fn number_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\d+(?:,\d{3})*(?:\.\d+)?").expect("valid regex"))
}

fn word_before_dash_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"[\w.]-$").expect("valid regex"))
}

fn camel_split_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"([a-z])([A-Z])").expect("valid regex"))
}

fn after_unit_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^\s*([A-Za-z]+)").expect("valid regex"))
}

fn before_subject_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)([a-z]+)(?:\s+(?:is|of|equals|at|the|fixed))*\s*$").expect("valid regex")
    })
}

fn aggregate_phrase_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:combined|cumulative|total|aggregate|sum|across)\b")
            .expect("valid regex")
    })
}

fn across_members_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?is)\bacross\b([\s\S]*)").expect("valid regex"))
}

fn sha64_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^[a-f0-9]{64}$").expect("valid regex"))
}

fn numbers_in(text: &str) -> Vec<FoundNumber> {
    let mut out = Vec::new();
    for m in number_re().find_iter(text) {
        let before = &text[..m.start()];
        let negative = before.ends_with('-') && !word_before_dash_re().is_match(before);
        let cleaned = m.as_str().replace(',', "");
        let Ok(mut val) = cleaned.parse::<f64>() else {
            continue;
        };
        if negative {
            val = -val;
        }
        let disp = if negative {
            format!("-{}", m.as_str())
        } else {
            m.as_str().to_string()
        };
        out.push(FoundNumber {
            index: m.start(),
            end: m.end(),
            text: disp,
            value: val,
        });
    }
    out
}

fn quantity_words(text: &str) -> Vec<String> {
    let spaced = camel_split_re().replace_all(text, "$1 $2");
    spaced
        .to_ascii_lowercase()
        .split(|c: char| !c.is_ascii_alphabetic())
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect()
}

fn named_quantity(text: &str) -> Option<&'static str> {
    let mut names: BTreeSet<&'static str> = BTreeSet::new();
    for word in quantity_words(text) {
        if matches!(word.as_str(), "score" | "scores" | "point" | "points") {
            names.insert("score");
        } else if matches!(word.as_str(), "move" | "moves" | "turn" | "turns") {
            names.insert("moves");
        } else if matches!(word.as_str(), "seed" | "seeds") {
            names.insert("seed");
        }
    }
    if names.len() == 1 {
        names.into_iter().next()
    } else {
        None
    }
}

fn number_quantity(text: &str, num: &FoundNumber) -> Option<&'static str> {
    if let Some(caps) = after_unit_re().captures(&text[num.end..]) {
        if let Some(q) = named_quantity(&caps[1]) {
            return Some(q);
        }
    }
    if let Some(caps) = before_subject_re().captures(&text[..num.index]) {
        return named_quantity(&caps[1]);
    }
    None
}

fn is_aggregate_word(word: &str) -> bool {
    matches!(
        word,
        "total" | "combined" | "cumulative" | "aggregate" | "sum" | "cap" | "limit" | "budget"
    )
}

fn parse_valid_review(row: &Value) -> Option<NumericReview> {
    let obj = row.as_object()?;
    if obj.len() != 8 {
        return None;
    }
    let test_path = obj.get("test_path")?.as_str()?;
    let test_sha256 = obj.get("test_sha256")?.as_str()?;
    let step_id = obj.get("step_id")?.as_str()?;
    let criterion_id = obj.get("criterion_id")?.as_str()?;
    let target = obj.get("target")?.as_str()?;
    let path = obj.get("path")?.as_str()?;
    let reason = obj.get("reason")?.as_str()?;
    let value = obj.get("value")?.as_f64()?;
    if !value.is_finite() {
        return None;
    }
    if !test_path.ends_with(".json")
        || test_path.starts_with('/')
        || test_path.split('/').any(|s| s == "..")
        || !sha64_re().is_match(test_sha256)
        || step_id.trim().is_empty()
        || criterion_id.trim().is_empty()
        || !matches!(target, "result" | "error")
        || !(path.is_empty() || path.starts_with('/'))
        || reason.trim().is_empty()
        || reason.len() > 1000
        || reason.contains('\r')
        || reason.contains('\n')
    {
        return None;
    }
    Some(NumericReview {
        test_path: test_path.to_string(),
        test_sha256: test_sha256.to_ascii_lowercase(),
        step_id: step_id.to_string(),
        criterion_id: criterion_id.to_string(),
        target: target.to_string(),
        path: path.to_string(),
        value,
    })
}

pub(crate) fn load_numeric_reviews(
    root: &Path,
    visible: &HashSet<String>,
    warnings: &mut Vec<String>,
) -> Vec<NumericReview> {
    let full = root.join(REVIEW_FILE);
    let Ok(meta) = std::fs::symlink_metadata(&full) else {
        return Vec::new();
    };
    let ignore_msg = format!(
        "Warning: {REVIEW_FILE} is invalid, unreadable or not a Git-visible regular file; its numeric reviews are ignored."
    );
    if !visible.contains(REVIEW_FILE)
        || !meta.is_file()
        || meta.file_type().is_symlink()
        || meta.len() as usize > MAX_REVIEW_BYTES
    {
        warnings.push(ignore_msg);
        return Vec::new();
    }
    let Some(raw) = read_safe_utf8(root, REVIEW_FILE, MAX_REVIEW_BYTES) else {
        warnings.push(ignore_msg);
        return Vec::new();
    };
    let Ok(data) = serde_json::from_str::<Value>(&raw) else {
        warnings.push(ignore_msg);
        return Vec::new();
    };
    let Some(obj) = data.as_object() else {
        warnings.push(ignore_msg);
        return Vec::new();
    };
    if obj.len() != 2
        || obj.get("schema_version").and_then(Value::as_str) != Some("pdd.numeric-reviews.v1")
    {
        warnings.push(ignore_msg);
        return Vec::new();
    }
    let Some(arr) = obj.get("reviews").and_then(Value::as_array) else {
        warnings.push(ignore_msg);
        return Vec::new();
    };
    if arr.len() > MAX_REVIEWS {
        warnings.push(ignore_msg);
        return Vec::new();
    }
    let mut parsed = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(rev) = parse_valid_review(item) else {
            warnings.push(ignore_msg);
            return Vec::new();
        };
        parsed.push(rev);
    }
    parsed
}

fn format_js_number(val: f64) -> String {
    if val.fract() == 0.0 && val.abs() < 1e15 {
        format!("{}", val as i64)
    } else {
        val.to_string()
    }
}

pub(crate) fn compute_number_warnings(
    doc: &Value,
    test_path: &str,
    raw_test_text: Option<&str>,
    reviews: &[NumericReview],
) -> Vec<String> {
    let Some(obj) = doc.as_object() else {
        return Vec::new();
    };
    let test_sha = raw_test_text
        .map(|raw| {
            let mut h = Sha256::new();
            h.update(raw.as_bytes());
            hex::encode(h.finalize())
        })
        .unwrap_or_default();

    let mut texts: HashMap<&str, &str> = HashMap::new();
    if let Some(criteria) = obj.get("criteria").and_then(Value::as_array) {
        for item in criteria {
            if let Some(co) = item.as_object() {
                if let (Some(id), Some(txt)) = (
                    co.get("id").and_then(Value::as_str),
                    co.get("text").and_then(Value::as_str),
                ) {
                    texts.insert(id, txt);
                }
            }
        }
    }

    let steps = obj
        .get("steps")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let mut all_checks: Vec<(usize, usize, &serde_json::Map<String, Value>)> = Vec::new();
    for (si, step) in steps.iter().enumerate() {
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for (ci, chk) in checks.iter().enumerate() {
                if let Some(co) = chk.as_object() {
                    all_checks.push((si, ci, co));
                }
            }
        }
    }

    let story_label = obj
        .get("story_path")
        .and_then(Value::as_str)
        .unwrap_or("criterion text");

    let mut seen = BTreeSet::new();
    let mut out = Vec::new();

    for (step_idx, step) in steps.iter().enumerate() {
        let step_id = step.get("step_id").and_then(Value::as_str).unwrap_or("");
        let Some(checks) = step.get("checks").and_then(Value::as_array) else {
            continue;
        };
        for (check_idx, check_val) in checks.iter().enumerate() {
            let Some(check) = check_val.as_object() else {
                continue;
            };
            let Some(cid) = check.get("criterion_id").and_then(Value::as_str) else {
                continue;
            };
            let Some(&text) = texts.get(cid) else {
                continue;
            };
            let Some(target) = check.get("target").and_then(Value::as_str) else {
                continue;
            };
            if !matches!(target, "result" | "error") {
                continue;
            }
            let op = check.get("op").and_then(Value::as_str).unwrap_or("");
            let values: Vec<f64> = if op == "one_of" {
                check
                    .get("value")
                    .and_then(Value::as_array)
                    .map(|arr| arr.iter().filter_map(Value::as_f64).collect())
                    .unwrap_or_default()
            } else if op == "equals" {
                check
                    .get("value")
                    .and_then(Value::as_f64)
                    .into_iter()
                    .collect()
            } else {
                Vec::new()
            };
            if values.is_empty() {
                continue;
            }

            let path_str = check.get("path").and_then(Value::as_str).unwrap_or("");
            let all_numbers = numbers_in(text);
            let quantity = named_quantity(path_str);
            let associated: Vec<(FoundNumber, Option<&'static str>)> = all_numbers
                .into_iter()
                .map(|n| {
                    let q = number_quantity(text, &n);
                    (n, q)
                })
                .collect();
            let matching: Vec<&FoundNumber> = associated
                .iter()
                .filter(|(_, q)| quantity.is_some() && *q == quantity)
                .map(|(n, _)| n)
                .collect();
            let found: Vec<&FoundNumber> = if quantity.is_some() && !matching.is_empty() {
                matching.clone()
            } else if quantity.is_some()
                && !associated.is_empty()
                && associated.iter().all(|(_, q)| q.is_some())
            {
                Vec::new()
            } else {
                associated.iter().map(|(n, _)| n).collect()
            };
            if found.is_empty() {
                continue;
            }

            let leaf = path_str.rsplit('/').next().unwrap_or("");
            let same_quantity = quantity_words(leaf).iter().any(|w| is_aggregate_word(w))
                && quantity_words(text).iter().any(|w| is_aggregate_word(w));
            let members = across_members_re()
                .captures(text)
                .and_then(|c| c.get(1))
                .map(|m| m.as_str())
                .unwrap_or("");
            let member_words = quantity_words(members);
            let named_component = !same_quantity
                && aggregate_phrase_re().is_match(text)
                && quantity_words(path_str)
                    .iter()
                    .any(|w| w.len() > 2 && member_words.contains(w));

            for value in values {
                if found.iter().any(|n| (n.value - value).abs() == 0.0) {
                    continue;
                }
                let mut closest = found[0];
                for &cand in &found[1..] {
                    if (cand.value - value).abs() < (closest.value - value).abs() {
                        closest = cand;
                    }
                }
                let scale = closest.value.abs().max(value.abs());
                if (closest.value - value).abs() > 0.1 * scale {
                    continue;
                }
                let companion = all_checks.iter().any(|(psi, pci, peer)| {
                    !(*psi == step_idx && *pci == check_idx)
                        && peer.get("criterion_id").and_then(Value::as_str) == Some(cid)
                        && peer.get("target").and_then(Value::as_str) == Some(target)
                        && peer.get("path").and_then(Value::as_str) != Some(path_str)
                        && peer.get("op").and_then(Value::as_str) == Some("equals")
                        && peer
                            .get("value")
                            .and_then(Value::as_f64)
                            .is_some_and(|pv| (pv - closest.value).abs() == 0.0)
                });
                if named_component || (!same_quantity && matching.is_empty() && companion) {
                    continue;
                }
                if reviews.iter().any(|r| {
                    r.test_path == test_path
                        && r.test_sha256 == test_sha
                        && r.step_id == step_id
                        && r.criterion_id == cid
                        && r.target == target
                        && r.path == path_str
                        && (r.value - value).abs() == 0.0
                }) {
                    continue;
                }
                let location = format!(
                    "{test_path} steps[{step_idx}].checks[{check_idx}] ({target} {path_str})"
                );
                let msg = format!(
                    "Warning: possible numeric mismatch at {location}: expected {}; {story_label} {cid} contains {}. These may be different quantities. Confirm against the Story and prompt; retain a correct expected value. Record a scoped rationale in {REVIEW_FILE} if needed (see the pdd skill reference stories.md, or run pdd help prompting).",
                    format_js_number(value),
                    closest.text
                );
                if seen.insert(msg.clone()) {
                    out.push(msg);
                }
            }
        }
    }
    out
}
