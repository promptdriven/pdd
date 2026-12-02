use pdd_core::scenario::{
    criterion_content_id, extract_story_criteria, normalize_line_endings, V1_SCENARIO_SCHEMA,
};
use pdd_infra::path::{is_canonical_repo_path, posix_basename};
use pdd_infra::redact::format_teaching_detail;
use pdd_infra::test_paths::is_candidate_scenario_json_path;
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Debug, Clone, Serialize)]
pub struct StoryProblem {
    path: String,
    line: usize,
    code: String,
    severity: String,
    message: String,
    fix: String,
    excerpt: String,
}

impl StoryProblem {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn severity(&self) -> &str {
        &self.severity
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn fix(&self) -> &str {
        &self.fix
    }

    pub fn excerpt(&self) -> &str {
        &self.excerpt
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct StoryLintResult {
    ok: bool,
    path: String,
    problems: Vec<StoryProblem>,
}

impl StoryLintResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn problems(&self) -> &[StoryProblem] {
        &self.problems
    }
}

pub fn is_lintable_story_path(path: &str) -> bool {
    if !is_canonical_repo_path(path) {
        return false;
    }
    if path.len() < 3 || !path[path.len() - 3..].eq_ignore_ascii_case(".md") {
        return false;
    }
    let parts: Vec<&str> = path.split('/').collect();
    let Some(&base) = parts.last() else {
        return false;
    };
    if base.eq_ignore_ascii_case("plan.md") || base.eq_ignore_ascii_case("readme.md") {
        return false;
    }
    let dirs = &parts[..parts.len() - 1];
    if dirs.contains(&"user_stories") {
        return true;
    }
    dirs.windows(2).any(|w| w[0] == "pdd" && w[1] == "stories")
}

fn trim_excerpt(line: &str) -> String {
    let trimmed = line.trim();
    if trimmed.chars().count() <= 140 {
        trimmed.to_string()
    } else {
        let mut s: String = trimmed.chars().take(139).collect();
        s.push('…');
        s
    }
}

fn blank_html_comments_preserving_newlines(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(open) = rest.find("<!--") {
        out.push_str(&rest[..open]);
        let after_open = &rest[open + 4..];
        if let Some(close) = after_open.find("-->") {
            let comment = &rest[open..open + 4 + close + 3];
            for ch in comment.chars() {
                out.push(if ch == '\n' { ch } else { ' ' });
            }
            rest = &after_open[close + 3..];
        } else {
            out.push_str(&rest[open..]);
            return out;
        }
    }
    out.push_str(rest);
    out
}

fn strip_fences_and_comments_preserving_lines(normalized: &str) -> (String, Option<usize>) {
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static AC_HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re = FENCE_RE.get_or_init(|| Regex::new(r"^\s*(`{3,}|~{3,})(.*)$").expect("re"));
    let ac_re = AC_HEADING_RE.get_or_init(|| {
        Regex::new(r"(?i)^#{2,3}[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*:?[ \t]*$").expect("re")
    });

    let without_comments = blank_html_comments_preserving_newlines(normalized);
    let mut out = Vec::new();
    let mut fence: Option<(char, usize)> = None;
    let mut criteria_heading_line: Option<usize> = None;

    for (idx, line) in without_comments.split('\n').enumerate() {
        if let Some(cap) = fence_re.captures(line) {
            let marker = &cap[1];
            let rest = &cap[2];
            let fch = marker.chars().next().unwrap_or('`');
            let flen = marker.len();
            match fence {
                None => {
                    if !(fch == '`' && rest.contains('`')) {
                        fence = Some((fch, flen));
                        out.push("");
                        continue;
                    }
                }
                Some((cur_ch, cur_len)) => {
                    if fch == cur_ch && flen >= cur_len && rest.trim().is_empty() {
                        fence = None;
                        out.push("");
                        continue;
                    }
                }
            }
        }
        if fence.is_some() {
            out.push("");
            continue;
        }
        if criteria_heading_line.is_none() && ac_re.is_match(line) {
            criteria_heading_line = Some(idx + 1);
        }
        out.push(line);
    }
    (out.join("\n"), criteria_heading_line)
}

pub fn lint_story_with_options(
    text: &str,
    path: &str,
    criteria_hygiene: bool,
    has_paired_scenario: bool,
) -> StoryLintResult {
    let normalized = normalize_line_endings(text);
    let raw_lines: Vec<&str> = normalized.split('\n').collect();
    let (cleaned, criteria_heading_line) = strip_fences_and_comments_preserving_lines(&normalized);
    let mut problems: Vec<StoryProblem> = Vec::new();

    if criteria_hygiene {
        let criteria = extract_story_criteria(Some(&cleaned));
        if criteria.is_empty() {
            let first_idx = raw_lines.iter().position(|r| !r.trim().is_empty());
            let line_no = criteria_heading_line.unwrap_or_else(|| first_idx.map_or(1, |i| i + 1));
            let excerpt = trim_excerpt(
                raw_lines
                    .get(line_no.saturating_sub(1))
                    .copied()
                    .unwrap_or(""),
            );
            if has_paired_scenario {
                let message = if criteria_heading_line.is_none() {
                    "Story paired with a scenario JSON has 0 acceptance criteria. Add \"## Acceptance criteria\" with 1 to 6 concrete, user-observable acceptance items."
                } else {
                    "\"## Acceptance criteria\" lists 0 acceptance items. Add 1 to 6 concrete, user-observable numbered or bulleted acceptance items."
                };
                problems.push(StoryProblem {
                    path: path.to_string(),
                    line: line_no,
                    code: "story-missing-criteria".to_string(),
                    severity: "error".to_string(),
                    message: message.to_string(),
                    fix: format!(
                        "Add 1 to 6 numbered acceptance criteria under \"## Acceptance criteria\" in {path}"
                    ),
                    excerpt,
                });
            } else {
                let message = if criteria_heading_line.is_none() {
                    "Story has 0 acceptance criteria and no paired scenario JSON. Add \"## Acceptance criteria\" with concrete user-observable items if this is a testable Story."
                } else {
                    "\"## Acceptance criteria\" lists 0 acceptance items."
                };
                problems.push(StoryProblem {
                    path: path.to_string(),
                    line: line_no,
                    code: "story-no-criteria".to_string(),
                    severity: "warn".to_string(),
                    message: message.to_string(),
                    fix: format!(
                        "Add numbered acceptance criteria under \"## Acceptance criteria\" in {path}"
                    ),
                    excerpt,
                });
            }
        }
    }

    problems.sort_by_key(|p| p.line);
    let ok = if has_paired_scenario {
        problems.is_empty()
    } else {
        !problems.iter().any(|p| p.severity == "error")
    };
    StoryLintResult {
        ok,
        path: path.to_string(),
        problems,
    }
}

pub fn lint_story(text: &str, path: &str, criteria_hygiene: bool) -> StoryLintResult {
    lint_story_with_options(text, path, criteria_hygiene, true)
}

pub fn format_story_lint(result: &StoryLintResult) -> String {
    if result.ok || result.problems.is_empty() {
        return String::new();
    }
    let mut rows = vec!["Story quality check failed:".to_string()];
    for p in &result.problems {
        rows.push(format!(
            "  {}:{} [{}] {}",
            p.path, p.line, p.code, p.message
        ));
        if !p.excerpt.is_empty() {
            rows.push(format!("    > {}", p.excerpt));
        }
    }
    rows.push(
        "Rewrite the Story in user-observable terms: name who uses the behavior, what they do and what they see; keep implementation details in module prompts or tests."
            .to_string(),
    );
    rows.join("\n")
}

#[derive(Debug, Clone)]
pub struct UnboundCriteriaFinding {
    file_path: String,
    line: usize,
    order: usize,
    code: String,
    category: String,
    default_severity: String,
    detail: String,
}

impl UnboundCriteriaFinding {
    pub fn file_path(&self) -> &str {
        &self.file_path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn order(&self) -> usize {
        self.order
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn category(&self) -> &str {
        &self.category
    }

    pub fn default_severity(&self) -> &str {
        &self.default_severity
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }
}

pub fn is_candidate_scenario_json(rel_path: &str) -> bool {
    is_candidate_scenario_json_path(rel_path, true)
}

fn normalize_criterion_text(text: &str) -> String {
    let mut s = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '\u{2018}' | '\u{2019}' => s.push('\''),
            '\u{201C}' | '\u{201D}' => s.push('"'),
            _ => s.push(ch),
        }
    }
    s.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase()
}

fn find_criterion_lines(story_text: &str, acs_len: usize) -> HashMap<usize, usize> {
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static NUM_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();

    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##\s+(.+)$").expect("re"));
    let num_re = NUM_RE.get_or_init(|| Regex::new(r"^\s*([1-9]\d*)[.)]\s+\S").expect("re"));
    let bullet_re = BULLET_RE.get_or_init(|| Regex::new(r"^ {0,3}[-*+]\s+\S").expect("re"));

    let normalized = normalize_line_endings(story_text);
    let mut result = HashMap::new();
    let mut in_criteria = false;
    let mut ac_idx = 0usize;

    for (i, line) in normalized.split('\n').enumerate() {
        if let Some(cap) = h2_re.captures(line) {
            let h = cap[1].trim().to_ascii_lowercase();
            in_criteria = h == "acceptance criteria" || h == "acceptance";
            continue;
        }
        if !in_criteria {
            continue;
        }
        if let Some(cap) = num_re.captures(line) {
            if let Ok(num) = cap[1].parse::<usize>() {
                if num >= 1 && num <= acs_len {
                    result.entry(num - 1).or_insert(i + 1);
                }
            }
            ac_idx += 1;
        } else if bullet_re.is_match(line) {
            if ac_idx < acs_len {
                result.entry(ac_idx).or_insert(i + 1);
            }
            ac_idx += 1;
        }
    }
    result
}

fn candidate_stems(base_no_ext: &str) -> Vec<String> {
    let mut stems = vec![base_no_ext.to_string()];
    let mut end = base_no_ext.len();
    while let Some(dot) = base_no_ext[..end].rfind('.') {
        if dot == 0 {
            break;
        }
        stems.push(base_no_ext[..dot].to_string());
        end = dot;
    }
    stems
}

fn check_criterion_ref(val: Option<&Value>) -> Option<String> {
    match val? {
        Value::String(s) if !s.trim().is_empty() => Some(s.trim().to_string()),
        Value::Number(n) => n.as_u64().filter(|&v| v >= 1).map(|u| format!("AC{u}")),
        _ => None,
    }
}

pub fn collect_story_unbound_criteria_findings<F>(
    story_paths: &[String],
    scoped_files: &[String],
    mut read_file: F,
    allow_explicit_subset: bool,
) -> Vec<UnboundCriteriaFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    if story_paths.is_empty() || scoped_files.is_empty() {
        return Vec::new();
    }

    let json_candidates: Vec<String> = scoped_files
        .iter()
        .filter(|p| is_candidate_scenario_json(p))
        .cloned()
        .collect();
    if json_candidates.is_empty() {
        return Vec::new();
    }

    let mut doc_cache: HashMap<String, Option<Value>> = HashMap::new();
    let mut by_stem: HashMap<String, Vec<String>> = HashMap::new();
    let mut by_explicit_story: HashMap<String, Vec<String>> = HashMap::new();
    for jp in &json_candidates {
        let raw_base = posix_basename(jp);
        let base_no_ext = if raw_base.len() >= 5
            && raw_base[raw_base.len() - 5..].eq_ignore_ascii_case(".json")
        {
            &raw_base[..raw_base.len() - 5]
        } else {
            raw_base
        };
        for stem in candidate_stems(base_no_ext) {
            by_stem.entry(stem).or_default().push(jp.clone());
        }
        let parsed = read_file(jp).and_then(|raw| {
            let v: Value = serde_json::from_str(&raw).ok()?;
            v.is_object().then_some(v)
        });
        doc_cache.insert(jp.clone(), parsed.clone());
        if let Some(doc) = parsed {
            let is_native_cases = doc.get("cases").is_some_and(Value::is_array)
                || doc
                    .get("schema_version")
                    .and_then(Value::as_str)
                    .is_some_and(|s| s.starts_with("pdd.native-cases."));
            if !is_native_cases && doc.get("steps").is_some_and(Value::is_array) {
                if let Some(sp) = doc
                    .get("story_path")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    let clean = sp.strip_prefix("./").unwrap_or(sp).to_string();
                    by_explicit_story.entry(clean).or_default().push(jp.clone());
                }
            }
        }
    }

    let mut findings = Vec::new();
    for story_path in story_paths {
        let Some(story_text) = read_file(story_path) else {
            continue;
        };
        let acs = extract_story_criteria(Some(&story_text));
        if acs.is_empty() {
            continue;
        }

        let story_base = posix_basename(story_path);
        let stem = if story_base.len() >= 3
            && story_base[story_base.len() - 3..].eq_ignore_ascii_case(".md")
        {
            &story_base[..story_base.len() - 3]
        } else {
            story_base
        };
        let mut matched_candidates: BTreeSet<String> = BTreeSet::new();
        if let Some(list) = by_stem.get(stem) {
            matched_candidates.extend(list.iter().cloned());
        }
        if let Some(list) = by_explicit_story.get(story_path) {
            matched_candidates.extend(list.iter().cloned());
        }
        if matched_candidates.is_empty() {
            continue;
        }

        let mut matched_files: Vec<String> = Vec::new();
        let mut covered_ids: HashSet<String> = HashSet::new();
        let mut covered_ids_lower: HashSet<String> = HashSet::new();
        let mut covered_texts: HashSet<String> = HashSet::new();
        let mut has_single_implicit_check = false;
        let mut has_bound_or_checked_scenario = false;
        let mut all_explicit_v1_subsets = true;
        let mut declared_criteria_ids: HashSet<String> = HashSet::new();

        for jp in matched_candidates {
            let Some(doc) = doc_cache.get(&jp).and_then(|v| v.as_ref()) else {
                continue;
            };
            let is_native_cases = doc.get("cases").is_some_and(Value::is_array)
                || doc
                    .get("schema_version")
                    .and_then(Value::as_str)
                    .is_some_and(|s| s.starts_with("pdd.native-cases."));
            if is_native_cases {
                continue;
            }
            let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
                continue;
            };
            let explicit_story = doc
                .get("story_path")
                .and_then(Value::as_str)
                .map(|s| s.trim().strip_prefix("./").unwrap_or(s.trim()))
                .unwrap_or("");
            if !explicit_story.is_empty() && explicit_story != story_path {
                continue;
            }
            matched_files.push(jp.clone());

            let criteria_arr = doc.get("criteria").and_then(Value::as_array);
            let is_v1_explicit = doc.get("schema_version").and_then(Value::as_str)
                == Some(V1_SCENARIO_SCHEMA)
                && criteria_arr.is_some_and(|arr| !arr.is_empty());
            if !is_v1_explicit {
                all_explicit_v1_subsets = false;
            }

            let mut criteria_text_by_id: HashMap<String, String> = HashMap::new();
            let mut declared_this_doc: Vec<String> = Vec::new();
            if let Some(arr) = criteria_arr {
                for (c_idx, item) in arr.iter().enumerate() {
                    if let Some(obj) = item.as_object() {
                        if let Some(id) = obj
                            .get("id")
                            .and_then(Value::as_str)
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                        {
                            declared_this_doc.push(id.to_string());
                            if let Some(txt) = obj
                                .get("text")
                                .and_then(Value::as_str)
                                .filter(|s| !s.trim().is_empty())
                            {
                                criteria_text_by_id
                                    .insert(id.to_string(), normalize_criterion_text(txt));
                            }
                        }
                    } else if let Some(n) = item.as_u64().filter(|&v| v >= 1) {
                        declared_this_doc.push(format!("AC{n}"));
                    } else if let Some(s) = item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                        let id = format!("AC{}", c_idx + 1);
                        declared_this_doc.push(id.clone());
                        criteria_text_by_id.insert(id, normalize_criterion_text(s));
                    }
                }
            }
            if is_v1_explicit {
                for id in &declared_this_doc {
                    declared_criteria_ids.insert(id.clone());
                }
            }

            let mut doc_explicit_refs = 0usize;
            let mut record_ref = |cid: String| {
                doc_explicit_refs += 1;
                covered_ids_lower.insert(cid.to_ascii_lowercase());
                if let Some(norm_t) = criteria_text_by_id.get(&cid) {
                    covered_texts.insert(norm_t.clone());
                }
                covered_ids.insert(cid);
            };

            for step in steps {
                let Some(checks) = step.get("checks") else {
                    continue;
                };
                if let Some(arr) = checks.as_array() {
                    for chk in arr {
                        if let Some(tuple) = chk.as_array() {
                            if let Some(cid) = check_criterion_ref(tuple.first()) {
                                record_ref(cid);
                            } else if !tuple.is_empty() {
                                has_single_implicit_check = true;
                            }
                        } else if let Some(cobj) = chk.as_object() {
                            if let Some(cid) = check_criterion_ref(
                                cobj.get("criterion_id").or_else(|| cobj.get("criterion")),
                            ) {
                                record_ref(cid);
                            } else {
                                has_single_implicit_check = true;
                            }
                        }
                    }
                } else if let Some(cobj) = checks.as_object() {
                    for (k, v) in cobj {
                        if !v.as_array().is_some_and(Vec::is_empty) {
                            let cid = if k.chars().all(|c| c.is_ascii_digit()) {
                                format!("AC{k}")
                            } else {
                                k.clone()
                            };
                            record_ref(cid);
                        }
                    }
                }
            }
            if doc_explicit_refs > 0 || !declared_this_doc.is_empty() {
                has_bound_or_checked_scenario = true;
            }
        }

        if matched_files.is_empty() {
            continue;
        }
        if acs.len() == 1 && has_single_implicit_check && !has_bound_or_checked_scenario {
            continue;
        }
        if allow_explicit_subset
            && all_explicit_v1_subsets
            && !declared_criteria_ids.is_empty()
            && declared_criteria_ids.iter().all(|cid| {
                covered_ids.contains(cid) || covered_ids_lower.contains(&cid.to_ascii_lowercase())
            })
        {
            continue;
        }

        let line_map = find_criterion_lines(&story_text, acs.len());
        let scenario_list = matched_files.join(", ");
        let mut missing: Vec<(usize, usize)> = Vec::new();
        for (idx, ac_text) in acs.iter().enumerate() {
            let ac_num = idx + 1;
            let content_id = criterion_content_id(ac_text, story_path);
            let ac_label = format!("AC{ac_num}");
            let ac_dash = format!("AC-{ac_num}");
            let alt_label = format!("C{ac_num}");
            let num_str = ac_num.to_string();
            let ac_tag_lower = ac_label.to_ascii_lowercase();
            let ac_dash_lower = ac_dash.to_ascii_lowercase();
            let norm_ac = normalize_criterion_text(ac_text);
            let covered = covered_ids.contains(&content_id)
                || covered_ids_lower.contains(&content_id.to_ascii_lowercase())
                || covered_ids.contains(&ac_label)
                || covered_ids_lower.contains(&ac_tag_lower)
                || covered_ids.contains(&ac_dash)
                || covered_ids_lower.contains(&ac_dash_lower)
                || covered_ids.contains(&alt_label)
                || covered_ids_lower.contains(&alt_label.to_ascii_lowercase())
                || covered_ids_lower.contains(&num_str)
                || covered_ids_lower.iter().any(|id| {
                    id.starts_with(&format!("{num_str}:"))
                        || id.starts_with(&format!("{ac_tag_lower}:"))
                        || id.starts_with(&format!("{ac_dash_lower}:"))
                })
                || covered_texts.contains(&norm_ac);
            if !covered {
                let line = line_map.get(&idx).copied().unwrap_or(1);
                missing.push((ac_num, line));
            }
        }
        if !missing.is_empty() {
            let missing_label = missing
                .iter()
                .map(|(n, _)| format!("#{n}"))
                .collect::<Vec<_>>()
                .join(", ");
            let noun = if missing.len() == 1 {
                "criterion"
            } else {
                "criteria"
            };
            let first_scenario = matched_files.first().map(String::as_str).unwrap_or("");
            let detail = format_teaching_detail(
                &format!(
                    "Story \"{story_path}\" has {} acceptance {noun} ({missing_label}) with 0 checks in {scenario_list}",
                    missing.len()
                ),
                &format!("Add runtime check(s) covering AC {missing_label} in {first_scenario}"),
                "pdd lint",
            );
            findings.push(UnboundCriteriaFinding {
                file_path: story_path.clone(),
                line: missing[0].1,
                order: 11,
                code: "story-unbound-criteria".to_string(),
                category: "Story coverage".to_string(),
                default_severity: "warn".to_string(),
                detail,
            });
        }
    }

    findings
}
