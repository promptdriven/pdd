// Prompt: prompts/pdd-core/discovery.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::core::paths::{canonical_repo_path_checked, resolve_relative_repo_path};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoryInfo {
    pub path: String,
    pub title: Option<String>,
    pub has_acceptance: bool,
    pub criteria: Vec<StoryCriterion>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoryCriterion {
    pub index: usize,
    pub line: usize,
    pub text: String,
    pub content_id: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestPair {
    pub path: String,
    pub files: Vec<String>,
    pub story: String,
    pub story_path: String,
    pub story_paths: Vec<String>,
    pub problem: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UntestedInfo {
    pub story: String,
    pub story_path: String,
    pub line: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OrphanInfo {
    pub path: String,
    pub line: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MatchTestsResult {
    pub prompts: Vec<String>,
    pub stories: Vec<StoryInfo>,
    pub tests: Vec<TestPair>,
    pub untested: Vec<UntestedInfo>,
    pub orphans: Vec<OrphanInfo>,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DependencyLink {
    pub line: usize,
    pub raw_target: String,
    pub resolved_path: Option<String>,
    pub exists: bool,
    pub is_prompt: bool,
    #[serde(default)]
    pub in_dependencies: bool,
    #[serde(default)]
    pub in_caller_navigation: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PromptMetadata {
    pub path: String,
    pub has_title: bool,
    pub has_dependencies_heading: bool,
    pub frontmatter_error: Option<(usize, String)>,
    pub native_only: bool,
    pub native_only_reason: Option<String>,
    pub ports: Vec<String>,
    pub has_interface: bool,
    pub interface_blocks: usize,
    pub interface_error: Option<String>,
    pub interface_calls: Vec<String>,
    pub declared_resources: Vec<String>,
    pub dependencies: Vec<DependencyLink>,
    #[serde(default)]
    pub all_links: Vec<DependencyLink>,
    pub prose_lines: usize,
}

pub fn sha256_hex(input: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(input);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

pub fn normalize_text(raw: &str) -> String {
    let stripped = raw.strip_prefix('\u{feff}').unwrap_or(raw);
    stripped.replace("\r\n", "\n").replace('\r', "\n")
}

pub fn strip_html_comments_preserving_lines(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"<!--") {
            let mut j = i + 4;
            while j < bytes.len() && !bytes[j..].starts_with(b"-->") {
                j += 1;
            }
            let end = if j < bytes.len() { j + 3 } else { bytes.len() };
            for &b in &bytes[i..end] {
                if b == b'\n' {
                    out.push('\n');
                } else {
                    out.push(' ');
                }
            }
            i = end;
        } else {
            let ch = text[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FenceState {
    pub ch: char,
    pub len: usize,
}

pub fn detect_fence_open(line: &str) -> Option<(FenceState, &str)> {
    let leading = line.bytes().take_while(|&b| b == b' ').count();
    if leading > 3 {
        return None;
    }
    let rest = &line[leading..];
    let first = rest.chars().next()?;
    if first != '`' && first != '~' {
        return None;
    }
    let len = rest.chars().take_while(|&c| c == first).count();
    if len < 3 {
        return None;
    }
    let info = &rest[len..];
    if first == '`' && info.contains('`') {
        return None;
    }
    Some((FenceState { ch: first, len }, info.trim()))
}

pub fn is_fence_close(line: &str, open: FenceState) -> bool {
    let leading = line.bytes().take_while(|&b| b == b' ').count();
    if leading > 3 {
        return false;
    }
    let rest = &line[leading..];
    let len = rest.chars().take_while(|&c| c == open.ch).count();
    if len < open.len {
        return false;
    }
    rest[len..].chars().all(|c| matches!(c, ' ' | '\t'))
}

pub fn is_fixture_project_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.starts_with("fixtures/") || lower.contains("/fixtures/")
}

pub fn is_story_path(path: &str) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if !lower.ends_with(".md") {
        return false;
    }
    let segs: Vec<&str> = lower.split('/').collect();
    if segs.len() < 2 {
        return false;
    }
    let has_user_stories_dir = segs[..segs.len() - 1].contains(&"user_stories");
    if !has_user_stories_dir {
        return false;
    }
    let base = segs[segs.len() - 1];
    base != "plan.md" && base != "readme.md"
}

pub fn is_candidate_scenario_json_path(path: &str, allow_dunder_tests: bool) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if !lower.ends_with(".json") {
        return false;
    }
    let segs: Vec<&str> = lower.split('/').collect();
    if segs.len() < 2 {
        return false;
    }
    let dirs = &segs[..segs.len() - 1];
    let innermost_test = dirs
        .iter()
        .rposition(|&s| s == "test" || s == "tests" || (allow_dunder_tests && s == "__tests__"));
    let Some(test_idx) = innermost_test else {
        return false;
    };
    for &sub in &dirs[test_idx + 1..] {
        if matches!(
            sub,
            "fixtures"
                | "__fixtures__"
                | "mocks"
                | "__mocks__"
                | "snapshots"
                | "__snapshots__"
                | "data"
                | "testdata"
                | "golden"
                | "cassettes"
        ) {
            return false;
        }
    }
    let base = segs[segs.len() - 1];
    if base.starts_with('.') {
        return false;
    }
    if base == "cases.json"
        || base.ends_with("-cases.json")
        || base.ends_with(".cases.json")
        || base == "app-map.json"
        || base.ends_with(".app-map.json")
        || base == "pdd.json"
        || base.starts_with("tsconfig")
    {
        return false;
    }
    !matches!(
        base,
        "jsconfig.json"
            | "package.json"
            | "package-lock.json"
            | "npm-shrinkwrap.json"
            | "composer.json"
            | "biome.json"
            | "deno.json"
            | "jsr.json"
            | "eslint.json"
            | "prettier.json"
            | "vitest.json"
            | "jest.json"
            | "babel.json"
            | "firebase.json"
            | "firestore.indexes.json"
            | "vercel.json"
            | "netlify.json"
            | "wrangler.json"
    )
}

pub fn is_test_folder_json(path: &str) -> bool {
    is_candidate_scenario_json_path(path, false)
}

pub fn is_pdd_scenario_document(doc: &Value) -> bool {
    let Some(obj) = doc.as_object() else {
        return false;
    };
    let sv = obj
        .get("schema_version")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if obj.get("cases").is_some_and(Value::is_array)
        || sv.starts_with("pdd.native-cases.")
        || sv.starts_with("prompt-runtime.app-map.")
    {
        return false;
    }
    if sv.starts_with("prompt-runtime.program-scenario.") || sv.starts_with("pdd.scenario.") {
        return true;
    }
    if !sv.is_empty() {
        return false;
    }
    if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
        if obj.get("story_path").is_some_and(Value::is_string)
            || obj.get("criteria").is_some_and(Value::is_array)
            || obj.get("initial_world").is_some_and(Value::is_object)
            || obj.get("entry_path").is_some_and(Value::is_string)
            || obj.get("entry_paths").is_some_and(Value::is_array)
            || obj.get("seeds").is_some_and(Value::is_object)
            || obj.get("simulation").is_some_and(Value::is_object)
            || obj.get("app_maps").is_some_and(Value::is_array)
        {
            return true;
        }
        if steps.iter().take(5).any(|step| {
            step.as_object().is_some_and(|so| {
                so.get("step_id").is_some_and(Value::is_string)
                    || so.get("entry_path").is_some_and(Value::is_string)
                    || so.get("operation").is_some_and(Value::is_string)
                    || so.contains_key("checks")
            })
        }) {
            return true;
        }
    }
    obj.get("story_path")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
}

fn find_json_string_field_value<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    let needle = format!("\"{key}\"");
    let mut pos = 0;
    while let Some(idx) = text[pos..].find(&needle) {
        let after_key = pos + idx + needle.len();
        let rest = text[after_key..].trim_start();
        if let Some(after_colon) = rest.strip_prefix(':') {
            let val_rest = after_colon.trim_start();
            if let Some(after_quote) = val_rest.strip_prefix('"') {
                if let Some(end_q) = after_quote.find('"') {
                    return Some(&after_quote[..end_q]);
                }
            }
        }
        pos = after_key;
    }
    None
}

fn has_json_array_field(text: &str, key: &str) -> bool {
    let needle = format!("\"{key}\"");
    let mut pos = 0;
    while let Some(idx) = text[pos..].find(&needle) {
        let after_key = pos + idx + needle.len();
        let rest = text[after_key..].trim_start();
        if let Some(after_colon) = rest.strip_prefix(':') {
            if after_colon.trim_start().starts_with('[') {
                return true;
            }
        }
        pos = after_key;
    }
    false
}

pub fn looks_like_pdd_scenario_text(text: &str) -> bool {
    if text.trim().is_empty() {
        return false;
    }
    if let Ok(doc) = serde_json::from_str::<Value>(text) {
        return is_pdd_scenario_document(&doc);
    }
    if let Some(sv) = find_json_string_field_value(text, "schema_version") {
        let sv_l = sv.to_ascii_lowercase();
        if sv_l.starts_with("pdd.native-cases.") || sv_l.starts_with("prompt-runtime.app-map.") {
            return false;
        }
        if sv_l.starts_with("prompt-runtime.program-scenario.") || sv_l.starts_with("pdd.scenario.")
        {
            return !has_json_array_field(text, "cases");
        }
        return false;
    }
    if has_json_array_field(text, "cases") {
        return false;
    }
    find_json_string_field_value(text, "story_path").is_some_and(|s| !s.is_empty())
}

fn is_acceptance_heading_line(line: &str) -> bool {
    let trimmed = line.trim_end_matches([' ', '\t']);
    let Some(rest) = trimmed.strip_prefix("##") else {
        return false;
    };
    if !rest.starts_with(' ') && !rest.starts_with('\t') {
        return false;
    }
    let title = rest.trim_matches([' ', '\t']);
    title.eq_ignore_ascii_case("acceptance") || title.eq_ignore_ascii_case("acceptance criteria")
}

pub fn has_acceptance_heading(text: &str) -> bool {
    let clean = strip_html_comments_preserving_lines(&normalize_text(text));
    let mut fence: Option<FenceState> = None;
    for line in clean.lines() {
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        if is_acceptance_heading_line(line) {
            return true;
        }
    }
    false
}

pub fn extract_story_title(text: &str) -> Option<String> {
    let clean = strip_html_comments_preserving_lines(&normalize_text(text));
    let mut fence: Option<FenceState> = None;
    for line in clean.lines() {
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        if let Some(rest) = line.strip_prefix("# ") {
            let t = rest.trim();
            if !t.is_empty() {
                return Some(t.to_string());
            }
        }
    }
    None
}

pub fn criterion_content_id(text: &str, story_path: &str) -> String {
    let mut payload = Vec::with_capacity(story_path.len() + 1 + text.len());
    payload.extend_from_slice(story_path.as_bytes());
    payload.push(0);
    payload.extend_from_slice(text.as_bytes());
    let hex = sha256_hex(&payload);
    format!("ac-sha256-{}", &hex[..48])
}

fn parse_numbered_item(line: &str) -> Option<&str> {
    let trimmed = line.trim_start_matches([' ', '\t']);
    let digits_end = trimmed.bytes().take_while(|b| b.is_ascii_digit()).count();
    if digits_end == 0 {
        return None;
    }
    let after = &trimmed[digits_end..];
    let after_punct = after
        .strip_prefix('.')
        .or_else(|| after.strip_prefix(')'))?;
    if !after_punct.starts_with(' ') && !after_punct.starts_with('\t') {
        return None;
    }
    let body = after_punct.trim();
    if body.is_empty() {
        None
    } else {
        Some(body)
    }
}

fn parse_top_level_bullet(line: &str) -> Option<&str> {
    let bytes = line.as_bytes();
    if bytes.len() < 2 {
        return None;
    }
    if matches!(bytes[0], b'-' | b'*' | b'+') && matches!(bytes[1], b' ' | b'\t') {
        let body = line[2..].trim();
        if body.is_empty() {
            None
        } else {
            Some(body)
        }
    } else {
        None
    }
}

pub fn extract_story_criteria(text: &str, story_path: &str) -> Vec<StoryCriterion> {
    let clean = strip_html_comments_preserving_lines(&normalize_text(text));
    let mut fence: Option<FenceState> = None;
    let mut in_acceptance = false;
    let mut numbered: Vec<(usize, String)> = Vec::new();
    let mut bullets: Vec<(usize, String)> = Vec::new();

    for (idx, line) in clean.lines().enumerate() {
        let line_no = idx + 1;
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        if is_acceptance_heading_line(line) {
            in_acceptance = true;
            continue;
        }
        if in_acceptance && line.starts_with("## ") {
            in_acceptance = false;
            continue;
        }
        if in_acceptance {
            if let Some(body) = parse_numbered_item(line) {
                numbered.push((line_no, body.to_string()));
            } else if let Some(body) = parse_top_level_bullet(line) {
                bullets.push((line_no, body.to_string()));
            }
        }
    }

    let items = if !numbered.is_empty() {
        numbered
    } else {
        bullets
    };
    items
        .into_iter()
        .enumerate()
        .map(|(i, (line, text))| {
            let content_id = criterion_content_id(&text, story_path);
            StoryCriterion {
                index: i + 1,
                line,
                text,
                content_id,
            }
        })
        .collect()
}

pub fn expected_test_path(story_path: &str) -> String {
    let stem = story_stem(story_path);
    let parts: Vec<&str> = story_path.split('/').collect();
    let folders = if parts.len() > 1 {
        &parts[..parts.len() - 1]
    } else {
        &[][..]
    };
    if let Some(pos) = folders.iter().rposition(|&p| p == "user_stories") {
        let mut out: Vec<String> = folders[..pos].iter().map(|s| (*s).to_string()).collect();
        out.push("tests".to_string());
        out.push(format!("{stem}.json"));
        out.join("/")
    } else {
        format!("tests/{stem}.json")
    }
}

pub fn fixture_project_roots(files: &[String]) -> Vec<String> {
    let mut dirs_by_project: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for path in files {
        if canonical_repo_path_checked(path).is_err() {
            continue;
        }
        let parts: Vec<&str> = path.split('/').collect();
        if parts.len() < 5 || parts[0] != "test" || parts[1] != "fixtures" {
            continue;
        }
        for i in 3..(parts.len() - 1) {
            if parts[i] == "user_stories" || parts[i] == "tests" {
                let project = parts[..i].join("/");
                dirs_by_project
                    .entry(project)
                    .or_default()
                    .insert(parts[i].to_string());
            }
        }
    }
    dirs_by_project
        .into_iter()
        .filter(|(_, dirs)| dirs.contains("user_stories") && dirs.contains("tests"))
        .map(|(project, _)| project)
        .collect()
}

fn strip_ascii_suffix_ci<'a>(s: &'a str, suffix: &str) -> Option<&'a str> {
    let sb = s.as_bytes();
    let sufb = suffix.as_bytes();
    if sb.len() >= sufb.len() && sb[sb.len() - sufb.len()..].eq_ignore_ascii_case(sufb) {
        Some(&s[..sb.len() - sufb.len()])
    } else {
        None
    }
}

fn story_stem(story_path: &str) -> String {
    let base = story_path.rsplit('/').next().unwrap_or(story_path);
    strip_ascii_suffix_ci(base, ".md")
        .unwrap_or(base)
        .to_string()
}

fn json_stem(test_path: &str) -> String {
    let base = test_path.rsplit('/').next().unwrap_or(test_path);
    strip_ascii_suffix_ci(base, ".json")
        .unwrap_or(base)
        .to_string()
}

pub fn match_tests(
    all_files: &[String],
    story_texts: &BTreeMap<String, String>,
    exclude_fixture_projects: bool,
) -> MatchTestsResult {
    let excluded_fixtures = if exclude_fixture_projects {
        fixture_project_roots(all_files)
    } else {
        Vec::new()
    };
    let mut canonical_files = BTreeSet::new();
    for f in all_files {
        if canonical_repo_path_checked(f).is_ok() {
            if excluded_fixtures
                .iter()
                .any(|root| f.starts_with(&format!("{root}/")))
            {
                continue;
            }
            canonical_files.insert(f.clone());
        }
    }

    let mut prompts = Vec::new();
    let mut story_paths = Vec::new();
    let mut test_paths = Vec::new();

    for f in &canonical_files {
        let lower = f.to_ascii_lowercase();
        if lower.ends_with(".prompt.md") {
            prompts.push(f.clone());
        } else if is_story_path(f) {
            story_paths.push(f.clone());
        } else if is_test_folder_json(f) {
            test_paths.push(f.clone());
        }
    }

    let mut stories = Vec::new();
    let mut stories_by_stem: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for sp in &story_paths {
        let stem = story_stem(sp);
        stories_by_stem.entry(stem).or_default().push(sp.clone());
        let text = story_texts.get(sp).map(String::as_str).unwrap_or("");
        let title = extract_story_title(text);
        let has_acceptance = has_acceptance_heading(text);
        let criteria = extract_story_criteria(text, sp);
        stories.push(StoryInfo {
            path: sp.clone(),
            title,
            has_acceptance,
            criteria,
        });
    }

    let mut by_basename: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for tp in &test_paths {
        let stem = json_stem(tp);
        by_basename.entry(stem).or_default().push(tp.clone());
    }

    let mut tests = Vec::new();
    let mut orphans = Vec::new();
    let mut warnings = Vec::new();
    let mut stories_with_tests = BTreeSet::new();

    for (test_stem, files) in by_basename {
        let mut matched_stems: Vec<String> = Vec::new();
        let mut matched_story_paths: Vec<String> = Vec::new();
        for (s_stem, s_paths) in &stories_by_stem {
            if test_stem == *s_stem || test_stem.starts_with(&format!("{s_stem}.")) {
                matched_stems.push(s_stem.clone());
                for p in s_paths {
                    matched_story_paths.push(p.clone());
                }
            }
        }
        matched_story_paths.sort();
        matched_story_paths.dedup();

        if matched_story_paths.is_empty() {
            for f in files {
                orphans.push(OrphanInfo {
                    line: format!("{f} matches no Story (user_stories/**/{test_stem}.md)."),
                    path: f,
                });
            }
            continue;
        }

        for sp in &matched_story_paths {
            stories_with_tests.insert(sp.clone());
        }

        if matched_story_paths.len() > 1 {
            let verb = if files.len() == 1 { "matches" } else { "match" };
            let problem = format!(
                "{} {verb} {} Stories: {}. Rename one.",
                files.join(", "),
                matched_story_paths.len(),
                matched_story_paths.join(", ")
            );
            warnings.push(problem.clone());
            tests.push(TestPair {
                path: files[0].clone(),
                files,
                story: matched_stems[0].clone(),
                story_path: matched_story_paths[0].clone(),
                story_paths: matched_story_paths,
                problem: Some(problem),
            });
            continue;
        }

        let story_path = matched_story_paths[0].clone();
        let story = matched_stems[0].clone();
        if files.len() > 1 {
            let problem = format!(
                "{story_path} has {} files named {test_stem}.json: {}. Keep one.",
                files.len(),
                files.join(", ")
            );
            warnings.push(problem.clone());
            tests.push(TestPair {
                path: files[0].clone(),
                files,
                story,
                story_path: story_path.clone(),
                story_paths: vec![story_path],
                problem: Some(problem),
            });
            continue;
        }

        tests.push(TestPair {
            path: files[0].clone(),
            files,
            story,
            story_path: story_path.clone(),
            story_paths: vec![story_path],
            problem: None,
        });
    }

    let mut untested = Vec::new();
    for s in &stories {
        if s.has_acceptance && !stories_with_tests.contains(&s.path) {
            let stem = story_stem(&s.path);
            let exp = expected_test_path(&s.path);
            untested.push(UntestedInfo {
                story: stem.clone(),
                story_path: s.path.clone(),
                line: format!(
                    "{} has no test: expected {exp} (or {stem}.json in any test or tests folder).",
                    s.path
                ),
            });
        }
    }
    let mut all_warnings = Vec::new();
    for ex in &excluded_fixtures {
        all_warnings.push(format!("Warning: skipped nested fixture project {ex}."));
    }
    for pw in warnings {
        all_warnings.push(format!("Warning: {pw}"));
    }
    for u in &untested {
        all_warnings.push(format!("Warning: {}", u.line));
    }
    if orphans.len() == 1 {
        all_warnings.push(format!("Warning: {}", orphans[0].line));
    } else if orphans.len() > 1 {
        all_warnings.push(format!(
            "Warning: {} JSON files in test folders match no Story (the tests of user_stories/**/S.md are S.json and S.<variant>.json). pdd test --files lists them.",
            orphans.len()
        ));
    }
    let warnings = all_warnings;

    prompts.sort();
    stories.sort_by(|a, b| a.path.cmp(&b.path));
    tests.sort_by(|a, b| a.path.cmp(&b.path));
    untested.sort_by(|a, b| a.story_path.cmp(&b.story_path));
    orphans.sort_by(|a, b| a.path.cmp(&b.path));

    MatchTestsResult {
        prompts,
        stories,
        tests,
        untested,
        orphans,
        warnings,
    }
}

pub fn extract_runtime_interface_blocks(text: &str) -> Vec<String> {
    let norm = normalize_text(text);
    let lines: Vec<&str> = norm.lines().collect();
    let mut blocks = Vec::new();
    let mut outer_fence: Option<FenceState> = None;
    let mut i = 0;

    while i < lines.len() {
        let line = lines[i];
        if let Some(open) = outer_fence {
            if is_fence_close(line, open) {
                outer_fence = None;
            }
            i += 1;
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            outer_fence = Some(f);
            i += 1;
            continue;
        }

        let trimmed = line.trim();
        let has_details_summary = trimmed.contains("<details>")
            && trimmed.contains("<summary>Runtime interface</summary>");
        let starts_details = trimmed.starts_with("<details>")
            && i + 1 < lines.len()
            && lines[i + 1].trim() == "<summary>Runtime interface</summary>";

        if has_details_summary || starts_details {
            let mut j = i + 1;
            let mut json_fence: Option<FenceState> = None;
            let mut json_buf = String::new();
            let mut found_json = false;
            while j < lines.len() {
                let l = lines[j];
                if let Some(open) = json_fence {
                    if is_fence_close(l, open) {
                        json_fence = None;
                        found_json = true;
                        blocks.push(json_buf.clone());
                        json_buf.clear();
                    } else {
                        if !json_buf.is_empty() {
                            json_buf.push('\n');
                        }
                        json_buf.push_str(l);
                    }
                } else {
                    if l.trim().contains("</details>") {
                        break;
                    }
                    if let Some((f, info)) = detect_fence_open(l) {
                        let lang = info.split_whitespace().next().unwrap_or("");
                        if lang.eq_ignore_ascii_case("json") {
                            json_fence = Some(f);
                        }
                    }
                }
                j += 1;
            }
            if !found_json && json_fence.is_some() {
                blocks.push(json_buf);
            }
            i = j + 1;
            continue;
        }
        i += 1;
    }
    blocks
}

fn is_valid_yaml_key(key: &str) -> bool {
    !key.is_empty()
        && key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn unquote_yaml_scalar(val: &str) -> String {
    let t = val.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

pub fn parse_prompt_metadata(
    path: &str,
    raw_text: &str,
    visible_files: &BTreeSet<String>,
) -> PromptMetadata {
    let text = normalize_text(raw_text);
    let lines: Vec<&str> = text.lines().collect();
    let mut frontmatter_error: Option<(usize, String)> = None;
    let mut native_only = false;
    let mut native_only_reason: Option<String> = None;
    let mut ports = Vec::new();
    let mut body_start = 0usize;

    if lines.first().map(|l| l.trim()) == Some("---") {
        let mut close_idx = None;
        for (idx, line) in lines.iter().enumerate().skip(1) {
            if line.trim() == "---" {
                close_idx = Some(idx);
                break;
            }
        }
        match close_idx {
            None => {
                frontmatter_error = Some((1, "unclosed YAML frontmatter".to_string()));
            }
            Some(end_idx) => {
                body_start = end_idx + 1;
                let mut current_list_key: Option<String> = None;
                let mut saw_kind: Option<String> = None;
                for (offset, raw_line) in lines[1..end_idx].iter().enumerate() {
                    let line_no = offset + 2;
                    let trimmed = raw_line.trim();
                    if trimmed.is_empty() || trimmed.starts_with('#') {
                        continue;
                    }
                    if let Some(item) = trimmed.strip_prefix("- ") {
                        if current_list_key.as_deref() == Some("ports") {
                            let val = unquote_yaml_scalar(item);
                            if !val.is_empty() {
                                ports.push(val);
                            }
                            continue;
                        } else if current_list_key.is_some() {
                            continue;
                        } else {
                            frontmatter_error.get_or_insert((
                                line_no,
                                "YAML list item without parent key".to_string(),
                            ));
                            continue;
                        }
                    }
                    if let Some((k, v)) = trimmed.split_once(':') {
                        let key = k.trim();
                        if !is_valid_yaml_key(key) {
                            frontmatter_error.get_or_insert((
                                line_no,
                                format!("invalid YAML frontmatter key \"{key}\""),
                            ));
                            continue;
                        }
                        let val_raw = v.trim();
                        if val_raw.is_empty() {
                            current_list_key = Some(key.to_string());
                        } else {
                            current_list_key = None;
                            let val = unquote_yaml_scalar(val_raw);
                            if key == "kind" {
                                saw_kind = Some(val.clone());
                                if val == "native-only" {
                                    native_only = true;
                                } else {
                                    frontmatter_error.get_or_insert((
                                        line_no,
                                        format!("unsupported frontmatter kind \"{val}\""),
                                    ));
                                }
                            } else if key == "reason" {
                                if !val.trim().is_empty() {
                                    native_only_reason = Some(val);
                                }
                            } else if key == "ports" {
                                if val.starts_with('[') && val.ends_with(']') {
                                    for part in val[1..val.len() - 1].split(',') {
                                        let p = unquote_yaml_scalar(part);
                                        if !p.is_empty() {
                                            ports.push(p);
                                        }
                                    }
                                } else if !val.is_empty() {
                                    ports.push(val);
                                }
                            }
                        }
                    } else {
                        frontmatter_error.get_or_insert((
                            line_no,
                            "malformed YAML frontmatter line (missing ':')".to_string(),
                        ));
                    }
                }
                if saw_kind.as_deref() == Some("native-only")
                    && native_only_reason
                        .as_deref()
                        .map(|s| s.trim().is_empty())
                        .unwrap_or(true)
                {
                    frontmatter_error.get_or_insert((
                        2,
                        "kind: native-only requires a non-empty reason".to_string(),
                    ));
                }
            }
        }
    }

    let raw_blocks = extract_runtime_interface_blocks(&text);
    let interface_blocks = raw_blocks.len();
    let mut valid_blocks = 0usize;
    let mut interface_error: Option<String> = None;
    let mut interface_calls_set = BTreeSet::new();
    let mut declared_resources_set = BTreeSet::new();

    for block in &raw_blocks {
        match serde_json::from_str::<Value>(block) {
            Ok(Value::Object(obj)) => {
                valid_blocks += 1;
                if obj.get("kind").and_then(Value::as_str) == Some("native-only") {
                    native_only = true;
                }
                if let Some(calls) = obj.get("calls").and_then(Value::as_array) {
                    for call in calls {
                        if let Some(target) = call.get("target").and_then(Value::as_str) {
                            let resolved = if canonical_repo_path_checked(target).is_ok()
                                && visible_files.contains(target)
                            {
                                Some(target.to_string())
                            } else {
                                resolve_relative_repo_path(path, target)
                                    .or_else(|| canonical_repo_path_checked(target).ok())
                            };
                            if let Some(r) = resolved {
                                interface_calls_set.insert(r);
                            }
                        }
                    }
                }
                if let Some(resources) = obj.get("resources").and_then(Value::as_array) {
                    for res in resources {
                        if let Some(r_name) = res.get("name").and_then(Value::as_str) {
                            if let Some(ops) = res.get("operations").and_then(Value::as_array) {
                                for op in ops {
                                    if let Some(o_name) = op.get("name").and_then(Value::as_str) {
                                        declared_resources_set.insert(format!("{r_name}.{o_name}"));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok(_) => {
                interface_error = Some("Runtime interface block must be a JSON object".to_string());
            }
            Err(e) => {
                interface_error = Some(format!("Invalid Runtime interface JSON: {e}"));
            }
        }
    }
    if interface_blocks > 1 && interface_error.is_none() {
        interface_error = Some("Prompt contains multiple Runtime interface blocks".to_string());
    }
    let has_interface = interface_blocks == 1 && valid_blocks == 1;

    // Parse title, ## Dependencies, all relative CommonMark links (with inline code masking & ref defs),
    // and prose line count (excluding Runtime interface blocks).
    let clean = strip_html_comments_preserving_lines(&text);
    let clean_lines: Vec<&str> = clean.lines().collect();
    let mut fence: Option<FenceState> = None;
    let mut in_details = false;
    let mut in_runtime_heading = false;
    let mut has_title = false;
    let mut has_dependencies_heading = false;
    let mut prose_lines = 0usize;
    let mut prose_entries: Vec<(usize, &str)> = Vec::new();

    for (idx, line) in clean_lines.iter().enumerate() {
        if idx < body_start {
            continue;
        }
        let line_no = idx + 1;
        let trimmed = line.trim();
        let trimmed_lower = trimmed.to_ascii_lowercase();
        if trimmed_lower.contains("<details")
            && (trimmed_lower.contains("runtime interface")
                || clean_lines
                    .get(idx + 1)
                    .is_some_and(|l| l.to_ascii_lowercase().contains("runtime interface")))
        {
            in_details = true;
            if trimmed_lower.contains("</details>") {
                in_details = false;
            }
            continue;
        }
        if in_details {
            if trimmed_lower.contains("</details>") {
                in_details = false;
            }
            continue;
        }

        if let Some(open) = fence {
            if !in_runtime_heading {
                prose_lines += 1;
            }
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            if !in_runtime_heading {
                prose_lines += 1;
            }
            fence = Some(f);
            continue;
        }

        if in_runtime_heading {
            if line.trim_start().starts_with('#') {
                let h_trim = line.trim_start();
                let hashes = h_trim.bytes().take_while(|&b| b == b'#').count();
                if (1..=6).contains(&hashes) && h_trim[hashes..].starts_with([' ', '\t']) {
                    in_runtime_heading = false;
                } else {
                    continue;
                }
            } else {
                continue;
            }
        }

        if let Some(h2) = line.trim_start().strip_prefix("##") {
            if h2.starts_with([' ', '\t']) && h2.trim().eq_ignore_ascii_case("runtime interface") {
                in_runtime_heading = true;
                continue;
            }
        }

        prose_lines += 1;
        prose_entries.push((line_no, line));
    }

    // Mask inline code spans across consecutive lines within each paragraph (CommonMark §6.1)
    let mut masked_entries: Vec<(usize, String)> = Vec::with_capacity(prose_entries.len());
    let mut active_ticks = 0usize;
    let mut prev_line_no = 0usize;
    for (line_no, line) in &prose_entries {
        let is_heading = {
            let ts = line.trim_start();
            let hc = ts.bytes().take_while(|&b| b == b'#').count();
            (1..=6).contains(&hc) && ts[hc..].starts_with([' ', '\t'])
        };
        if *line_no != prev_line_no + 1 || line.trim().is_empty() || is_heading {
            active_ticks = 0;
        }
        prev_line_no = *line_no;
        if active_ticks == 0 && !line.contains('`') {
            masked_entries.push((*line_no, (*line).to_string()));
            continue;
        }
        if active_ticks > 0 && !line.contains('`') {
            masked_entries.push((*line_no, " ".repeat(line.len())));
            continue;
        }
        let bytes = line.as_bytes();
        let mut out = String::with_capacity(line.len());
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'`' {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j] == b'`' {
                    j += 1;
                }
                let run = j - i;
                if active_ticks == 0 {
                    active_ticks = run;
                } else if run == active_ticks {
                    active_ticks = 0;
                }
                for _ in 0..run {
                    out.push(' ');
                }
                i = j;
            } else {
                let ch = line[i..].chars().next().unwrap();
                if active_ticks > 0 {
                    out.push(' ');
                } else {
                    out.push(ch);
                }
                i += ch.len_utf8();
            }
        }
        masked_entries.push((*line_no, out));
    }

    // Collect Markdown reference link definitions `[label]: target`
    let mut ref_defs: BTreeMap<String, String> = BTreeMap::new();
    for (_, mline) in &masked_entries {
        if let Some((label, target)) = parse_ref_link_def(mline) {
            ref_defs.insert(label, target);
        }
    }

    let mut in_deps = false;
    let mut in_caller_nav = false;
    let mut dependencies = Vec::new();
    let mut all_links = Vec::new();
    let mut seen_links: BTreeSet<String> = BTreeSet::new();

    for (line_no, mline) in &masked_entries {
        let trimmed = mline.trim_start();
        if trimmed.starts_with("# ") && !trimmed[2..].trim().is_empty() {
            has_title = true;
            continue;
        }
        if let Some(after_h2) = trimmed.strip_prefix("##") {
            if after_h2.starts_with([' ', '\t']) {
                let heading = after_h2.trim();
                let h_lower = heading.to_ascii_lowercase();
                in_deps = h_lower == "dependencies"
                    || h_lower.starts_with("dependencies ")
                    || h_lower.starts_with("dependencies:")
                    || h_lower.starts_with("dependencies(");
                if in_deps {
                    has_dependencies_heading = true;
                }
                in_caller_nav = h_lower.starts_with("caller navigation")
                    || h_lower.starts_with("consumer navigation");
                continue;
            }
        }
        if parse_ref_link_def(mline).is_some() {
            continue;
        }

        let mut raw_targets = extract_markdown_link_targets(mline);
        for label in extract_markdown_ref_link_uses(mline) {
            if let Some(t) = ref_defs.get(&label) {
                raw_targets.push(t.clone());
            }
        }

        for raw_target in raw_targets {
            let trimmed_t = raw_target
                .trim()
                .split('?')
                .next()
                .unwrap_or("")
                .split('#')
                .next()
                .unwrap_or("")
                .trim()
                .trim_start_matches('<')
                .trim_end_matches('>');
            if trimmed_t.is_empty()
                || trimmed_t.starts_with('/')
                || trimmed_t.starts_with("//")
                || trimmed_t.starts_with('#')
                || has_url_scheme(trimmed_t)
            {
                continue;
            }
            let resolved_path = resolve_relative_repo_path(path, trimmed_t);
            if resolved_path.as_deref() == Some(path) {
                continue;
            }
            let key = format!(
                "{}:{}:{}",
                resolved_path.as_deref().unwrap_or(trimmed_t),
                line_no,
                if in_deps { 1 } else { 0 }
            );
            if !seen_links.insert(key) {
                continue;
            }
            let exists = resolved_path.as_deref().is_some_and(|rp| {
                let clean_rp = rp.trim_end_matches('/');
                visible_files.contains(clean_rp)
                    || visible_files
                        .iter()
                        .any(|vf| vf.starts_with(&format!("{clean_rp}/")))
            });
            let is_prompt = resolved_path
                .as_deref()
                .map(|rp| {
                    rp.trim_end_matches('/')
                        .to_ascii_lowercase()
                        .ends_with(".prompt.md")
                })
                .unwrap_or_else(|| trimmed_t.to_ascii_lowercase().ends_with(".prompt.md"));
            let link = DependencyLink {
                line: *line_no,
                raw_target: trimmed_t.to_string(),
                resolved_path,
                exists,
                is_prompt,
                in_dependencies: in_deps,
                in_caller_navigation: in_caller_nav,
            };
            if in_deps {
                dependencies.push(link.clone());
            }
            all_links.push(link);
        }
    }

    PromptMetadata {
        path: path.to_string(),
        has_title,
        has_dependencies_heading,
        frontmatter_error,
        native_only,
        native_only_reason,
        ports,
        has_interface,
        interface_blocks,
        interface_error,
        interface_calls: interface_calls_set.into_iter().collect(),
        declared_resources: declared_resources_set.into_iter().collect(),
        dependencies,
        all_links,
        prose_lines,
    }
}

pub fn extract_markdown_link_targets(line: &str) -> Vec<String> {
    let bytes = line.as_bytes();
    let mut targets = Vec::new();
    let mut i = 0;
    let mut in_code = false;
    while i < bytes.len() {
        if bytes[i] == b'`' {
            in_code = !in_code;
            i += 1;
            continue;
        }
        if !in_code && bytes[i] == b'[' {
            // Find matching ']'
            let mut j = i + 1;
            while j < bytes.len() && bytes[j] != b']' {
                j += 1;
            }
            if j + 1 < bytes.len() && bytes[j] == b']' && bytes[j + 1] == b'(' {
                let mut k = j + 2;
                let mut depth = 1usize;
                while k < bytes.len() && depth > 0 {
                    if bytes[k] == b'(' {
                        depth += 1;
                    } else if bytes[k] == b')' {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    k += 1;
                }
                if depth == 0 {
                    let raw = line[j + 2..k].trim();
                    // Strip optional title after space if not inside <...>
                    let target = if raw.starts_with('<') {
                        raw.split('>').next().unwrap_or(raw).trim_start_matches('<')
                    } else {
                        raw.split_whitespace().next().unwrap_or("")
                    };
                    if !target.is_empty() {
                        targets.push(target.to_string());
                    }
                    i = k + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    targets
}

fn has_url_scheme(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_alphabetic() {
        return false;
    }
    for (idx, &b) in bytes.iter().enumerate().skip(1) {
        if b == b':' {
            return idx >= 1;
        }
        if !(b.is_ascii_alphanumeric() || b == b'+' || b == b'.' || b == b'-') {
            return false;
        }
    }
    false
}

fn normalize_ref_label(label: &str) -> String {
    label
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase()
}

fn parse_ref_link_def(line: &str) -> Option<(String, String)> {
    let leading = line.bytes().take_while(|&b| b == b' ').count();
    if leading > 3 {
        return None;
    }
    let rest = &line[leading..];
    let after_open = rest.strip_prefix('[')?;
    let close = after_open.find(']')?;
    let label = &after_open[..close];
    let after_colon = after_open[close + 1..].strip_prefix(':')?;
    let target_raw = after_colon.trim_start();
    if target_raw.is_empty() {
        return None;
    }
    let target = if let Some(inner) = target_raw.strip_prefix('<') {
        inner.split('>').next()?.trim()
    } else {
        target_raw.split_whitespace().next()?
    };
    if target.is_empty() {
        return None;
    }
    Some((normalize_ref_label(label), target.to_string()))
}

fn extract_markdown_ref_link_uses(line: &str) -> Vec<String> {
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'[' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j] != b']' && bytes[j] != b'[' {
                j += 1;
            }
            if j + 1 < bytes.len() && bytes[j] == b']' && bytes[j + 1] == b'[' {
                let text = &line[i + 1..j];
                let mut k = j + 2;
                while k < bytes.len() && bytes[k] != b']' && bytes[k] != b'[' {
                    k += 1;
                }
                if k < bytes.len() && bytes[k] == b']' {
                    let lbl = &line[j + 2..k];
                    let chosen = if lbl.trim().is_empty() { text } else { lbl };
                    let norm = normalize_ref_label(chosen);
                    if !norm.is_empty() {
                        out.push(norm);
                    }
                    i = k + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

pub fn strip_runtime_interface_blocks(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let lower = raw.to_ascii_lowercase();
    let lb = lower.as_bytes();
    let mut out = String::with_capacity(raw.len());
    let mut pos = 0usize;
    while pos < bytes.len() {
        let Some(rel_open) = lower[pos..].find("<details") else {
            out.push_str(&raw[pos..]);
            break;
        };
        let open = pos + rel_open;
        let after_det = open + 8;
        let valid_boundary = after_det < lb.len()
            && matches!(lb[after_det], b'>' | b'/' | b' ' | b'\t' | b'\n' | b'\r');
        if !valid_boundary {
            out.push_str(&raw[pos..after_det]);
            pos = after_det;
            continue;
        }
        let Some(rel_gt) = lower[after_det..].find('>') else {
            out.push_str(&raw[pos..]);
            break;
        };
        let det_gt = after_det + rel_gt;
        let mut sum = det_gt + 1;
        while sum < lb.len() && matches!(lb[sum], b' ' | b'\t' | b'\n' | b'\r') {
            sum += 1;
        }
        if !lower[sum..].starts_with("<summary") {
            out.push_str(&raw[pos..det_gt + 1]);
            pos = det_gt + 1;
            continue;
        }
        let Some(rel_sum_gt) = lower[sum + 8..].find('>') else {
            out.push_str(&raw[pos..]);
            break;
        };
        let sum_gt = sum + 8 + rel_sum_gt;
        let Some(rel_sum_close) = lower[sum_gt + 1..].find("</summary") else {
            out.push_str(&raw[pos..]);
            break;
        };
        let sum_close = sum_gt + 1 + rel_sum_close;
        let sum_inner = &lower[sum_gt + 1..sum_close];
        if !sum_inner.contains("runtime") || !sum_inner.contains("interface") {
            out.push_str(&raw[pos..sum_close]);
            pos = sum_close;
            continue;
        }
        let Some(rel_sum_end) = lower[sum_close..].find('>') else {
            out.push_str(&raw[pos..]);
            break;
        };
        let after_sum = sum_close + rel_sum_end + 1;
        let Some(rel_det_close) = lower[after_sum..].find("</details") else {
            out.push_str(&raw[pos..]);
            break;
        };
        let det_close = after_sum + rel_det_close;
        let Some(rel_det_end) = lower[det_close..].find('>') else {
            out.push_str(&raw[pos..]);
            break;
        };
        let det_end = det_close + rel_det_end + 1;
        let body = &raw[after_sum..det_close];
        if body.contains("```json") && body.rfind("```").is_some() {
            out.push_str(&raw[pos..open]);
            pos = det_end;
        } else {
            out.push_str(&raw[pos..det_end]);
            pos = det_end;
        }
    }
    out
}

pub fn prose_sha256(raw: &str) -> String {
    let stripped = strip_runtime_interface_blocks(raw);
    sha256_hex(stripped.as_bytes())
}
