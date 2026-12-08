pub const MISSING_PRODUCT_MAP_MESSAGE: &str = "This repository has no multi-part product plan (product/map.md).\nSingle-app repositories do not need pdd product. Use pdd status instead.";

pub mod fast_saved_evidence;
pub mod github_state;
pub mod pr_matching;

use crate::documents::{
    compute_product_waves, parse_product_documents, ParsedProductDocuments, ProductModel,
    ProductRule, ProductRun, ProductWave,
};
use github_state::{
    IssueLookup, ProductIssueRecord, ProductPorts, ProductRepoInfo, SavedStoryEvidenceRow,
    PAGE_SIZE,
};
use pdd_core::markdown::clean;
use pdd_infra::fs_safe::read_safe_utf8;
use pdd_infra::git::git_files;
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::redact::cause_text;
use pdd_infra::subprocess::{current_env_map, run_direct_command};
use pr_matching::{
    canonical_github_url, completed_pr, eligible_pr, foreign_product_marker_only, same_repo_pr,
    valid_base, valid_through, LocalRunRecord, PullRequestRecord,
};
use regex::Regex;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_PRODUCT_FILE_BYTES: usize = 2 * 1024 * 1024;
const MAX_SCAN_ENTRIES: usize = 20_000;
const SKIP_SCAN_DIRS: &[&str] = &[
    ".git",
    "node_modules",
    "fixtures",
    ".pdd",
    "dist",
    "build",
    "coverage",
];
const DETAILS_OPEN: &str = "<details><summary>Details for tools and audits</summary>";
const PROMPT_TESTS_LABEL: &str = "Prompt tests";

pub fn read_safe_in_root(root_dir: &Path, rel_path: &str) -> Result<String, String> {
    let mut rel = rel_path.replace('\\', "/");
    while let Some(rest) = rel.strip_prefix("./") {
        rel = rest.to_string();
    }
    if rel.is_empty()
        || rel == "."
        || Path::new(&rel).is_absolute()
        || rel.split('/').any(|seg| {
            seg.is_empty() || seg == "." || seg == ".." || seg.eq_ignore_ascii_case(".git")
        })
    {
        return Err(format!("Refused unsafe path: {rel_path}"));
    }
    let real_root = fs::canonicalize(root_dir).map_err(|e| e.to_string())?;
    let segments: Vec<&str> = rel.split('/').collect();
    let mut cur = real_root.clone();
    for (i, seg) in segments.iter().enumerate() {
        cur = cur.join(seg);
        let st = fs::symlink_metadata(&cur).map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                format!("ENOENT: {rel}")
            } else {
                e.to_string()
            }
        })?;
        if st.file_type().is_symlink() {
            return Err(format!("ELOOP: Refused symlink: {rel}"));
        }
        if i + 1 < segments.len() && !st.file_type().is_dir() {
            return Err(format!("ENOTDIR: Not a directory: {rel}"));
        }
    }
    read_safe_utf8(&real_root, &rel, MAX_PRODUCT_FILE_BYTES)
        .ok_or_else(|| format!("Cannot read {rel}"))
}

pub fn collect_safe_prompt_files(
    cwd: &Path,
    tracked_folders: &[String],
) -> Option<Vec<(String, String)>> {
    static EXAMPLE_RE: OnceLock<Regex> = OnceLock::new();
    let example_re =
        EXAMPLE_RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)examples(?:/|$)").expect("valid regex"));
    let real_root = fs::canonicalize(cwd).ok()?;
    if !fs::symlink_metadata(&real_root).ok()?.file_type().is_dir() {
        return None;
    }
    let allow_examples = tracked_folders.iter().any(|f| example_re.is_match(f));
    let mut files = Vec::new();
    let mut visited = 0usize;

    fn walk(
        real_root: &Path,
        abs_dir: &Path,
        rel_prefix: &str,
        depth: usize,
        allow_examples: bool,
        files: &mut Vec<(String, String)>,
        visited: &mut usize,
    ) {
        if depth > 8 || files.len() >= 2000 || *visited >= MAX_SCAN_ENTRIES {
            return;
        }
        let Ok(rd) = fs::read_dir(abs_dir) else {
            return;
        };
        let mut entries: Vec<_> = rd.flatten().collect();
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            if files.len() >= 2000 || *visited >= MAX_SCAN_ENTRIES {
                return;
            }
            *visited += 1;
            let name = entry.file_name().to_string_lossy().into_owned();
            let lower = name.to_ascii_lowercase();
            if SKIP_SCAN_DIRS.contains(&name.as_str()) || lower == ".git" || lower == "fixtures" {
                continue;
            }
            if !allow_examples && lower == "examples" {
                continue;
            }
            let abs_child = abs_dir.join(&name);
            let Ok(st) = fs::symlink_metadata(&abs_child) else {
                continue;
            };
            if st.file_type().is_symlink() {
                continue;
            }
            let rel_child = if rel_prefix.is_empty() {
                name.clone()
            } else {
                format!("{rel_prefix}/{name}")
            };
            if st.file_type().is_dir() {
                walk(
                    real_root,
                    &abs_child,
                    &rel_child,
                    depth + 1,
                    allow_examples,
                    files,
                    visited,
                );
            } else if st.file_type().is_file() && name.ends_with(".prompt.md") {
                if let Ok(content) = read_safe_in_root(real_root, &rel_child) {
                    files.push((rel_child, content));
                }
            }
        }
    }

    walk(
        &real_root,
        &real_root,
        "",
        0,
        allow_examples,
        &mut files,
        &mut visited,
    );
    Some(files)
}

#[derive(Debug, Clone)]
pub struct RuntimeLine {
    pub story: Option<String>,
    pub draft: bool,
    pub result: String,
    pub line: String,
    pub pass: bool,
}

fn result_part_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^(?:(?:waiting|sent|passed|failed|refused|partial|not run)(?: \([^()]+\))?|\d+ (?:waiting|sent|passed|failed|refused|partial|not run)(?: \([^()]+\))?|\d+ tests could not run|\d+ criteria not checked|(?:✓|✗|no verdict|running|busy|unknown|UNKNOWN|queued|refused|not run)(?: (?:\d+ of \d+ criteri(?:a|on)|passed))?|\d+ of \d+ criteri(?:a|on)|passed|criteria details not reported|\d+/\d+ checks|(?:\d+ AI calls?(?: \(\d+ for reruns\))?|\d+ for reruns)(?: \+ \d+ unknown)?|\d+ (?:refused|not run|unknown|queued|running|ahead|not yet settled|Stor(?:y|ies) skipped)|\d+ AI calls? so far|step \d+(?: of \d+)?(?: \([^)]*\))?)$")
            .expect("valid regex")
    })
}

fn result_parts(text: &str) -> String {
    static SENT_RE: OnceLock<Regex> = OnceLock::new();
    let sent_re = SENT_RE.get_or_init(|| Regex::new(r"^sent(?: \([^()]+\))?$").expect("valid"));
    let sentence = text
        .split(". ")
        .next()
        .unwrap_or(text)
        .trim_end_matches(['.', ',']);
    let mut kept: Vec<String> = Vec::new();
    let part_re = result_part_re();
    for part in sentence.split(" · ") {
        if part_re.is_match(part) {
            kept.push(part.to_string());
            continue;
        }
        if !part.is_empty()
            && kept.len() > 1
            && kept
                .last()
                .is_some_and(|last| last == "running" || sent_re.is_match(last))
        {
            kept.push(part.to_string());
            continue;
        }
        let words: Vec<&str> = part.split(' ').collect();
        for size in (1..words.len()).rev() {
            let prefix = words[..size].join(" ");
            if part_re.is_match(&prefix) {
                kept.push(prefix);
                break;
            }
        }
        break;
    }
    if kept.is_empty() {
        sentence.split(' ').next().unwrap_or("").to_string()
    } else {
        kept.join(" · ")
    }
}

pub fn runtime_lines(text: &str) -> Vec<RuntimeLine> {
    static START_RE: OnceLock<Regex> = OnceLock::new();
    static GROUP_RE: OnceLock<Regex> = OnceLock::new();
    static STOP_RE: OnceLock<Regex> = OnceLock::new();

    let start_re = START_RE.get_or_init(|| {
        Regex::new(r"(?:Prompt tests|Runtime check)((?:\s*\([^)]*\))*):\s*").expect("valid regex")
    });
    let group_re = GROUP_RE.get_or_init(|| Regex::new(r"\(([^)]*)\)").expect("valid regex"));
    let stop_re = STOP_RE.get_or_init(|| {
        Regex::new(r"\n|\s*(?:;|\bReport\b|https?://|Prompt tests|Runtime check)")
            .expect("valid regex")
    });

    let mut out = Vec::new();
    for caps in start_re.captures_iter(text) {
        let m = caps.get(0).expect("match");
        let raw_groups = caps.get(1).map(|g| g.as_str()).unwrap_or("");
        let rest = &text[m.end()..];
        let body = match stop_re.find(rest) {
            Some(stop) => &rest[..stop.start()],
            None => rest,
        };
        let groups: Vec<&str> = group_re
            .captures_iter(raw_groups)
            .filter_map(|c| c.get(1).map(|g| g.as_str().trim()))
            .collect();
        let story = groups
            .iter()
            .find(|g| !g.is_empty() && !g.eq_ignore_ascii_case("DRAFT") && **g != "all Stories")
            .map(|s| (*s).to_string());
        let draft = groups.iter().any(|g| g.eq_ignore_ascii_case("DRAFT"));
        let collapsed_body = body.split_whitespace().collect::<Vec<_>>().join(" ");
        let result = result_parts(&collapsed_body);
        let collapsed_groups = raw_groups.split_whitespace().collect::<Vec<_>>().join(" ");
        let line = format!("{PROMPT_TESTS_LABEL}{collapsed_groups}: {result}");
        let pass = result.contains('✓') && !result.contains('✗');
        out.push(RuntimeLine {
            story,
            draft,
            result,
            line,
            pass,
        });
    }
    out
}

pub fn recorded_runtime_lines(text: &str) -> Vec<RuntimeLine> {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re = HEADING_RE.get_or_init(|| Regex::new(r"^#{1,6}\s").expect("valid regex"));
    let rows: Vec<&str> = text.split('\n').collect();
    let open = rows
        .iter()
        .position(|r| r.to_ascii_lowercase().starts_with("<details"));
    let slice = match open {
        Some(idx) if rows[idx].trim_end_matches('\r') == DETAILS_OPEN => &rows[idx + 1..],
        _ => &rows[..],
    };
    let mut lines = Vec::new();
    for raw in slice {
        let line = raw.trim_end_matches('\r');
        if heading_re.is_match(line) || line.to_ascii_lowercase().starts_with("<details") {
            break;
        }
        if line.starts_with("pdd result:")
            || line.starts_with("Prompt tests")
            || line.starts_with("Runtime check")
        {
            lines.push(line);
        }
    }
    runtime_lines(&lines.join("\n"))
}

pub fn source_fingerprint(root: &Path) -> Option<String> {
    let mut files = git_files(root).ok()?;
    files.sort();
    let mut records = Vec::with_capacity(files.len());
    for rel in files {
        let full = root.join(&rel);
        match fs::symlink_metadata(&full) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                records.push(json!([rel, "missing"]));
            }
            Err(_) => return None,
            Ok(st) if st.file_type().is_symlink() => {
                let target = fs::read_link(&full).ok()?;
                records.push(json!([rel, "link", target.to_string_lossy().into_owned()]));
            }
            Ok(st) if st.file_type().is_file() => {
                let mode = metadata_mode(&st) & 0o111;
                let bytes = fs::read(&full).ok()?;
                records.push(json!([rel, mode, sha256_hex(&bytes)]));
            }
            Ok(_) => return None,
        }
    }
    let encoded = serde_json::to_string(&Value::Array(records)).ok()?;
    Some(sha256_hex(encoded.as_bytes()))
}

pub fn story_evidence(
    run: &LocalRunRecord,
    comparison_root: Option<Option<&Path>>,
) -> Vec<SavedStoryEvidenceRow> {
    let mut records: Vec<(i64, String, Option<String>)> = Vec::new();
    if let Some(ev_arr) = run.raw_json.get("evidence").and_then(Value::as_array) {
        for rec in ev_arr {
            if rec
                .get("association")
                .and_then(|a| a.get("stage"))
                .and_then(Value::as_str)
                == Some("before")
            {
                continue;
            }
            let summary = rec
                .get("summary")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            if runtime_lines(&summary).is_empty() {
                continue;
            }
            let at = rec.get("at").and_then(Value::as_i64).unwrap_or(0);
            let git_sha = rec
                .get("source")
                .filter(|s| s.get("kind").and_then(Value::as_str) == Some("git-content-v1"))
                .and_then(|s| s.get("sha256").and_then(Value::as_str))
                .map(str::to_string);
            records.push((at, summary, git_sha));
        }
    }
    records.sort_by_key(|(at, _, _)| *at);

    let eff_root: Option<PathBuf> = match comparison_root {
        Some(opt) => opt.map(Path::to_path_buf),
        None => run.root.as_deref().map(PathBuf::from),
    };
    let fp = eff_root.as_deref().and_then(source_fingerprint);

    let mut current: HashMap<String, SavedStoryEvidenceRow> = HashMap::new();
    let mut older: HashMap<String, SavedStoryEvidenceRow> = HashMap::new();
    for (at, summary, git_sha) in records {
        let compatible = eff_root.is_some() && git_sha.is_some() && git_sha == fp;
        let mut latest_by_story: HashMap<String, RuntimeLine> = HashMap::new();
        for rl in runtime_lines(&summary) {
            if let Some(ref st) = rl.story {
                latest_by_story.insert(st.clone(), rl);
            }
        }
        for (story, rl) in latest_by_story {
            let row = SavedStoryEvidenceRow {
                story: story.clone(),
                pass: rl.pass,
                current: compatible,
                remote: false,
                result: rl.result,
                at,
            };
            if compatible {
                current.insert(story, row);
            } else {
                older.insert(story, row);
            }
        }
    }
    let mut merged = older;
    for (k, v) in current {
        merged.insert(k, v);
    }
    merged.into_values().collect()
}

/// Read one product document through the injected reader, or the in-root no-symlink reader.
pub fn read_product_doc(cwd: &Path, rel: &str, ports: &dyn ProductPorts) -> Result<String, String> {
    if ports.uses_custom_reader() {
        ports.read_file(&cwd.join(rel))
    } else {
        read_safe_in_root(cwd, rel)
    }
}

pub fn load_product_documents(
    cwd: &Path,
    ports: &dyn ProductPorts,
) -> Result<(ParsedProductDocuments, String, String), String> {
    let read_doc = |rel: &str| read_product_doc(cwd, rel, ports);
    let map = match read_doc("product/map.md") {
        Ok(s) => s,
        Err(e) if e.contains("ELOOP") => {
            return Err(
                "product/map.md: cannot read the product map (symlinks are not allowed)."
                    .to_string(),
            );
        }
        Err(e) if e.contains("ENOENT") || e.contains("No such file") => {
            return Err(MISSING_PRODUCT_MAP_MESSAGE.to_string());
        }
        Err(_) => return Err("product/map.md: cannot read the product map.".to_string()),
    };
    let plan = match read_doc("product/plan.md") {
        Ok(s) => s,
        Err(e) if e.contains("ELOOP") => {
            return Err(
                "product/plan.md: cannot read the plan (symlinks are not allowed).".to_string(),
            );
        }
        Err(e) if e.contains("ENOENT") || e.contains("No such file") => String::new(),
        Err(_) => return Err("product/plan.md: cannot read the plan.".to_string()),
    };
    let parsed = parse_product_documents(&map, &plan)?;
    Ok((parsed, map, plan))
}

pub fn read_product(cwd: &Path, ports: &dyn ProductPorts) -> Result<ProductModel, String> {
    Ok(load_product_documents(cwd, ports)?.0.product)
}

pub fn story_matches(name: &str, id: &str) -> bool {
    let base = Path::new(name)
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| name.to_string());
    let token = base.strip_suffix(".md").unwrap_or(&base);
    token == id || token.starts_with(&format!("{id}-")) || token.starts_with(&format!("{id}."))
}

fn is_story_markdown(path: &str) -> bool {
    path.ends_with(".md") && !path.ends_with(".prompt.md")
}

fn collect_local_markdown_files(dir: &Path, depth: usize, out: &mut Vec<String>) {
    if depth > 4 {
        return;
    }
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let full = entry.path();
        if entry.file_type().is_ok_and(|t| t.is_dir()) {
            collect_local_markdown_files(&full, depth + 1, out);
        } else if is_story_markdown(&name) {
            out.push(name);
        }
    }
}

fn planned_story_files_present(
    ports: &dyn ProductPorts,
    cwd: &Path,
    base_branch: &str,
    product: &ProductModel,
    run: &ProductRun,
) -> bool {
    if run.stories.is_empty() {
        return false;
    }
    let part_folder = product
        .parts
        .iter()
        .find(|p| p.part == run.part)
        .map(|p| p.folder.as_str())
        .unwrap_or("user_stories/journeys");
    let mut folders: Vec<String> = Vec::new();
    let mut push_f = |f: &str| {
        let t = f.trim();
        if !t.is_empty() && !folders.iter().any(|x| x == t) {
            folders.push(t.to_string());
        }
    };
    push_f(part_folder);
    for surface in &run.shared_surfaces {
        if let Some(p) = product.parts.iter().find(|p| &p.part == surface) {
            push_f(&p.folder);
        }
    }
    push_f("user_stories");

    let mut found = Vec::new();
    if let Some(custom) = ports.custom_story_files(cwd, base_branch, &run.run, part_folder) {
        found.extend(custom.into_iter().filter(|f| is_story_markdown(f)));
    }
    for rel in &folders {
        collect_local_markdown_files(&cwd.join(rel), 0, &mut found);
    }
    let all_matched = |list: &[String]| {
        run.stories
            .iter()
            .all(|id| list.iter().any(|f| story_matches(f, id)))
    };
    if all_matched(&found) {
        return true;
    }
    if !base_branch.trim().is_empty() && cwd.exists() {
        let env = current_env_map();
        for ref_name in [
            format!("refs/remotes/origin/{base_branch}"),
            format!("refs/heads/{base_branch}"),
        ] {
            let check = run_direct_command(
                "git",
                &[
                    "rev-parse".into(),
                    "--verify".into(),
                    "--quiet".into(),
                    format!("{ref_name}^{{commit}}"),
                ],
                cwd,
                &env,
                10_000,
            );
            if check.exit_code() != Some(0) {
                continue;
            }
            let mut args = vec![
                "ls-tree".into(),
                "-r".into(),
                "--name-only".into(),
                ref_name,
                "--".into(),
            ];
            args.extend(folders.iter().cloned());
            let out = run_direct_command("git", &args, cwd, &env, 10_000);
            if out.exit_code() == Some(0) {
                for line in out.stdout().lines() {
                    let t = line.trim();
                    if is_story_markdown(t) {
                        found.push(t.to_string());
                    }
                }
                if all_matched(&found) {
                    return true;
                }
            }
        }
    }
    false
}

pub fn product_warnings(product: &ProductModel) -> Vec<String> {
    product
        .runs
        .iter()
        .filter(|r| r.stories.len() > 12)
        .map(|r| {
            format!(
                "Warning: {} has {} Stories; aim for about 12 per run.",
                r.run,
                r.stories.len()
            )
        })
        .collect()
}

pub fn product_cycles(product: &ProductModel) -> Vec<String> {
    let by_name: HashMap<&str, &ProductRun> =
        product.runs.iter().map(|r| (r.run.as_str(), r)).collect();
    let mut finished: HashSet<&str> = HashSet::new();
    let mut found: Vec<String> = Vec::new();
    let mut seen_msg: HashSet<String> = HashSet::new();

    for start in &product.runs {
        if finished.contains(start.run.as_str()) {
            continue;
        }
        let mut active: HashMap<&str, usize> = HashMap::new();
        let mut path: Vec<&str> = Vec::new();
        let mut stack: Vec<(&str, usize)> = vec![(start.run.as_str(), 0)];
        while let Some((name, next_idx)) = stack.last_mut() {
            let name = *name;
            if !active.contains_key(name) {
                active.insert(name, path.len());
                path.push(name);
            }
            let needs: Vec<&str> = by_name
                .get(name)
                .map(|r| {
                    r.needs
                        .iter()
                        .map(String::as_str)
                        .filter(|n| *n != "plan PR")
                        .collect()
                })
                .unwrap_or_default();
            if *next_idx >= needs.len() {
                active.remove(name);
                finished.insert(name);
                path.pop();
                stack.pop();
                continue;
            }
            let next = needs[*next_idx];
            *next_idx += 1;
            if let Some(&pos) = active.get(next) {
                let mut cycle_chain: Vec<&str> = path[pos..].to_vec();
                cycle_chain.push(next);
                let msg = format!("Needs form a cycle: {}", cycle_chain.join(" → "));
                if seen_msg.insert(msg.clone()) {
                    found.push(msg);
                }
            } else if !finished.contains(next) && by_name.contains_key(next) {
                stack.push((next, 0));
            }
        }
    }
    found
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct StoryCounts {
    pub total: usize,
    pub pass: usize,
    pub stale: usize,
    #[serde(rename = "notRun")]
    pub not_run: usize,
}

pub(crate) fn compute_counts(ids: &[String], details: &[RunProgressDetail]) -> StoryCounts {
    let mut unique_ids = Vec::new();
    let mut seen = HashSet::new();
    for id in ids {
        if seen.insert(id.as_str()) {
            unique_ids.push(id.as_str());
        }
    }
    let mut pass = 0usize;
    let mut stale = 0usize;
    for id in &unique_ids {
        let mut ev: Vec<&SavedStoryEvidenceRow> = details
            .iter()
            .flat_map(|d| d.evidence.iter())
            .filter(|row| story_matches(&row.story, id))
            .collect();
        ev.sort_by_key(|r| r.at);
        let current = ev.iter().copied().rfind(|r| r.current);
        let reported = ev.iter().copied().rfind(|r| r.remote);
        let older = ev.iter().copied().rfind(|r| !r.current && !r.remote);
        if current
            .map(|r| r.pass)
            .unwrap_or_else(|| reported.is_some_and(|r| r.pass))
        {
            pass += 1;
        } else if current.is_none() && reported.is_none() && older.is_some_and(|r| r.pass) {
            stale += 1;
        }
    }
    let total = unique_ids.len();
    StoryCounts {
        total,
        pass,
        stale,
        not_run: total.saturating_sub(pass + stale),
    }
}

pub fn trim_folder_slashes(value: &str) -> String {
    let mut f = value.trim();
    while let Some(rest) = f.strip_prefix("./") {
        f = rest;
    }
    f.trim_end_matches('/').to_string()
}

pub fn rules_for_run<'a>(product: &'a ProductModel, planned: &ProductRun) -> Vec<&'a ProductRule> {
    if product.rules_to_check.is_empty() {
        return Vec::new();
    }
    let mut run_parts: HashSet<String> = HashSet::new();
    let p = clean(&planned.part).to_ascii_lowercase();
    if !p.is_empty() {
        run_parts.insert(p);
    }
    for ss in &planned.shared_surfaces {
        let s = clean(ss).to_ascii_lowercase();
        if !s.is_empty() {
            run_parts.insert(s);
        }
    }
    product
        .rules_to_check
        .iter()
        .filter(|entry| {
            clean(&entry.owner)
                .split(',')
                .map(|o| clean(o).to_ascii_lowercase())
                .filter(|o| !o.is_empty())
                .any(|o| o == "*" || o == "all" || o == "shared" || run_parts.contains(&o))
        })
        .collect()
}

#[derive(Debug, Clone)]
pub(crate) struct RunProgressDetail {
    pub(crate) run: ProductRun,
    pub(crate) issue: Option<ProductIssueRecord>,
    pub(crate) local: Option<LocalRunRecord>,
    pub(crate) prs: Vec<PullRequestRecord>,
    pub(crate) has_merged_same_repo_pr: bool,
    pub(crate) evidence: Vec<SavedStoryEvidenceRow>,
    pub(crate) from_pr: Option<u64>,
    pub(crate) done: bool,
    pub(crate) unverified: bool,
    pub(crate) reason: Option<String>,
    pub(crate) story_counts: StoryCounts,
    pub(crate) closed_unbuilt: bool,
}

pub(crate) struct ProductProgress {
    pub(crate) docs: ParsedProductDocuments,
    pub(crate) map_text: String,
    pub(crate) plan_text: String,
    pub(crate) details: Vec<RunProgressDetail>,
    pub(crate) ready: Vec<String>,
    pub(crate) local_runs: Vec<LocalRunRecord>,
    pub(crate) repo: ProductRepoInfo,
    pub(crate) base_branch: String,
    pub(crate) base_sha: Option<String>,
    pub(crate) waves: Vec<ProductWave>,
    pub(crate) bases: Vec<String>,
    pub(crate) warnings: Vec<String>,
    pub(crate) plan_ready: bool,
    pub(crate) target_bound: bool,
}

impl ProductProgress {
    pub(crate) fn needs_for(&self, run: &ProductRun) -> Vec<String> {
        run.needs
            .iter()
            .filter(|need| {
                if need.as_str() == "plan PR" {
                    !self.plan_ready
                } else if self.target_bound {
                    false
                } else {
                    !self
                        .details
                        .iter()
                        .find(|d| d.run.run == **need)
                        .is_some_and(|d| d.done)
                }
            })
            .cloned()
            .collect()
    }
}

pub(crate) fn bind_run_issue(
    ports: &dyn ProductPorts,
    cwd: &Path,
    repository: &str,
    run: &str,
    issue_number: u64,
    warnings: &mut [String],
) -> Result<(), String> {
    let mut lookup = IssueLookup::new(ports, cwd, repository, &[])?;
    lookup.bind(run, issue_number, warnings)
}

pub(crate) fn compute_progress(
    cwd: &Path,
    through: Option<&str>,
    base: Option<&str>,
    target: Option<&str>,
    ports: &dyn ProductPorts,
) -> Result<ProductProgress, String> {
    let explicit_through = valid_through(through)?;
    let explicit_base = valid_base(base)?;
    let (docs, map_text, plan_text) = load_product_documents(cwd, ports)?;
    let plan_base = valid_base(docs.product.base.as_deref())?;
    let completion_target = explicit_through
        .as_deref()
        .or(docs.product.through.as_deref())
        .unwrap_or("code");
    let local_runs = ports.list_runs(cwd)?;
    let repo = ports.resolve_repository(cwd)?;
    let parent = local_runs
        .iter()
        .find(|r| r.workflow.as_deref() == Some("product"));
    let mut warning = product_cycles(&docs.product);

    let effective_base = explicit_base
        .clone()
        .or_else(|| plan_base.clone())
        .or_else(|| parent.and_then(|p| p.base_branch.clone()))
        .unwrap_or_else(|| repo.default_branch.clone());
    let base_sha = ports.resolve_base_sha(cwd, &effective_base)?;
    let plan_ready = if docs
        .product
        .runs
        .iter()
        .any(|r| r.needs.iter().any(|n| n == "plan PR"))
    {
        ports.plan_on_base(cwd, &effective_base)?
    } else {
        true
    };

    let mut lookup = IssueLookup::new(ports, cwd, &repo.repository, &local_runs)?;
    let target_bound_rec = match target {
        Some(t) => lookup.bound(t, true, &mut warning)?,
        None => None,
    };
    let target_bound = target_bound_rec.is_some();
    let planned_runs: Vec<ProductRun> = if let (true, Some(t)) = (target_bound, target) {
        docs.product
            .runs
            .iter()
            .filter(|r| r.run == t)
            .cloned()
            .collect()
    } else {
        docs.product.runs.clone()
    };
    let prefetch_names: Vec<&str> = planned_runs.iter().map(|r| r.run.as_str()).collect();
    lookup.prefetch_bound(&prefetch_names);
    let bound_res = (|| -> Result<(), String> {
        for run in &planned_runs {
            let _ = lookup.bound(&run.run, false, &mut warning)?;
        }
        Ok(())
    })();
    lookup.clear_prefetched();
    bound_res?;

    let mut views: HashMap<String, (Option<PathBuf>, Option<String>)> = HashMap::new();
    let mut bases_order: Vec<String> = Vec::new();
    let mut saved_cache: HashMap<(PathBuf, Option<PathBuf>), Vec<SavedStoryEvidenceRow>> =
        HashMap::new();

    let mut saved_for = |root: &Path,
                         comp: Option<&Path>,
                         warnings: &mut Vec<String>|
     -> Vec<SavedStoryEvidenceRow> {
        let key = (root.to_path_buf(), comp.map(Path::to_path_buf));
        if let Some(cached) = saved_cache.get(&key) {
            return cached.clone();
        }
        let stories = match ports.saved_story_evidence(root, comp) {
            Ok(reply) => {
                warnings.extend(reply.warnings);
                reply.stories
            }
            Err(err) => {
                warnings.push(format!(
                    "Could not read saved checks: {}",
                    cause_text(&err, &[])
                ));
                Vec::new()
            }
        };
        saved_cache.insert(key, stories.clone());
        stories
    };

    let mut details = Vec::new();
    let mut loop_err: Option<String> = None;

    for run in &planned_runs {
        let create = target == Some(run.run.as_str());
        let selected = match lookup.find(&run.run, create, &mut warning) {
            Ok(s) => s,
            Err(e) => {
                loop_err = Some(e);
                break;
            }
        };
        if let Some(ref sel) = selected {
            if sel.unverified {
                let saved = saved_for(cwd, Some(cwd), &mut warning);
                let evidence = saved
                    .into_iter()
                    .filter(|row| run.stories.iter().any(|id| story_matches(&row.story, id)))
                    .collect();
                details.push(RunProgressDetail {
                    run: run.clone(),
                    issue: Some(sel.issue.clone()),
                    local: None,
                    prs: Vec::new(),
                    has_merged_same_repo_pr: false,
                    evidence,
                    from_pr: None,
                    done: false,
                    unverified: true,
                    reason: sel.reason.clone(),
                    story_counts: StoryCounts::default(),
                    closed_unbuilt: false,
                });
                continue;
            }
        }
        let issue = selected.as_ref().map(|s| s.issue.clone());
        let local = selected.as_ref().and_then(|s| s.local.clone());

        let (prs, has_merged_same_repo_pr) = match issue.as_ref() {
            Some(iss) => match fetch_pull_requests(
                ports,
                cwd,
                &repo.repository,
                iss.number,
                local.as_ref(),
                &run.run,
                &mut warning,
            ) {
                Ok(res) => res,
                Err(e) => {
                    loop_err = Some(e);
                    break;
                }
            },
            None => (Vec::new(), false),
        };
        let done = prs.iter().any(|pr| {
            pr.state == "MERGED"
                && completed_pr(
                    pr,
                    local.as_ref(),
                    completion_target,
                    &run.run,
                    issue.as_ref().map(|i| i.number),
                )
        });
        let mut with_lines: Vec<&PullRequestRecord> = prs
            .iter()
            .filter(|pr| {
                recorded_runtime_lines(&pr.body)
                    .iter()
                    .any(|r| r.story.is_some())
            })
            .collect();
        with_lines.sort_by(|a, b| {
            a.updated_at
                .as_deref()
                .unwrap_or("")
                .cmp(b.updated_at.as_deref().unwrap_or(""))
                .then_with(|| a.number.cmp(&b.number))
        });
        let latest = with_lines.last().copied();

        let mut comparison_root: Option<PathBuf> = local
            .as_ref()
            .and_then(|l| l.root.as_deref().map(PathBuf::from))
            .or_else(|| Some(cwd.to_path_buf()));
        if done {
            let bb = local
                .as_ref()
                .and_then(|l| l.base_branch.clone())
                .or_else(|| explicit_base.clone())
                .or_else(|| plan_base.clone())
                .unwrap_or_else(|| repo.default_branch.clone());
            if !views.contains_key(&bb) {
                match ports.open_base_source(cwd, &bb) {
                    Ok(view) => {
                        bases_order.push(bb.clone());
                        views.insert(bb.clone(), (view.root, view.handle));
                    }
                    Err(e) => {
                        loop_err = Some(e);
                        break;
                    }
                }
            }
            comparison_root = views.get(&bb).and_then(|(r, _)| r.clone());
            if comparison_root.is_none() {
                warning.push(format!(
                    "Warning: {}'s base source is unavailable; saved results are unverified.",
                    run.run
                ));
            }
        }

        let mut evidence = if let Some(ref loc) = local {
            if done {
                story_evidence(loc, Some(comparison_root.as_deref()))
            } else {
                story_evidence(loc, None)
            }
        } else if let Some(pr) = latest {
            let at = pr
                .updated_at
                .as_deref()
                .and_then(|s| chrono::DateTime::parse_from_rfc3339(s).ok())
                .map(|d| d.timestamp_millis())
                .unwrap_or(0);
            recorded_runtime_lines(&pr.body)
                .into_iter()
                .filter_map(|r| {
                    let st = r.story?;
                    Some(SavedStoryEvidenceRow {
                        story: st,
                        pass: r.pass,
                        current: false,
                        remote: true,
                        result: r.result,
                        at,
                    })
                })
                .collect()
        } else {
            Vec::new()
        };

        let mut saved = saved_for(
            cwd,
            if done {
                comparison_root.as_deref()
            } else {
                Some(cwd)
            },
            &mut warning,
        );
        if let Some(loc_root) = local.as_ref().and_then(|l| l.root.as_deref()) {
            let lp = Path::new(loc_root);
            if lp != cwd {
                saved.extend(saved_for(lp, comparison_root.as_deref(), &mut warning));
            }
        }
        evidence.extend(
            saved
                .into_iter()
                .filter(|row| run.stories.iter().any(|id| story_matches(&row.story, id))),
        );
        let from_pr = if local.is_none() {
            latest.map(|p| p.number)
        } else {
            None
        };
        details.push(RunProgressDetail {
            run: run.clone(),
            issue,
            local,
            prs,
            has_merged_same_repo_pr,
            evidence,
            from_pr,
            done,
            unverified: false,
            reason: None,
            story_counts: StoryCounts::default(),
            closed_unbuilt: false,
        });
    }

    let mut close_errors = Vec::new();
    for (_, handle) in views.into_values() {
        if let Some(h) = handle {
            if let Err(e) = ports.close_base_source(&h) {
                close_errors.push(cause_text(&e, &[]));
            }
        }
    }
    if let Some(err) = loop_err {
        return Err(err);
    }
    if !close_errors.is_empty() {
        return Err(format!(
            "Could not release the base-source view: {}",
            close_errors.join("; ")
        ));
    }

    let all_counts: Vec<StoryCounts> = details
        .iter()
        .map(|d| compute_counts(&d.run.stories, &details))
        .collect();
    for (detail, sc) in details.iter_mut().zip(all_counts) {
        detail.story_counts = sc;
        let active_local = detail
            .local
            .as_ref()
            .is_some_and(|l| matches!(l.state.as_str(), "running" | "waiting"));
        let has_open_pr = detail.prs.iter().any(|pr| pr.state == "OPEN");
        let has_merged_pr =
            detail.has_merged_same_repo_pr || detail.prs.iter().any(|pr| pr.state == "MERGED");
        let is_closed = detail
            .issue
            .as_ref()
            .and_then(|i| i.state.as_deref())
            .is_some_and(|s| s.eq_ignore_ascii_case("CLOSED"));
        let stories_incomplete =
            detail.story_counts.total == 0 || detail.story_counts.pass < detail.story_counts.total;
        let has_planned_stories = if !detail.unverified
            && !detail.done
            && !active_local
            && !has_open_pr
            && !has_merged_pr
            && is_closed
            && stories_incomplete
        {
            let bb = detail
                .local
                .as_ref()
                .and_then(|l| l.base_branch.as_deref())
                .unwrap_or(&effective_base);
            planned_story_files_present(ports, cwd, bb, &docs.product, &detail.run)
        } else {
            false
        };
        detail.closed_unbuilt = !detail.unverified
            && !detail.done
            && !active_local
            && !has_open_pr
            && !has_merged_pr
            && is_closed
            && stories_incomplete
            && !has_planned_stories;
    }

    let mut dedup_warn = Vec::new();
    let mut seen_w = HashSet::new();
    for w in warning {
        if seen_w.insert(w.clone()) {
            dedup_warn.push(w);
        }
    }
    drop(lookup);
    let waves = compute_product_waves(&docs.product.runs);
    let mut prog = ProductProgress {
        docs,
        map_text,
        plan_text,
        details,
        ready: Vec::new(),
        local_runs,
        repo,
        base_branch: effective_base,
        base_sha,
        waves,
        bases: bases_order,
        warnings: dedup_warn,
        plan_ready,
        target_bound,
    };
    let ready: Vec<String> = prog
        .details
        .iter()
        .filter(|d| !d.unverified && (d.issue.is_none() || d.closed_unbuilt))
        .filter(|d| prog.needs_for(&d.run).is_empty())
        .map(|d| d.run.run.clone())
        .collect();
    prog.ready = ready;

    Ok(prog)
}

pub(crate) fn fetch_pull_requests(
    ports: &dyn ProductPorts,
    cwd: &Path,
    repository: &str,
    issue_number: u64,
    local: Option<&LocalRunRecord>,
    run: &str,
    warnings: &mut Vec<String>,
) -> Result<(Vec<PullRequestRecord>, bool), String> {
    let mut numbers: Vec<u64> = Vec::new();
    let mut seen = HashSet::new();
    if let Some(loc) = local {
        for pr in &loc.prs {
            if pr.number >= 1 && seen.insert(pr.number) {
                numbers.push(pr.number);
            }
        }
    }
    let mut page = 1usize;
    loop {
        let events = ports.timeline_page(cwd, repository, issue_number, page, PAGE_SIZE)?;
        if events.len() > PAGE_SIZE {
            return Err(format!(
                "GitHub returned an invalid timeline for issue #{issue_number}."
            ));
        }
        for ev in &events {
            if ev.get("event").and_then(Value::as_str) != Some("cross-referenced") {
                continue;
            }
            if let Some(url) = ev
                .get("source")
                .and_then(|s| s.get("issue"))
                .and_then(|i| i.get("pull_request"))
                .and_then(|p| p.get("html_url"))
                .and_then(Value::as_str)
            {
                let n = canonical_github_url(url, repository, "pull", None);
                if n > 0 && seen.insert(n) {
                    numbers.push(n);
                }
            }
        }
        if events.len() < PAGE_SIZE {
            break;
        }
        page += 1;
    }

    let mut fetched = ports.fetch_pull_requests_batch(cwd, repository, &numbers);
    let mut prs = Vec::new();
    let mut has_merged_same_repo = false;
    for num in numbers {
        let pr = match fetched.remove(&num) {
            Some(res) => res?,
            None => ports.pull_request(cwd, repository, num)?,
        };
        let ok = eligible_pr(
            &pr,
            num,
            repository,
            run,
            local,
            warnings,
            Some(issue_number),
        );
        if pr.state == "MERGED"
            && (ok
                || (same_repo_pr(&pr, num, repository)
                    && !foreign_product_marker_only(&pr.body, run)))
        {
            has_merged_same_repo = true;
        }
        if ok {
            prs.push(pr);
        }
    }
    Ok((prs, has_merged_same_repo))
}

fn metadata_mode(meta: &std::fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0o644
    }
}
