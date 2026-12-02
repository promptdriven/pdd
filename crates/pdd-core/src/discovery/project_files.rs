use crate::discovery::markdown_refs::ClosureMemo;
use crate::discovery::preflight::{prompt_refusal, prompt_schema_refusals, PreflightCache};
use crate::discovery::{
    discover_project, prompt_markdown_targets, read_prompt, DiscoveredStory, OrphanTest,
    PreflightProblem,
};
use pdd_infra::git::git_root;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;

#[derive(Debug, Clone, Serialize)]
pub struct ProjectPromptRow {
    path: String,
    has_interface: Option<bool>,
    native_only: bool,
    stories: Vec<String>,
    tests: Vec<String>,
    references: Vec<String>,
    refusals: Vec<PreflightProblem>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProjectStoryRow {
    path: String,
    title: Option<String>,
    tests: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProjectTestRow {
    path: String,
    files: Vec<String>,
    stories: Vec<String>,
    prompts: Vec<String>,
    refusals: Vec<PreflightProblem>,
}

impl ProjectTestRow {
    pub fn path(&self) -> &str {
        &self.path
    }
    pub fn stories(&self) -> &[String] {
        &self.stories
    }
    pub fn refusals(&self) -> &[PreflightProblem] {
        &self.refusals
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ProjectFilesView {
    schema_version: &'static str,
    prompts: Vec<ProjectPromptRow>,
    stories: Vec<ProjectStoryRow>,
    tests: Vec<ProjectTestRow>,
    orphans: Vec<OrphanTest>,
    refusals: Vec<PreflightProblem>,
    warnings: Vec<String>,
}

impl ProjectFilesView {
    pub fn prompts(&self) -> &[ProjectPromptRow] {
        &self.prompts
    }

    pub fn stories(&self) -> &[ProjectStoryRow] {
        &self.stories
    }

    pub fn tests(&self) -> &[ProjectTestRow] {
        &self.tests
    }

    pub fn orphans(&self) -> &[OrphanTest] {
        &self.orphans
    }

    pub fn refusals(&self) -> &[PreflightProblem] {
        &self.refusals
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }
}

fn problem_key_json(p: &PreflightProblem) -> String {
    serde_json::to_string(&[p.path(), p.code(), p.section(), p.message()])
        .unwrap_or_else(|_| format!("{}:{}:{}:{}", p.path(), p.code(), p.section(), p.message()))
}

fn unique_problems_ordered(problems: Vec<PreflightProblem>) -> Vec<PreflightProblem> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(problems.len());
    for p in problems {
        if seen.insert(problem_key_json(&p)) {
            out.push(p);
        }
    }
    out
}

fn unique_problems_sorted(problems: Vec<PreflightProblem>) -> Vec<PreflightProblem> {
    let mut keyed: Vec<(String, PreflightProblem)> = Vec::with_capacity(problems.len());
    let mut seen = HashSet::new();
    for p in problems {
        let key = problem_key_json(&p);
        if seen.insert(key.clone()) {
            keyed.push((key, p));
        }
    }
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    keyed.into_iter().map(|(_, p)| p).collect()
}

pub fn inspect_project_files(root: &Path) -> Result<ProjectFilesView, (i32, String)> {
    inspect_project_files_with_fixtures(root, true)
}

pub fn inspect_project_files_with_fixtures(
    root: &Path,
    exclude_fixture_projects: bool,
) -> Result<ProjectFilesView, (i32, String)> {
    let found = discover_project(root, exclude_fixture_projects)
        .map_err(|e| (e.exit_code(), e.message().to_string()))?;
    let mut cache = PreflightCache::default();
    let mut prompt_edges: HashMap<String, Vec<String>> = HashMap::new();
    let mut failures: HashMap<String, PreflightProblem> = HashMap::new();
    let mut warnings: Vec<String> = found.warnings().to_vec();

    // Seed shared file cache with already-read Story texts so tests never re-read them from disk.
    let mut file_cache: HashMap<String, Option<Arc<str>>> = found
        .story_texts()
        .iter()
        .map(|(k, v)| (k.clone(), Some(Arc::clone(v))))
        .collect();

    let mut prompt_paths: Vec<String> = found
        .discovery_visible()
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    prompt_paths.sort();

    let ensure_prompt =
        |path: &str,
         cache: &mut PreflightCache,
         failures: &mut HashMap<String, PreflightProblem>,
         file_cache: &mut HashMap<String, Option<Arc<str>>>| {
            if cache.contains_prompt(path) || failures.contains_key(path) {
                return;
            }
            if !path.ends_with(".prompt.md") || !found.visible_set().contains(path) {
                let _ = cache.load_prompt(root, found.visible_set(), path, found.workspace());
                return;
            }
            match read_prompt(root, found.visible_set(), path, found.workspace()) {
                Ok(pr) => {
                    file_cache.insert(path.to_string(), Some(Arc::from(pr.text())));
                    cache.insert_prompt(path.to_string(), pr);
                }
                Err(problem) => {
                    failures.insert(path.to_string(), problem.clone());
                    cache.insert_failure(path.to_string(), problem);
                }
            }
        };

    for p in &prompt_paths {
        ensure_prompt(p, &mut cache, &mut failures, &mut file_cache);
    }

    let mut reach = |start: &str,
                     visited: &mut BTreeSet<String>,
                     cache: &mut PreflightCache,
                     file_cache: &mut HashMap<String, Option<Arc<str>>>| {
        let mut stack = vec![start.to_string()];
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur.clone()) {
                continue;
            }
            ensure_prompt(&cur, cache, &mut failures, file_cache);
            if !prompt_edges.contains_key(&cur) {
                let mut edges = Vec::new();
                if let Some(pr) = cache.get_prompt_ok(&cur) {
                    if let Some(obj) = pr.interface_obj() {
                        if let Some(calls) = obj.get("calls").and_then(Value::as_array) {
                            for call in calls {
                                if let Some(target) = call
                                    .as_object()
                                    .and_then(|c| c.get("target"))
                                    .and_then(Value::as_str)
                                {
                                    edges.push(target.to_string());
                                }
                            }
                        }
                    }
                    if pr.block_count() == 0 {
                        edges.extend(prompt_markdown_targets(
                            pr.text(),
                            &cur,
                            found.visible_set(),
                        ));
                    }
                }
                prompt_edges.insert(cur.clone(), edges);
            }
            if let Some(edges) = prompt_edges.get(&cur) {
                for target in edges {
                    if !visited.contains(target) {
                        stack.push(target.clone());
                    }
                }
            }
        }
    };

    let mut closure_memo = ClosureMemo::default();
    let mut test_rows = Vec::with_capacity(found.tests().len());
    for test in found.tests() {
        let streamed = found.inspect_test_streaming_with_cache(
            test,
            &mut file_cache,
            &mut closure_memo,
            &mut cache,
        );
        let mut reached = BTreeSet::new();
        for ep in streamed.entry_paths() {
            reach(ep, &mut reached, &mut cache, &mut file_cache);
        }
        let refusals = streamed.refusals().to_vec();
        warnings.extend(streamed.warnings().iter().cloned());
        let stories: Vec<String> = test
            .story_paths()
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        test_rows.push(ProjectTestRow {
            path: test.path().to_string(),
            files: test.files().to_vec(),
            stories,
            prompts: reached.into_iter().collect(),
            refusals,
        });
    }

    let mut tests_by_prompt: HashMap<&str, Vec<usize>> = HashMap::new();
    let mut tests_by_story: HashMap<&str, Vec<usize>> = HashMap::new();
    for (idx, row) in test_rows.iter().enumerate() {
        for p in &row.prompts {
            tests_by_prompt.entry(p.as_str()).or_default().push(idx);
        }
        for s in &row.stories {
            tests_by_story.entry(s.as_str()).or_default().push(idx);
        }
    }

    let mut prompt_rows = Vec::with_capacity(prompt_paths.len());
    for path in &prompt_paths {
        let user_indices = tests_by_prompt
            .get(path.as_str())
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let mut refusals = Vec::new();
        let (has_interface, native_only, references) = if let Some(fail) = failures.get(path) {
            refusals.push(fail.clone());
            (None, false, Vec::new())
        } else if let Some(pr) = cache.get_prompt_ok(path) {
            if pr.error() != Some("interface-missing") {
                if let Some(freshness) = prompt_refusal(&pr, "interface") {
                    refusals.push(freshness.with_path(path));
                }
            }
            match prompt_schema_refusals(
                root,
                found.visible_set(),
                found.workspace(),
                path,
                &mut cache,
                true,
                None,
            ) {
                Ok(issues) => refusals.extend(issues),
                Err(prob) => refusals.push(prob.with_path(path)),
            }
            (
                Some(pr.block_count() == 1),
                pr.native_only(),
                pr.references().to_vec(),
            )
        } else {
            (None, false, Vec::new())
        };
        let stories: Vec<String> = user_indices
            .iter()
            .flat_map(|&idx| test_rows[idx].stories.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let tests: Vec<String> = user_indices
            .iter()
            .map(|&idx| test_rows[idx].path.clone())
            .collect();
        prompt_rows.push(ProjectPromptRow {
            path: path.clone(),
            has_interface,
            native_only,
            stories,
            tests,
            references,
            refusals: unique_problems_ordered(refusals),
        });
    }

    let stories: Vec<ProjectStoryRow> = found
        .stories()
        .iter()
        .map(|story: &DiscoveredStory| {
            let matched_files: Vec<String> = tests_by_story
                .get(story.path())
                .map(Vec::as_slice)
                .unwrap_or(&[])
                .iter()
                .flat_map(|&idx| test_rows[idx].files.iter().cloned())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            ProjectStoryRow {
                path: story.path().to_string(),
                title: story.title().map(String::from),
                tests: matched_files,
            }
        })
        .collect();

    let mut all_refusals = Vec::new();
    for p in &prompt_rows {
        all_refusals.extend(p.refusals.iter().cloned());
    }
    for t in &test_rows {
        all_refusals.extend(t.refusals.iter().cloned());
    }
    let refusals = unique_problems_sorted(all_refusals);

    let mut seen_warnings = BTreeSet::new();
    let dedup_warnings: Vec<String> = warnings
        .into_iter()
        .filter(|w| seen_warnings.insert(w.clone()))
        .collect();

    Ok(ProjectFilesView {
        schema_version: "pdd.files.v1",
        prompts: prompt_rows,
        stories,
        tests: test_rows,
        orphans: found.orphans().to_vec(),
        refusals,
        warnings: dedup_warnings,
    })
}

pub fn format_project_files_text(view: &ProjectFilesView) -> Vec<String> {
    let mut lines = Vec::new();
    for prompt in &view.prompts {
        let tag = if prompt.has_interface.is_none() {
            " (unreadable)"
        } else if prompt.native_only {
            " (native-only)"
        } else {
            ""
        };
        lines.push(format!("Prompt: {}{tag}", prompt.path));
    }
    for story in &view.stories {
        let tests_str = if story.tests.is_empty() {
            "none".to_string()
        } else {
            story.tests.join(", ")
        };
        lines.push(format!("Story: {}; tests: {tests_str}", story.path));
    }
    for test in &view.tests {
        lines.push(format!(
            "Test: {}; Stories: {}; prompts: {}",
            test.files.join(", "),
            test.stories.join(", "),
            test.prompts.join(", ")
        ));
    }
    for orphan in &view.orphans {
        lines.push(orphan.line().to_string());
    }
    for problem in &view.refusals {
        lines.push(format!(
            "{}: {} {} {}",
            problem.path(),
            problem.code(),
            problem.section(),
            problem.message()
        ));
    }
    for w in &view.warnings {
        lines.push(w.clone());
    }
    lines
}

pub fn run_project_files(cwd: &Path, json: bool) -> i32 {
    let Some(root) = git_root(cwd) else {
        write_stderr_safe("pdd files works in a Git repository.\n");
        return 2;
    };
    let view = match inspect_project_files(&root) {
        Ok(v) => v,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    if json {
        let encoded = format!(
            "{}\n",
            serde_json::to_string(&view).unwrap_or_else(|_| "{}".to_string())
        );
        let _ = write_stdout_epipe_safe(&encoded);
        return 0;
    }
    for line in format_project_files_text(&view) {
        if !write_stdout_epipe_safe(&format!("{line}\n")) {
            break;
        }
    }
    0
}
