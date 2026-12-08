// Prompt: prompts/cli/formal-verify.prompt.md

//! Statically attributable stages of a trusted `verify.formal_command`.

use super::{formal_test_file_re, js_ext_re};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::test_paths::is_test_owned_path_match;
use regex::Regex;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::OnceLock;

#[derive(Clone, Copy)]
pub(super) enum Separator {
    Always,
    OnSuccess,
}

pub(super) struct Stage {
    pub command: String,
    pub after: Separator,
    pub runner: &'static str,
    pub tests: Vec<String>,
    pub reports: Vec<(String, String)>,
    pub isolated: Vec<(String, String)>,
}

fn literal_word(raw: &str) -> String {
    static PART: OnceLock<Regex> = OnceLock::new();
    let part = PART.get_or_init(|| Regex::new(r#"'([^']*)'|"([^"]*)"|[^'"]+"#).unwrap());
    let mut word = String::new();
    for cap in part.captures_iter(raw) {
        word.push_str(
            cap.get(1)
                .or_else(|| cap.get(2))
                .unwrap_or_else(|| cap.get(0).unwrap())
                .as_str(),
        );
    }
    word
}

pub(super) fn resolve(root: &Path, command: &str, repo_files: &[String]) -> Option<Vec<Stage>> {
    static TOKEN: OnceLock<Regex> = OnceLock::new();
    // Shell expansion, redirections, comments, and control flow are deliberately opaque.
    // Literal quoted arguments may contain separators or Gradle wildcard selectors.
    let token = TOKEN.get_or_init(|| {
        Regex::new(r#"&&|;|\n|[ \t]+|(?:[\w./:=@,+%!-]+|'[^']*'|"[^"$\\`]*")+"#).unwrap()
    });
    let mut stages = Vec::new();
    let mut start = 0;
    let mut end = 0;
    let mut words = Vec::new();
    let mut after = Separator::Always;
    for m in token.find_iter(command) {
        if m.start() != end {
            return None;
        }
        end = m.end();
        match m.as_str() {
            "&&" | ";" | "\n" => {
                if !words.is_empty() {
                    stages.push(resolve_stage(
                        root,
                        command[start..m.start()].trim(),
                        after,
                        &words,
                        repo_files,
                    )?);
                    words.clear();
                    after = if m.as_str() == "&&" {
                        Separator::OnSuccess
                    } else {
                        Separator::Always
                    };
                } else if m.as_str() != "\n" {
                    return None;
                }
                start = end;
            }
            s if s.trim().is_empty() => {}
            s => words.push(s),
        }
    }
    if end != command.len() {
        return None;
    }
    if !words.is_empty() {
        stages.push(resolve_stage(
            root,
            command[start..].trim(),
            after,
            &words,
            repo_files,
        )?);
    } else if matches!(after, Separator::OnSuccess) {
        return None;
    }
    (!stages.is_empty()).then_some(stages)
}

fn format_words_with_insertion(
    words: &[&str],
    excluded: Option<&[bool]>,
    keep: Option<std::ops::Range<usize>>,
    insert: Option<(usize, &str)>,
) -> String {
    let mut parts = Vec::with_capacity(words.len() + usize::from(insert.is_some()));
    for (i, word) in words.iter().enumerate() {
        if let Some((pos, extra)) = insert {
            if i == pos {
                parts.push(extra);
            }
        }
        if excluded.is_none_or(|ex| !ex[i] || keep.as_ref().is_some_and(|r| r.contains(&i))) {
            parts.push(*word);
        }
    }
    if let Some((pos, extra)) = insert {
        if pos >= words.len() {
            parts.push(extra);
        }
    }
    parts.join(" ")
}

fn resolve_stage(
    root: &Path,
    command: &str,
    after: Separator,
    words: &[&str],
    repo_files: &[String],
) -> Option<Stage> {
    let argv: Vec<_> = words.iter().map(|word| literal_word(word)).collect();
    let first = argv.iter().position(|arg| {
        !arg.split_once('=')
            .is_some_and(|(key, _)| matches!(key, "PYTHONPATH" | "PYTHONDONTWRITEBYTECODE" | "CI"))
    })?;
    let (bin, args) = argv[first..].split_first()?;
    let mut reports = Vec::new();
    let mut selections = Vec::new();
    let mut insert_word = None;
    let (runner, tests) = match (bin.as_str(), args) {
        ("python" | "python3", [module, runner, args @ ..]) if module == "-m" => {
            match runner.as_str() {
                "unittest" | "pytest" => {
                    let unittest = runner == "unittest";
                    let (positions, tests) = python_tests(root, args, repo_files, unittest)?;
                    selections.extend(positions.into_iter().map(|i| (first + 3 + i, 1)));
                    (if unittest { "unittest" } else { "pytest" }, tests)
                }
                _ => return None,
            }
        }
        ("pytest", args) => {
            let (positions, tests) = python_tests(root, args, repo_files, false)?;
            selections.extend(positions.into_iter().map(|i| (first + 1 + i, 1)));
            ("pytest", tests)
        }
        ("node", args) => {
            let options = args
                .iter()
                .take_while(|arg| arg.starts_with('-') && arg.as_str() != "--");
            let option_count = options.clone().count();
            if !options.clone().any(|arg| arg == "--test")
                || !options.clone().all(|arg| {
                    matches!(
                        arg.as_str(),
                        "--test" | "--test-reporter=tap" | "--test-reporter=spec"
                    )
                })
            {
                return None;
            }
            if !options
                .clone()
                .any(|arg| arg.starts_with("--test-reporter="))
            {
                // Node 22+/24+ defaults to the spec reporter (including non-TTY on Node 24+).
                // Pass --test-reporter=tap when no reporter flag is specified for uniform TAP v13.
                insert_word = Some((first + 1 + option_count, "--test-reporter=tap"));
            }
            let start =
                option_count + usize::from(args.get(option_count).is_some_and(|arg| arg == "--"));
            selections.extend((start..args.len()).map(|i| (first + 1 + i, 1)));
            let tests = args[start..]
                .iter()
                .map(|arg| {
                    let file = literal_test_path(arg)?;
                    js_ext_re().is_match(file).then(|| file.to_string())
                })
                .collect::<Option<Vec<_>>>()?;
            ("node:test", tests)
        }
        ("cargo", [verb, args @ ..]) if verb == "test" => {
            selections.extend(
                args.iter()
                    .enumerate()
                    .filter(|(_, arg)| arg.as_str() == "--test")
                    .map(|(i, _)| (first + 2 + i, 2)),
            );
            (
                "cargo",
                super::imports::cargo_test_targets(root, args, repo_files)?,
            )
        }
        ("gradle" | "./gradlew", args) => {
            let targets = gradle_tests(root, args, repo_files)?;
            let (tests, xml): (Vec<_>, Vec<_>) = targets.into_iter().unzip();
            reports = xml;
            ("gradle", tests)
        }
        _ => return None,
    };
    if tests.is_empty()
        || !tests.iter().all(|file| {
            repo_files.binary_search(file).is_ok()
                && read_safe_utf8(root, file, DEFAULT_MAX_FILE_BYTES).is_some()
        })
    {
        return None;
    }
    let stage_command = if insert_word.is_some() {
        format_words_with_insertion(words, None, None, insert_word)
    } else {
        command.to_string()
    };
    let isolated = if selections.len() > 1 {
        let mut excluded = vec![false; words.len()];
        for (start, len) in &selections {
            excluded[*start..*start + *len].fill(true);
        }
        selections
            .into_iter()
            .zip(&tests)
            .map(|((start, len), file)| {
                let command = format_words_with_insertion(
                    words,
                    Some(&excluded),
                    Some(start..start + len),
                    insert_word,
                );
                (command, file.clone())
            })
            .collect()
    } else {
        Vec::new()
    };
    Some(Stage {
        command: stage_command,
        after,
        runner,
        tests,
        reports,
        isolated,
    })
}

fn literal_test_path(arg: &str) -> Option<&str> {
    let file = arg.strip_prefix("./").unwrap_or(arg);
    (is_canonical_repo_path(file)
        && !file.contains(['*', '?', '[', ']', ':'])
        && (formal_test_file_re().is_match(file) || is_test_owned_path_match(file)))
    .then_some(file)
}

fn operands<'a>(args: &'a [String], flags: &[&str]) -> Option<Vec<(usize, &'a str)>> {
    let mut literal = false;
    let mut targets = Vec::new();
    for (index, arg) in args.iter().map(String::as_str).enumerate() {
        if literal || !arg.starts_with('-') {
            targets.push((index, arg));
        } else if arg == "--" {
            literal = true;
        } else if !flags.contains(&arg) {
            return None;
        }
    }
    Some(targets)
}

fn python_tests(
    root: &Path,
    args: &[String],
    repo_files: &[String],
    unittest: bool,
) -> Option<(Vec<usize>, Vec<String>)> {
    let flags: &[_] = if unittest {
        &["-v", "--verbose", "-q", "--quiet", "-f", "--failfast"]
    } else {
        &[
            "-v",
            "--verbose",
            "-q",
            "--quiet",
            "-x",
            "--exitfirst",
            "-vv",
        ]
    };
    let resolve = |arg: &str| {
        let path = if unittest {
            arg
        } else {
            arg.split_once("::").map_or(arg, |(file, _)| file)
        };
        let file = if let Some(file) = literal_test_path(path).filter(|p| p.ends_with(".py")) {
            file.to_string()
        } else {
            if !unittest
                || !arg.split('.').all(|part| {
                    !part.is_empty() && part.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                })
            {
                return None;
            }
            // unittest accepts module, module.Class and module.Class.method.
            let mut module = arg;
            loop {
                let file = format!("{}.py", module.replace('.', "/"));
                if repo_files.binary_search(&file).is_ok() {
                    literal_test_path(&file)?;
                    break file;
                }
                module = module.rsplit_once('.')?.0;
            }
        };
        // Python imports a package in preference to the same-named module.
        // unittest converts file operands to imports as well.
        if unittest {
            let module = file.strip_suffix(".py")?;
            if root.join(module).exists() {
                return None;
            }
            let mut parent = Path::new(module).parent();
            while let Some(dir) = parent.filter(|dir| !dir.as_os_str().is_empty()) {
                let init = dir.join("__init__.py");
                read_safe_utf8(root, init.to_str()?, DEFAULT_MAX_FILE_BYTES)?;
                parent = dir.parent();
            }
        }
        Some(file)
    };
    operands(args, flags)?
        .into_iter()
        .map(|(index, arg)| Some((index, resolve(arg)?)))
        .collect::<Option<Vec<_>>>()
        .map(|targets| targets.into_iter().unzip())
}

fn gradle_tests(
    root: &Path,
    args: &[String],
    repo_files: &[String],
) -> Option<BTreeMap<String, (String, String)>> {
    static TASK: OnceLock<Regex> = OnceLock::new();
    let task_re = TASK.get_or_init(|| {
        Regex::new(r"^(?::(?:[A-Za-z0-9_-]+:)*)?test(?:[A-Z][A-Za-z0-9]*)?$").unwrap()
    });
    let mut task = None;
    let mut targets = BTreeMap::new();
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--no-daemon" | "--offline" | "--console=plain" | "--rerun-tasks" | "--info" => {}
            "--tests" => {
                let (project, name, has_selector) = task.as_mut()?;
                let selector = args.next()?;
                let selector = Regex::new(&format!(
                    "^{}$",
                    regex::escape(selector).replace(r"\*", ".*")
                ))
                .ok()?;
                let prefix = format!("{project}src/test/");
                let mut matched = false;
                for file in repo_files.iter().filter(|file| file.starts_with(&prefix)) {
                    let Some(class) = super::imports::jvm_source_class(root, file) else {
                        continue;
                    };
                    if let Some(simple) = class.rsplit('.').next() {
                        if selector.is_match(&class) || selector.is_match(simple) {
                            targets.insert(
                                file.clone(),
                                (
                                    format!("{project}build/test-results/{name}/TEST-{class}.xml"),
                                    class,
                                ),
                            );
                            matched = true;
                        }
                    }
                }
                if !matched {
                    return None;
                }
                *has_selector = true;
            }
            name if task_re.is_match(name) => {
                if task.as_ref().is_some_and(|(_, _, selected)| !selected) {
                    return None;
                }
                let (project, name) = name.rsplit_once(':').unwrap_or(("", name));
                let project = if project.trim_start_matches(':').is_empty() {
                    String::new()
                } else {
                    format!("{}/", project.trim_start_matches(':').replace(':', "/"))
                };
                task = Some((project, name, false));
            }
            _ => return None,
        }
    }
    task.filter(|(_, _, selected)| *selected)?;
    let mut reports = std::collections::BTreeSet::new();
    targets
        .values()
        .all(|(report, _)| reports.insert(report))
        .then_some(targets)
}
