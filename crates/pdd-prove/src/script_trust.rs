//! Trust checks for scripts that verify commands run: which repo scripts and
//! package.json scripts a command references, and whether the change under
//! proof edited them (#3971).

use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, split_null_tokens};
use pdd_infra::test_paths::is_test_target_file;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeSet, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const NPM_BUILTIN_SUBCMDS: &[&str] = &[
    "install", "i", "ci", "exec", "dlx", "add", "remove", "rm", "update", "up", "publish", "pack",
    "version", "audit", "list", "ls", "outdated", "config", "cache", "whoami", "login", "logout",
    "info", "view", "init", "create", "link", "unlink", "prune", "dedupe", "why", "explain",
    "help", "run",
];

fn extract_referenced_npm_scripts(commands: &[&str]) -> Vec<String> {
    let mut names: BTreeSet<String> = ["test", "pretest", "posttest"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    for cmd in commands {
        names.extend(invoked_npm_scripts(cmd));
    }
    names.into_iter().collect()
}

/// Package scripts that `cmd` runs through npm, pnpm or yarn, with their
/// `pre`/`post` hooks.
fn invoked_npm_scripts(cmd: &str) -> BTreeSet<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"(?:^|[;&|]\s*)(?:npm|pnpm|yarn)\s+(?:run\s+)?([A-Za-z0-9_.:-]+)").expect("re")
    });
    let mut names = BTreeSet::new();
    if cmd.trim().is_empty() {
        return names;
    }
    for cap in re.captures_iter(cmd) {
        let token = &cap[1];
        if token.starts_with('-') || NPM_BUILTIN_SUBCMDS.contains(&token) {
            continue;
        }
        let script = if token == "t" || token == "tst" {
            "test"
        } else {
            token
        };
        names.insert(script.to_string());
        names.insert(format!("pre{script}"));
        names.insert(format!("post{script}"));
    }
    names
}

/// `scripts` of the working-tree package.json, if any.
pub(crate) fn working_tree_package_scripts(root: &Path) -> Option<serde_json::Map<String, Value>> {
    let text = read_safe_utf8(root, "package.json", DEFAULT_MAX_FILE_BYTES)?;
    let val: Value = serde_json::from_str(&text).ok()?;
    val.get("scripts").and_then(Value::as_object).cloned()
}

/// Bodies of the package scripts `cmd` runs, followed transitively through
/// nested `npm run` calls (#3971). An unchanged `npm test` can still execute
/// an edited script that its package.json body names.
fn npm_script_bodies(cmd: &str, scripts: Option<&serde_json::Map<String, Value>>) -> Vec<String> {
    let Some(scripts) = scripts else {
        return Vec::new();
    };
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut bodies = Vec::new();
    let mut queue = vec![cmd.to_string()];
    while let Some(c) = queue.pop() {
        for name in invoked_npm_scripts(&c) {
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(body) = scripts.get(&name).and_then(Value::as_str) {
                bodies.push(body.to_string());
                queue.push(body.to_string());
            }
        }
    }
    bodies
}

/// `cmd` plus the package script bodies it runs.
pub(crate) fn command_with_npm_bodies(
    cmd: &str,
    scripts: Option<&serde_json::Map<String, Value>>,
) -> Vec<String> {
    let mut all = vec![cmd.to_string()];
    all.extend(npm_script_bodies(cmd, scripts));
    all
}

/// Unquoted shell operators that separate tokens in a command.
const SHELL_OPERATORS: &str = ";&|()<>`";

pub(crate) fn extract_referenced_repo_scripts(commands: &[&str]) -> Vec<String> {
    static TOK_RE: OnceLock<Regex> = OnceLock::new();
    static IMP_EQ_RE: OnceLock<Regex> = OnceLock::new();
    static SCRIPT_EXT_RE: OnceLock<Regex> = OnceLock::new();
    static DIR_PREFIX_RE: OnceLock<Regex> = OnceLock::new();

    // Shell operators and grouping (`; && || | ( ) < > \``) are their own tokens,
    // so a script name next to them (`sh scripts/a.sh;`) is still found (#3971).
    let tok_re = TOK_RE.get_or_init(|| {
        Regex::new(r"'[^']*'|\x22[^\x22]*\x22|[;&|()<>`]+|[^'\x22\s;&|()<>`]+").expect("re")
    });
    let imp_eq_re =
        IMP_EQ_RE.get_or_init(|| Regex::new(r"^(?:--import|--require)=([^=]+)$").expect("re"));
    let script_ext_re = SCRIPT_EXT_RE
        .get_or_init(|| Regex::new(r"(?i)\.(?:[cm]?js|[cm]?ts|sh|bash|py|rb|pl)$").expect("re"));
    let dir_prefix_re =
        DIR_PREFIX_RE.get_or_init(|| Regex::new(r"^(?:scripts|tools|bin)/").expect("re"));

    let mut refs = BTreeSet::new();
    for cmd in commands {
        if cmd.trim().is_empty() {
            continue;
        }
        let mut expecting_import_path = false;
        for m in tok_re.find_iter(cmd) {
            let raw = m.as_str();
            // Quoted text is literal: punctuation inside quotes is part of the
            // name. Only unquoted shell operators separate tokens.
            let tok = match raw
                .strip_prefix('\'')
                .and_then(|s| s.strip_suffix('\''))
                .or_else(|| raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')))
            {
                Some(quoted) => quoted,
                None if raw.chars().all(|c| SHELL_OPERATORS.contains(c)) => "",
                None => raw,
            };
            if tok.is_empty() {
                expecting_import_path = false;
                continue;
            }
            if matches!(tok, "--import" | "-r" | "--require") {
                expecting_import_path = true;
                continue;
            }
            let (candidate, is_import_arg) = if let Some(cap) = imp_eq_re.captures(tok) {
                (cap.get(1).map(|m| m.as_str()).unwrap_or(""), true)
            } else {
                (tok, expecting_import_path)
            };
            expecting_import_path = false;
            if matches!(candidate, "./gradlew" | "gradlew") {
                refs.insert("gradlew".to_string());
                continue;
            }
            if candidate.starts_with('-') || candidate.contains("://") || candidate.contains('*') {
                continue;
            }
            if !is_import_arg
                && !script_ext_re.is_match(candidate)
                && !candidate.starts_with("./")
                && !candidate.starts_with("scripts/")
                && !candidate.starts_with("tools/")
            {
                continue;
            }
            let norm_slashes = candidate.replace('\\', "/");
            let mut norm = norm_slashes.as_str();
            while let Some(rest) = norm.strip_prefix("./") {
                norm = rest;
            }
            if norm.is_empty()
                || norm.starts_with('/')
                || norm.starts_with("..")
                || norm.contains("/../")
            {
                continue;
            }
            if !is_import_arg && is_test_target_file(norm) {
                continue;
            }
            if script_ext_re.is_match(norm) || is_import_arg || dir_prefix_re.is_match(norm) {
                refs.insert(norm.to_string());
            }
        }
    }
    refs.into_iter().collect()
}

pub(crate) fn detect_untrusted_referenced_script_edits(
    root: &Path,
    base_sha: &str,
    commands: &[&str],
    touched_files: &[String],
) -> Vec<String> {
    let refs = extract_referenced_repo_scripts(commands);
    if refs.is_empty() {
        return Vec::new();
    }
    let touched_set: HashSet<String> = touched_files
        .iter()
        .map(|f| {
            let s = f.replace('\\', "/");
            let mut slice = s.as_str();
            while let Some(rest) = slice.strip_prefix("./") {
                slice = rest;
            }
            slice.to_string()
        })
        .collect();
    let mut changed = BTreeSet::new();
    for r in refs {
        if touched_set.contains(&r) {
            changed.insert(r);
            continue;
        }
        let diff = git_exec(root, &["diff", "--name-only", "-z", base_sha, "--", &r]);
        if diff.ok() && !split_null_tokens(&diff.stdout_utf8()).is_empty() {
            changed.insert(r);
            continue;
        }
        let untracked = git_exec(
            root,
            &["ls-files", "--others", "--exclude-standard", "-z", "--", &r],
        );
        if untracked.ok() && !split_null_tokens(&untracked.stdout_utf8()).is_empty() {
            changed.insert(r);
        }
    }
    changed.into_iter().collect()
}

pub(crate) fn detect_untrusted_package_test_script_edits(
    root: &Path,
    base_sha: &str,
    commands: &[&str],
) -> Vec<String> {
    let base_res = git_exec(root, &["show", &format!("{base_sha}:package.json")]);
    let base_raw = if base_res.ok() {
        Some(base_res.stdout_utf8())
    } else {
        None
    };
    let wt_raw = read_safe_utf8(root, "package.json", DEFAULT_MAX_FILE_BYTES);
    if base_raw == wt_raw {
        return Vec::new();
    }
    let parse_scripts = |raw: Option<&str>| -> Result<Option<serde_json::Map<String, Value>>, ()> {
        let Some(text) = raw else {
            return Ok(None);
        };
        let val: Value = serde_json::from_str(text).map_err(|_| ())?;
        Ok(val.get("scripts").and_then(Value::as_object).cloned())
    };
    let Ok(base_scripts) = parse_scripts(base_raw.as_deref()) else {
        return vec!["package.json".to_string()];
    };
    let Ok(wt_scripts) = parse_scripts(wt_raw.as_deref()) else {
        return vec!["package.json".to_string()];
    };

    let mut changed = Vec::new();
    for name in extract_referenced_npm_scripts(commands) {
        let b_val = base_scripts
            .as_ref()
            .and_then(|m| m.get(&name))
            .and_then(Value::as_str);
        let w_val = wt_scripts
            .as_ref()
            .and_then(|m| m.get(&name))
            .and_then(Value::as_str);
        if b_val != w_val {
            changed.push(format!("scripts.{name}"));
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::{extract_referenced_repo_scripts, npm_script_bodies};
    use serde_json::{json, Value};

    #[test]
    fn referenced_scripts_are_found_next_to_shell_punctuation() {
        for cmd in [
            "sh scripts/check.sh;",
            "sh scripts/check.sh&&echo ok",
            "sh scripts/check.sh || true",
            "sh scripts/check.sh|tee log",
            "(sh scripts/check.sh)",
            "echo $(sh scripts/check.sh)",
            "sh 'scripts/check.sh';",
            "sh \"scripts/check.sh\")",
            "sh `echo` scripts/check.sh>out",
        ] {
            assert_eq!(
                extract_referenced_repo_scripts(&[cmd]),
                vec!["scripts/check.sh".to_string()],
                "{cmd}"
            );
        }
        assert_eq!(
            extract_referenced_repo_scripts(&["node --import ./tools/setup.mjs;node t.js"]),
            vec!["t.js".to_string(), "tools/setup.mjs".to_string()]
        );
    }

    #[test]
    fn quoted_punctuation_stays_part_of_the_script_name() {
        assert_eq!(
            extract_referenced_repo_scripts(&["sh 'scripts/check.sh;'"]),
            vec!["scripts/check.sh;".to_string()]
        );
        assert_eq!(
            extract_referenced_repo_scripts(&["sh \"scripts/a&b.sh\" && echo ok"]),
            vec!["scripts/a&b.sh".to_string()]
        );
        // Unquoted operators still separate tokens.
        assert_eq!(
            extract_referenced_repo_scripts(&["sh scripts/check.sh;echo"]),
            vec!["scripts/check.sh".to_string()]
        );
    }

    #[test]
    fn npm_script_bodies_follow_nested_runs_and_hooks() {
        let pkg: Value = json!({
            "test": "npm run unit",
            "pretest": "sh scripts/pre.sh",
            "unit": "sh scripts/check.sh",
            "loop": "npm run loop",
            "other": "sh scripts/other.sh"
        });
        let scripts = pkg.as_object();
        let mut bodies = npm_script_bodies("npm test", scripts);
        bodies.sort();
        assert_eq!(
            bodies,
            vec!["npm run unit", "sh scripts/check.sh", "sh scripts/pre.sh"]
        );
        let refs: Vec<&str> = bodies.iter().map(String::as_str).collect();
        assert_eq!(
            extract_referenced_repo_scripts(&refs),
            vec!["scripts/check.sh".to_string(), "scripts/pre.sh".to_string()]
        );
        // A self-referencing script terminates.
        assert_eq!(
            npm_script_bodies("npm run loop", scripts),
            vec!["npm run loop"]
        );
        // Commands that do not call a package manager add nothing.
        assert!(npm_script_bodies("sh scripts/check.sh", scripts).is_empty());
        assert!(npm_script_bodies("npm test", None).is_empty());
    }
}
