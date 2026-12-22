// Prompt: prompts/cli/migration-plan.prompt.md

//! Path aliases from `tsconfig.json`: `compilerOptions.baseUrl` and `compilerOptions.paths`,
//! following `extends` to other files in the repository. With these, `@/lib/pricing` resolves
//! to the local file it names instead of counting as an outside package.

use super::js::join_relative;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// The alias settings that apply to one `tsconfig.json`, after `extends`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TsPaths {
    /// The folder that `baseUrl` names, relative to the repository root ("" is the root).
    pub base_url: Option<String>,
    /// Patterns in the order written, each with its targets.
    pub paths: Vec<(String, Vec<String>)>,
    /// The folder `paths` targets are relative to: `baseUrl` when set, else the folder of the
    /// file that set `paths`.
    pub paths_dir: String,
    /// Every config file read, the file itself and the files it extends.
    pub files: Vec<String>,
    /// Why a config file could not be read, if one could not.
    pub error: Option<String>,
}

/// How an alias resolved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Alias {
    /// No `paths` pattern matches and there is no `baseUrl`.
    None,
    /// A `paths` pattern matched: the base paths to try as files, in order. A miss is an
    /// unresolved import, because the config says the name is local.
    Paths(Vec<String>),
    /// No pattern matched; the name under `baseUrl`. A miss means an outside package.
    BaseUrl(String),
}

/// Reads and caches the `tsconfig.json` that applies to each folder.
pub struct TsConfigs<'a> {
    file_set: &'a BTreeSet<&'a str>,
    read: &'a dyn Fn(&str) -> Option<String>,
    nearest: RefCell<BTreeMap<String, Option<String>>>,
    loaded: RefCell<BTreeMap<String, TsPaths>>,
}

fn dir_of(path: &str) -> &str {
    path.rsplit_once('/').map(|(d, _)| d).unwrap_or("")
}

/// Joins a relative path onto a folder and removes `.` and `..` parts.
fn join_dir(dir: &str, rel: &str) -> Option<String> {
    if dir.is_empty() {
        join_relative("x", rel)
    } else {
        join_relative(&format!("{dir}/x"), rel)
    }
}

impl<'a> TsConfigs<'a> {
    pub fn new(file_set: &'a BTreeSet<&'a str>, read: &'a dyn Fn(&str) -> Option<String>) -> Self {
        Self {
            file_set,
            read,
            nearest: RefCell::new(BTreeMap::new()),
            loaded: RefCell::new(BTreeMap::new()),
        }
    }

    /// The nearest `tsconfig.json` at or above the folder of `file`.
    pub fn nearest(&self, file: &str) -> Option<String> {
        let dir = dir_of(file).to_string();
        if let Some(found) = self.nearest.borrow().get(&dir) {
            return found.clone();
        }
        let mut parts: Vec<&str> = if dir.is_empty() {
            Vec::new()
        } else {
            dir.split('/').collect()
        };
        let found = loop {
            let candidate = if parts.is_empty() {
                "tsconfig.json".to_string()
            } else {
                format!("{}/tsconfig.json", parts.join("/"))
            };
            if self.file_set.contains(candidate.as_str()) {
                break Some(candidate);
            }
            if parts.pop().is_none() {
                break None;
            }
        };
        self.nearest.borrow_mut().insert(dir, found.clone());
        found
    }

    /// The alias settings for the config that applies to `file`.
    pub fn for_file(&self, file: &str) -> Option<TsPaths> {
        let config = self.nearest(file)?;
        if let Some(done) = self.loaded.borrow().get(&config) {
            return Some(done.clone());
        }
        let mut out = TsPaths::default();
        self.load(&config, &mut out, 0);
        self.loaded.borrow_mut().insert(config, out.clone());
        Some(out)
    }

    /// Reads `path`, its `extends` first, so the child's settings win.
    fn load(&self, path: &str, out: &mut TsPaths, depth: usize) {
        if depth > 8 || out.files.iter().any(|f| f == path) {
            return;
        }
        out.files.push(path.to_string());
        let Some(text) = (self.read)(path) else {
            out.error = Some(format!("{path} could not be read."));
            return;
        };
        let value: serde_json::Value = match serde_json::from_str(&strip_jsonc(&text)) {
            Ok(v) => v,
            Err(e) => {
                out.error = Some(format!("{path} is not valid JSON: {e}."));
                return;
            }
        };
        let dir = dir_of(path);
        let parents: Vec<&str> = match value.get("extends") {
            Some(serde_json::Value::String(s)) => vec![s.as_str()],
            Some(serde_json::Value::Array(a)) => a.iter().filter_map(|v| v.as_str()).collect(),
            _ => Vec::new(),
        };
        for parent in parents {
            // Only files in the repository: a package such as `@tsconfig/node22` is not read.
            if !(parent.starts_with('.') || parent.starts_with('/')) {
                continue;
            }
            let Some(mut target) = join_dir(dir, parent) else {
                continue;
            };
            if !target.ends_with(".json") && !self.file_set.contains(target.as_str()) {
                target.push_str(".json");
            }
            if self.file_set.contains(target.as_str()) {
                self.load(&target, out, depth + 1);
            } else {
                out.error = Some(format!(
                    "{path} extends {parent}, which is not in the repository."
                ));
            }
        }
        let Some(options) = value.get("compilerOptions") else {
            return;
        };
        if let Some(base) = options.get("baseUrl").and_then(|v| v.as_str()) {
            out.base_url = join_dir(dir, base).or(Some(String::new()));
            if let Some(b) = &out.base_url {
                out.paths_dir = b.clone();
            }
        }
        if let Some(paths) = options.get("paths").and_then(|v| v.as_object()) {
            out.paths = paths
                .iter()
                .map(|(pattern, targets)| {
                    let targets = targets
                        .as_array()
                        .map(|a| {
                            a.iter()
                                .filter_map(|t| t.as_str().map(str::to_string))
                                .collect()
                        })
                        .unwrap_or_default();
                    (pattern.clone(), targets)
                })
                .collect();
            if out.base_url.is_none() {
                out.paths_dir = dir.to_string();
            }
        }
    }
}

impl TsPaths {
    /// The base paths a bare name may name. `paths` comes first: the pattern with the longest
    /// text before its `*` wins, and an exact pattern beats any `*`. Then `baseUrl`.
    pub fn resolve(&self, spec: &str) -> Alias {
        let mut best: Option<(usize, &str, &[String])> = None;
        for (pattern, targets) in &self.paths {
            let (score, star) = match pattern.split_once('*') {
                None if pattern == spec => (usize::MAX, ""),
                None => continue,
                Some((pre, post)) => {
                    if spec.len() < pre.len() + post.len()
                        || !spec.starts_with(pre)
                        || !spec.ends_with(post)
                    {
                        continue;
                    }
                    (pre.len(), &spec[pre.len()..spec.len() - post.len()])
                }
            };
            if best.is_none_or(|(s, _, _)| score > s) {
                best = Some((score, star, targets.as_slice()));
            }
        }
        if let Some((_, star, targets)) = best {
            return Alias::Paths(
                targets
                    .iter()
                    .filter_map(|t| join_dir(&self.paths_dir, &t.replacen('*', star, 1)))
                    .collect(),
            );
        }
        match &self.base_url {
            Some(base) => join_dir(base, spec)
                .map(Alias::BaseUrl)
                .unwrap_or(Alias::None),
            None => Alias::None,
        }
    }
}

/// `tsconfig.json` allows comments and trailing commas. Removes both, outside strings.
pub fn strip_jsonc(text: &str) -> String {
    let b = text.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == b'"' {
            let from = i;
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(b.len());
            out.extend_from_slice(&b[from..i]);
        } else if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if c == b'/' && b.get(i + 1) == Some(&b'*') {
            i += 2;
            while i < b.len() && !(b[i] == b'*' && b.get(i + 1) == Some(&b'/')) {
                i += 1;
            }
            i = (i + 2).min(b.len());
        } else if c == b',' {
            let mut j = i + 1;
            while j < b.len() && b[j].is_ascii_whitespace() {
                j += 1;
            }
            // A comment between the comma and the bracket is removed on a later pass.
            if !matches!(b.get(j), Some(b'}') | Some(b']')) {
                out.push(c);
            }
            i += 1;
        } else {
            out.push(c);
            i += 1;
        }
    }
    let once = String::from_utf8(out).unwrap_or_default();
    if once.len() == text.len() {
        once
    } else {
        strip_jsonc(&once)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strips_comments_and_trailing_commas_but_not_strings() {
        let got = strip_jsonc("{ // c\n \"a\": \"x//y\", /* b */ \"b\": [1, 2,], }");
        let v: serde_json::Value = serde_json::from_str(&got).expect(&got);
        assert_eq!(v["a"], "x//y");
        assert_eq!(v["b"], serde_json::json!([1, 2]));
    }

    #[test]
    fn longest_prefix_wins_and_base_url_is_the_fallback() {
        let p = TsPaths {
            base_url: Some("app".into()),
            paths: vec![
                ("@/*".into(), vec!["src/*".into()]),
                ("@/lib/*".into(), vec!["lib/*".into(), "vendor/*".into()]),
                ("config".into(), vec!["./config/main".into()]),
            ],
            paths_dir: "app".into(),
            ..TsPaths::default()
        };
        assert_eq!(
            p.resolve("@/lib/x"),
            Alias::Paths(vec!["app/lib/x".into(), "app/vendor/x".into()])
        );
        assert_eq!(p.resolve("@/y"), Alias::Paths(vec!["app/src/y".into()]));
        assert_eq!(
            p.resolve("config"),
            Alias::Paths(vec!["app/config/main".into()])
        );
        assert_eq!(p.resolve("util/z"), Alias::BaseUrl("app/util/z".into()));
    }
}
