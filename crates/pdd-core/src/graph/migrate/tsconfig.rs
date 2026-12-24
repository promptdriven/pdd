// Prompt: prompts/cli/migration-plan.prompt.md

//! Path aliases from `tsconfig.json`: `compilerOptions.baseUrl` and `compilerOptions.paths`,
//! following `extends` to other files in the repository. With these, `@/lib/pricing` resolves
//! to the local file it names instead of counting as an outside package. A folder without a
//! `tsconfig.json` may have a `jsconfig.json`. A `tsconfig.json` that only lists `references`, as
//! Vite writes it, hands each file to the referenced config that includes it.

use super::js::join_relative;
use regex::Regex;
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
    /// `files`, `include` and `exclude` as paths from the repository root.
    pub listed: Option<Vec<String>>,
    pub include: Option<Vec<String>>,
    pub exclude: Vec<String>,
    /// The configs that `references` names.
    pub references: Vec<String>,
}

/// How an alias resolved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Alias {
    /// No `paths` pattern matches and there is no `baseUrl`.
    None,
    /// A `paths` pattern matched: the base paths to try as files, in order. A miss is an
    /// unresolved import, because the config says the name is local.
    Paths(Vec<String>),
    /// Only the catch-all pattern `*` matched. A miss means an outside package.
    Any(Vec<String>),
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
pub(super) fn join_dir(dir: &str, rel: &str) -> Option<String> {
    if dir.is_empty() {
        join_relative("x", rel)
    } else {
        join_relative(&format!("{dir}/x"), rel)
    }
}

/// Matches a path against a pattern with `*`, `?` and `**/`. A pattern for a folder, such as `src`,
/// matches the folder itself.
pub(super) fn glob_regex(pattern: &str) -> Option<Regex> {
    let mut out = String::from("^");
    let mut rest = pattern;
    while let Some(c) = rest.chars().next() {
        let (piece, used) = if rest.starts_with("**/") {
            ("(?:[^/]+/)*".to_string(), 3)
        } else if rest.starts_with("**") {
            (".*".to_string(), 2)
        } else if c == '*' {
            ("[^/]*".to_string(), 1)
        } else if c == '?' {
            ("[^/]".to_string(), 1)
        } else {
            (regex::escape(&c.to_string()), c.len_utf8())
        };
        out.push_str(&piece);
        rest = &rest[used..];
    }
    out.push('$');
    Regex::new(&out).ok()
}

/// Whether `file` matches a pattern of `include` or `exclude`, where a folder covers its files.
fn covers(pattern: &str, file: &str) -> bool {
    let pattern = pattern.trim_end_matches('/');
    pattern.is_empty()
        || [pattern.to_string(), format!("{pattern}/**")]
            .iter()
            .any(|p| glob_regex(p).is_some_and(|re| re.is_match(file)))
}

/// A path in a config: `${configDir}` is the folder of the config that extends the others.
fn config_path(dir: &str, root_dir: &str, path: &str) -> Option<String> {
    match path.strip_prefix("${configDir}") {
        Some(rest) => join_dir(root_dir, &format!("./{}", rest.trim_start_matches('/'))),
        None => join_dir(dir, path),
    }
    .or_else(|| (!path.contains("..")).then(String::new))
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

    /// The nearest `tsconfig.json`, or else `jsconfig.json`, at or above the folder of `file`.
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
            let found = ["tsconfig.json", "jsconfig.json"].iter().find_map(|name| {
                let path = join_dir(&parts.join("/"), name)?;
                self.file_set.contains(path.as_str()).then_some(path)
            });
            if found.is_some() {
                break found;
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
        let nearest = self.nearest(file)?;
        let config = self.config(&nearest);
        if config.references.is_empty() || config.includes(dir_of(&nearest), file) {
            return Some(config);
        }
        let mut chosen = config.references.iter().find_map(|path| {
            let referenced = self.config(path);
            referenced
                .includes(dir_of(path), file)
                .then_some(referenced)
        });
        // The config that lists the references decided this, so it is a build input too.
        if let Some(chosen) = &mut chosen {
            chosen.files.insert(0, nearest);
        }
        chosen.or(Some(config))
    }

    fn config(&self, path: &str) -> TsPaths {
        if let Some(done) = self.loaded.borrow().get(path) {
            return done.clone();
        }
        let mut out = TsPaths::default();
        self.load(path, dir_of(path), &mut out, 0);
        self.loaded
            .borrow_mut()
            .insert(path.to_string(), out.clone());
        out
    }

    /// Reads `path`, its `extends` first, so the child's settings win.
    fn load(&self, path: &str, root_dir: &str, out: &mut TsPaths, depth: usize) {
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
                self.load(&target, root_dir, out, depth + 1);
            } else {
                out.error = Some(format!(
                    "{path} extends {parent}, which is not in the repository."
                ));
            }
        }
        let list = |key: &str| {
            value.get(key).and_then(|v| v.as_array()).map(|items| {
                let paths = items.iter().filter_map(|item| item.as_str());
                paths
                    .filter_map(|path| config_path(dir, root_dir, path))
                    .collect::<Vec<_>>()
            })
        };
        out.listed = list("files").or(out.listed.take());
        out.include = list("include").or(out.include.take());
        out.exclude = list("exclude").unwrap_or(std::mem::take(&mut out.exclude));
        // `references` is never inherited.
        out.references = value
            .get("references")
            .and_then(|v| v.as_array())
            .map(|items| {
                let paths = items.iter().filter_map(|item| item.get("path")?.as_str());
                paths
                    .filter_map(|path| join_dir(dir, path))
                    .map(|path| match path.ends_with(".json") {
                        true => path,
                        false => format!("{path}/tsconfig.json"),
                    })
                    .filter(|path| self.file_set.contains(path.as_str()))
                    .collect()
            })
            .unwrap_or_default();
        let Some(options) = value.get("compilerOptions") else {
            return;
        };
        if let Some(base) = options.get("baseUrl").and_then(|v| v.as_str()) {
            out.base_url = config_path(dir, root_dir, base).or(Some(String::new()));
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
                                .filter_map(|t| t.as_str())
                                .map(|t| match t.strip_prefix("${configDir}/") {
                                    // A leading `/` is the repository root.
                                    Some(rest) => format!("/{root_dir}/{rest}"),
                                    None => t.to_string(),
                                })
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
    /// Whether this config is for `file`: it is in `files`, or in `include` and not in `exclude`.
    /// Without either list, a config covers its whole folder.
    fn includes(&self, dir: &str, file: &str) -> bool {
        if let Some(listed) = &self.listed {
            if listed.iter().any(|path| path == file) {
                return true;
            }
        }
        let included = match (&self.include, &self.listed) {
            (Some(include), _) => include.iter().any(|pattern| covers(pattern, file)),
            (None, Some(_)) => false,
            (None, None) => covers(dir, file),
        };
        included && !self.exclude.iter().any(|pattern| covers(pattern, file))
    }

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
            let bases = targets
                .iter()
                .filter_map(|t| join_dir(&self.paths_dir, &t.replacen('*', star, 1)))
                .collect();
            return if star == spec {
                Alias::Any(bases)
            } else {
                Alias::Paths(bases)
            };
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
    let text = text.trim_start_matches('\u{feff}');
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
