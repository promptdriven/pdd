// Prompt: prompts/cli/migration-plan.prompt.md

//! Packages of the same repository, such as `@acme/pricing` in `packages/pricing`. A workspace
//! lists its folders in `workspaces` of a `package.json`, or in `pnpm-workspace.yaml`. An import
//! of such a package runs local code, so it is resolved like Node does: through `exports`, then
//! `main`, then `index`.

use super::tsconfig::{glob_regex, join_dir, strip_jsonc};
use serde_json::Value;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

pub struct Workspaces<'a> {
    file_set: &'a BTreeSet<&'a str>,
    read: &'a dyn Fn(&str) -> Option<String>,
    /// Package name → its folder and `package.json`.
    packages: OnceCell<BTreeMap<String, (String, Value)>>,
}

/// Where an import of a workspace package points.
pub struct WorkspaceTarget {
    /// The package's folder.
    pub dir: String,
    /// The file it names, or `None` when `exports` has no such entry.
    pub base: Option<String>,
}

fn dir_of(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

impl<'a> Workspaces<'a> {
    pub fn new(file_set: &'a BTreeSet<&'a str>, read: &'a dyn Fn(&str) -> Option<String>) -> Self {
        Self {
            file_set,
            read,
            packages: OnceCell::new(),
        }
    }

    /// The target of `spec` when it names a workspace package. `require` picks the CommonJS entry.
    pub fn resolve(&self, spec: &str, require: bool) -> Option<WorkspaceTarget> {
        let packages = self.packages.get_or_init(|| self.load());
        let slashes = if spec.starts_with('@') { 2 } else { 1 };
        let name = spec.splitn(slashes + 1, '/').take(slashes);
        let name = name.collect::<Vec<_>>().join("/");
        let (dir, package) = packages.get(&name)?;
        let subpath = format!(".{}", &spec[name.len()..]);
        let entry = match package.get("exports") {
            Some(exports) => exported_path(exports, &subpath, require),
            None if subpath == "." => {
                let main = package.get("main").and_then(Value::as_str);
                Some(main.unwrap_or("./index").to_string())
            }
            None => Some(subpath),
        };
        Some(WorkspaceTarget {
            dir: dir.clone(),
            base: entry.and_then(|entry| join_dir(dir, entry.trim_end_matches('/'))),
        })
    }

    fn json(&self, path: &str) -> Option<Value> {
        serde_json::from_str(&strip_jsonc(&(self.read)(path)?)).ok()
    }

    fn load(&self) -> BTreeMap<String, (String, Value)> {
        let mut manifests: BTreeMap<&str, Value> = BTreeMap::new();
        let mut folders: Vec<(String, bool)> = Vec::new();
        for path in self
            .file_set
            .iter()
            .filter(|p| !p.contains("node_modules/"))
        {
            let dir = dir_of(path);
            let mut patterns: Vec<String> = Vec::new();
            match path.rsplit('/').next() {
                Some("package.json") => {
                    let Some(package) = self.json(path) else {
                        continue;
                    };
                    let list = match package.get("workspaces") {
                        Some(Value::Object(o)) => o.get("packages"),
                        other => other,
                    };
                    if let Some(list) = list.and_then(Value::as_array) {
                        patterns.extend(list.iter().filter_map(|v| v.as_str().map(str::to_string)));
                    }
                    manifests.insert(dir, package);
                }
                Some("pnpm-workspace.yaml") => {
                    patterns.extend(pnpm_packages(&(self.read)(path).unwrap_or_default()));
                }
                _ => continue,
            }
            for pattern in patterns {
                let exclude = pattern.starts_with('!');
                if let Some(folder) = join_dir(dir, pattern.trim_start_matches('!')) {
                    folders.push((folder, exclude));
                }
            }
        }
        let rules: Vec<_> = folders
            .iter()
            .filter_map(|(folder, exclude)| Some((glob_regex(folder)?, *exclude)))
            .collect();
        manifests
            .into_iter()
            .filter(|(dir, _)| {
                let hit = |wanted| {
                    rules
                        .iter()
                        .any(|(re, ex)| *ex == wanted && re.is_match(dir))
                };
                hit(false) && !hit(true)
            })
            .filter_map(|(dir, package)| {
                let name = package.get("name")?.as_str()?.to_string();
                Some((name, (dir.to_string(), package)))
            })
            .collect()
    }
}

/// The `packages:` list of a `pnpm-workspace.yaml`.
fn pnpm_packages(text: &str) -> Vec<String> {
    text.lines()
        .skip_while(|line| line.trim_end() != "packages:")
        .skip(1)
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map_while(|line| line.strip_prefix('-'))
        .map(|item| {
            let item = item.split(" #").next().unwrap_or(item);
            item.trim().trim_matches(['\'', '"']).to_string()
        })
        .collect()
}

/// The file that `exports` gives for a subpath such as `.` or `./money`.
fn exported_path(exports: &Value, subpath: &str, require: bool) -> Option<String> {
    let by_path = exports
        .as_object()
        .filter(|o| o.keys().any(|key| key.starts_with('.')));
    let Some(entries) = by_path else {
        return (subpath == ".").then(|| condition(exports, require))?;
    };
    if let Some(entry) = entries.get(subpath) {
        return condition(entry, require);
    }
    // The pattern with the longest text before its `*` wins.
    let (star, entry) = entries
        .iter()
        .filter_map(|(key, entry)| {
            let (pre, post) = key.split_once('*')?;
            let star = subpath.strip_prefix(pre)?.strip_suffix(post)?;
            Some((pre.len(), star, entry))
        })
        .max_by_key(|(len, ..)| *len)
        .map(|(_, star, entry)| (star, entry))?;
    Some(condition(entry, require)?.replace('*', star))
}

/// The first condition Node would pick, in the order written.
fn condition(entry: &Value, require: bool) -> Option<String> {
    match entry {
        Value::String(path) => Some(path.clone()),
        Value::Array(list) => list.iter().find_map(|item| condition(item, require)),
        Value::Object(conditions) => conditions.iter().find_map(|(name, item)| {
            let kind = if require { "require" } else { "import" };
            (matches!(name.as_str(), "node" | "default" | "module-sync") || name == kind)
                .then(|| condition(item, require))?
        }),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn exports_pick_the_entry_node_picks() {
        let exports = json!({
            ".": { "types": "./index.d.ts", "require": "./index.cjs", "import": "./index.js" },
            "./money/*": "./src/money/*.js",
            "./money/tax": { "default": "./src/tax.js" }
        });
        let get = |sub: &str, require| exported_path(&exports, sub, require);
        assert_eq!(get(".", false).as_deref(), Some("./index.js"));
        assert_eq!(get(".", true).as_deref(), Some("./index.cjs"));
        assert_eq!(
            get("./money/vat", false).as_deref(),
            Some("./src/money/vat.js")
        );
        assert_eq!(get("./money/tax", false).as_deref(), Some("./src/tax.js"));
        assert_eq!(get("./secret", false), None);
        assert_eq!(
            exported_path(&json!("./a.js"), ".", false).as_deref(),
            Some("./a.js")
        );
        assert_eq!(exported_path(&json!("./a.js"), "./b", false), None);
    }

    #[test]
    fn reads_the_pnpm_package_list() {
        let text = "# shop\npackages:\n  - 'packages/*'\n\n  - apps/web # site\n  - \"!packages/old\"\ncatalog:\n  - no\n";
        assert_eq!(
            pnpm_packages(text),
            ["packages/*", "apps/web", "!packages/old"]
        );
    }
}
