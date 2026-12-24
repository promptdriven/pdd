// Prompt: prompts/cli/referenced-contract-cap.prompt.md

use super::contract_sections::{format_bytes, MarkdownSections};
use super::markdown_refs::is_navigation_screen;
use super::operations::{extract_interface_operations, unfenced_prose};
use super::PreflightProblem;
use crate::prompt_meta::interface_blocks;
use crate::workspace::WorkspacePolicy;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::{
    is_canonical_repo_path, is_secret_path, join_posix, posix_basename, posix_dirname,
};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;
use std::sync::{Arc, LazyLock};

const CAP: usize = 65_536;
pub const CONTRACT_CAP_REFUSAL: &str = "referenced-contract-cap-exceeded";
static LINK: LazyLock<Regex> = LazyLock::new(|| re(r"\[[^\]]*\]\(([^)]+)\)"));
static SCHEMA: LazyLock<Regex> =
    LazyLock::new(|| re(r##""\$contract"\s*:\s*"([^"#]+\.(?:md|json)(?:#[^"]*)?)""##));
static ALIAS: LazyLock<Regex> = LazyLock::new(|| {
    re(r"(contracts/[A-Za-z0-9_./-]+\.md#[A-Za-z0-9](?:[A-Za-z0-9_.-]*[A-Za-z0-9_-])?)")
});
static BARE: LazyLock<Regex> = LazyLock::new(|| re(r"(contracts/[A-Za-z0-9_./-]+\.md)"));
static PASCAL: LazyLock<Regex> =
    LazyLock::new(|| re(r"(?m)^#{1,4}\s+`?([A-Z][a-z0-9]+[A-Z][A-Za-z0-9]*)`?\s*$"));
static PDD_INTERFACE: LazyLock<Regex> =
    LazyLock::new(|| re(r"(?is)<pdd-interface\b[^>]*>(.*?)</pdd-interface\s*>"));
static TRAILING_SPACES: LazyLock<Regex> = LazyLock::new(|| re(r"(?m)[ \t]+(?:\r?$)"));
static BLANK_LINES: LazyLock<Regex> = LazyLock::new(|| re(r"\n{3,}"));
static EXECUTABLE: LazyLock<Regex> = LazyLock::new(|| {
    re(
        r"(?im)^ {0,3}##[ \t]+(?:public[ \t]+)?(?:operations?(?:[ \t]+(?:and|&)[ \t]+ports)?|commands?|controls?|routes?|triggers?|port[ \t]+bindings|external[ \t]+ports|screen[ \t]+state|shared[ \t]+state)(?:[ \t]+#+)?[ \t]*$|^###[ \t]+`[a-z][a-z0-9_-]*`[ \t]*$|^-[ \t]+\*\*(?:required[ \t]+)?input\b|^own[ \t]+\S+|<summary\b[^>]*>\s*Inputs,\s*outputs\s*&(?:amp;)?\s*dependencies\s*</summary\s*>",
    )
});

fn re(pattern: &str) -> Regex {
    Regex::new(pattern).expect("contract reference pattern")
}

fn strip_interface(text: &str) -> String {
    let mut clean = String::new();
    let mut offset = 0;
    for block in interface_blocks(text) {
        clean.push_str(&text[offset..block.full_start()]);
        offset = block.full_end();
    }
    clean.push_str(&text[offset..]);
    let clean = PDD_INTERFACE.replace_all(&clean, "");
    // Keep the CR in CRLF when stripping horizontal space.
    let clean = TRAILING_SPACES.replace_all(
        &clean,
        |m: &regex::Captures| if m[0].ends_with('\r') { "\r" } else { "" },
    );
    let clean = BLANK_LINES.replace_all(&clean, "\n\n");
    let clean = clean.trim();
    if clean.is_empty() {
        text.trim().to_owned()
    } else {
        clean.to_owned()
    }
}

fn is_inline_policy(raw: &str, clean: &str) -> bool {
    let blocks = interface_blocks(raw);
    let interface = if let Some(block) = blocks.first() {
        serde_json::from_str::<Value>(&raw[block.json_start()..block.json_end()]).ok()
    } else {
        PDD_INTERFACE
            .captures(raw)
            .and_then(|m| serde_json::from_str::<Value>(&m[1]).ok())
            .map(|iface| {
                iface
                    .get("runtime")
                    .filter(|value| value.is_object())
                    .cloned()
                    .unwrap_or(iface)
            })
    };
    if interface
        .as_ref()
        .and_then(|value| value.get("entries"))
        .and_then(Value::as_array)
        .is_some_and(|entries| !entries.is_empty())
    {
        return false;
    }
    let prose = unfenced_prose(clean);
    if EXECUTABLE.is_match(&prose) {
        return false;
    }
    extract_interface_operations(raw).is_empty()
}

#[derive(Default)]
struct Selection {
    whole: bool,
    allow_policy: bool,
    selectors: Vec<String>,
    pascal_only: Vec<String>,
}

struct Reference {
    path: String,
    fragment: Option<String>,
    allow_policy: bool,
    bare: bool,
}

fn resolve(
    from: &str,
    raw: &str,
    visible: &HashSet<String>,
    allow_policy: bool,
    nested: bool,
    bare: bool,
) -> Option<Reference> {
    let token = raw.split_whitespace().next()?.replace('\\', "/");
    if token.starts_with('/') || token.contains("://") {
        return None;
    }
    let (path, fragment) = token
        .split_once('#')
        .map_or((token.as_str(), None), |(p, f)| {
            (p, (!f.is_empty()).then(|| f.to_owned()))
        });
    let path = if path.is_empty()
        && nested
        && allow_policy
        && fragment.is_some()
        && !from.ends_with(".prompt.md")
    {
        from.to_owned()
    } else {
        if !path.ends_with(".md") && !path.ends_with(".json") {
            return None;
        }
        let dir = posix_dirname(from);
        let relative = (dir != ".").then(|| join_posix(dir, path));
        let found = relative.as_deref().into_iter().chain([path]).find(|path| {
            is_canonical_repo_path(path)
                && visible.contains(*path)
                && (!path.ends_with(".json") || path.starts_with("contracts/"))
        })?;
        found.to_owned()
    };
    Some(Reference {
        path,
        fragment,
        allow_policy,
        bare,
    })
}

fn word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn at_boundary(text: &str, needle: &str, is_word: impl Fn(u8) -> bool) -> bool {
    text.match_indices(needle).any(|(start, _)| {
        let bytes = text.as_bytes();
        (start == 0 || !is_word(bytes[start - 1]))
            && bytes.get(start + needle.len()).is_none_or(|b| !is_word(*b))
    })
}

fn references(
    link_text: &str,
    search_text: &str,
    from: &str,
    visible: &HashSet<String>,
    nested: bool,
) -> Vec<Reference> {
    let mut refs = Vec::new();
    for (pattern, body, link, bare) in [
        (&*LINK, link_text, true, false),
        (&*SCHEMA, search_text, false, false),
        (&*ALIAS, search_text, false, false),
        (&*BARE, search_text, false, true),
    ] {
        for m in pattern.captures_iter(body) {
            let target = m.get(1).unwrap();
            if (bare || std::ptr::eq(pattern, &*ALIAS)) && target.start() > 0 {
                let before = body.as_bytes()[target.start() - 1];
                if word(before) || b"./:-".contains(&before) {
                    continue;
                }
            }
            if bare
                && body
                    .as_bytes()
                    .get(target.end())
                    .is_some_and(|b| word(*b) || b"./#-".contains(b))
            {
                continue;
            }
            refs.extend(resolve(from, target.as_str(), visible, link, nested, bare));
        }
    }
    refs
}

struct IndexedContract {
    path: String,
    filename: String,
    stems: BTreeSet<String>,
    headings: Vec<String>,
}

#[derive(Default)]
pub(super) struct ContractCapCache {
    files: HashMap<String, Option<Arc<str>>>,
    index: Option<Vec<IndexedContract>>,
    problems: HashMap<String, Option<PreflightProblem>>,
}

impl ContractCapCache {
    pub(super) fn problem(
        &mut self,
        root: &Path,
        visible: &HashSet<String>,
        workspace: &WorkspacePolicy,
        path: &str,
        text: &str,
    ) -> Option<PreflightProblem> {
        if let Some(problem) = self.problems.get(path) {
            return problem.clone();
        }
        let mut budget = Budget::new(path, root, visible, workspace, self);
        budget.check(text);
        let problem = budget.refusal();
        self.problems.insert(path.to_owned(), problem.clone());
        problem
    }

    fn read(&mut self, root: &Path, workspace: &WorkspacePolicy, path: &str) -> Option<Arc<str>> {
        self.files
            .entry(path.to_owned())
            .or_insert_with(|| {
                if !workspace.allows(path) || is_secret_path(path) {
                    return None;
                }
                match read_regular_bytes(root, path, DEFAULT_MAX_FILE_BYTES, false) {
                    ReadStatus::Ok(bytes) => String::from_utf8(bytes).ok().map(Arc::from),
                    _ => None,
                }
            })
            .clone()
    }

    fn index(
        &mut self,
        root: &Path,
        visible: &HashSet<String>,
        workspace: &WorkspacePolicy,
    ) -> &[IndexedContract] {
        if self.index.is_none() {
            let paths: BTreeSet<_> = visible
                .iter()
                .filter(|p| {
                    p.starts_with("contracts/") && p.ends_with(".md") && !p.ends_with(".prompt.md")
                })
                .collect();
            let index = paths
                .into_iter()
                .filter_map(|path| {
                    let raw = self.read(root, workspace, path)?;
                    let filename = posix_basename(path).to_lowercase();
                    let stem = filename.strip_suffix(".md").unwrap_or(&filename);
                    let stems = if stem.len() >= 5 && stem.contains(['-', '_']) {
                        BTreeSet::from([
                            stem.to_owned(),
                            stem.replace('-', "_"),
                            stem.replace('_', "-"),
                        ])
                    } else {
                        BTreeSet::new()
                    };
                    Some(IndexedContract {
                        path: path.clone(),
                        filename,
                        stems,
                        headings: PASCAL
                            .captures_iter(&raw)
                            .map(|m| m[1].to_owned())
                            .collect(),
                    })
                })
                .collect();
            self.index = Some(index);
        }
        self.index.as_deref().unwrap_or_default()
    }
}

struct Budget<'a> {
    prompt: &'a str,
    root: &'a Path,
    visible: &'a HashSet<String>,
    workspace: &'a WorkspacePolicy,
    cache: &'a mut ContractCapCache,
    order: Vec<String>,
    selections: HashMap<String, Selection>,
    loaded: HashMap<String, usize>,
    omitted: Vec<(String, usize)>,
    omitted_paths: HashSet<String>,
    queue: VecDeque<(String, String)>,
    used: usize,
}

impl<'a> Budget<'a> {
    fn new(
        prompt: &'a str,
        root: &'a Path,
        visible: &'a HashSet<String>,
        workspace: &'a WorkspacePolicy,
        cache: &'a mut ContractCapCache,
    ) -> Self {
        Self {
            prompt,
            root,
            visible,
            workspace,
            cache,
            order: Vec::new(),
            selections: HashMap::new(),
            loaded: HashMap::new(),
            omitted: Vec::new(),
            omitted_paths: HashSet::new(),
            queue: VecDeque::new(),
            used: 0,
        }
    }

    fn selection(&mut self, path: String) -> &mut Selection {
        self.selections.entry(path.clone()).or_insert_with(|| {
            self.order.push(path);
            Selection::default()
        })
    }

    fn ignores_bare(&self, reference: &Reference) -> bool {
        reference.bare
            && self
                .selections
                .get(&reference.path)
                .is_some_and(|r| !r.selectors.is_empty())
    }

    fn register(&mut self, reference: Reference) {
        if reference.path == self.prompt {
            return;
        }
        let selection = self.selection(reference.path);
        selection.allow_policy |= reference.allow_policy;
        if let Some(fragment) = reference.fragment {
            if !selection.selectors.contains(&fragment) {
                selection.selectors.push(fragment);
            }
        } else {
            selection.whole = true;
        }
    }

    fn check(&mut self, raw: &str) {
        let clean = strip_interface(raw);
        let search = if raw == clean {
            clean.clone()
        } else {
            format!("{raw}\n{clean}")
        };
        for reference in references(&clean, &search, self.prompt, self.visible, false) {
            if !self.ignores_bare(&reference) {
                self.register(reference);
            }
        }
        let lower = search.to_lowercase();
        let token = |b| word(b) || b".-".contains(&b);
        let inferred: Vec<_> = self
            .cache
            .index(self.root, self.visible, self.workspace)
            .iter()
            .filter_map(|row| {
                if at_boundary(&lower, &row.filename, token)
                    || row
                        .stems
                        .iter()
                        .any(|stem| at_boundary(&lower, stem, token))
                {
                    return Some((row.path.clone(), Vec::new()));
                }
                let heads: Vec<_> = row
                    .headings
                    .iter()
                    .filter(|head| at_boundary(&search, head, word))
                    .cloned()
                    .collect();
                (!heads.is_empty()).then(|| (row.path.clone(), heads))
            })
            .collect();
        for (path, headings) in inferred {
            if headings.is_empty() {
                let reference = Reference {
                    path,
                    fragment: None,
                    allow_policy: false,
                    bare: true,
                };
                if !self.ignores_bare(&reference) {
                    self.register(reference);
                }
            } else {
                self.selection(path).pascal_only = headings;
            }
        }
        let direct = std::mem::take(&mut self.order);
        for path in direct {
            self.load(path);
        }
        while let Some((path, content)) = self.queue.pop_front() {
            self.follow(&path, &content);
        }
    }

    fn load(&mut self, path: String) {
        let selection = &self.selections[&path];
        let is_prompt = path.ends_with(".prompt.md");
        if is_prompt && !selection.allow_policy {
            return;
        }
        let Some(raw) = self.cache.read(self.root, self.workspace, &path) else {
            return;
        };
        let markdown = path.ends_with(".md");
        let clean = if markdown {
            strip_interface(&raw)
        } else {
            raw.trim().to_owned()
        };
        if clean.is_empty()
            || (is_prompt && (is_navigation_screen(&raw) || !is_inline_policy(&raw, &clean)))
        {
            return;
        }
        let selectors = if selection.selectors.is_empty() && self.used + clean.len() > CAP {
            &selection.pascal_only
        } else {
            &selection.selectors
        };
        let selected = (markdown && !selection.whole && !selectors.is_empty())
            .then(|| MarkdownSections::new(&clean).accounted_excerpt(&path, selectors))
            .flatten();
        let content = selected.unwrap_or(clean);
        let bytes = content.len();
        if self.used + bytes > CAP {
            self.omitted_paths.insert(path.clone());
            self.omitted.push((path, bytes));
            return;
        }
        self.used += bytes;
        self.loaded.insert(path.clone(), bytes);
        self.queue.push_back((path, content));
    }

    fn follow(&mut self, from: &str, content: &str) {
        let mut expanded = Vec::new();
        let refs: Vec<_> = references(content, content, from, self.visible, true)
            .into_iter()
            .filter(|reference| !self.ignores_bare(reference))
            .collect();
        for reference in refs {
            let path = &reference.path;
            if path == self.prompt || self.omitted_paths.contains(path) {
                continue;
            }
            if self.loaded.contains_key(path) {
                let selection = self.selections.get_mut(path).expect("loaded reference");
                if let Some(fragment) = reference.fragment {
                    if path.ends_with(".md")
                        && !selection.whole
                        && !selection.selectors.contains(&fragment)
                    {
                        selection.selectors.push(fragment.clone());
                        expanded.push((path.clone(), fragment));
                    }
                }
            } else {
                self.register(reference);
            }
        }
        for path in std::mem::take(&mut self.order) {
            self.load(path);
        }
        for (path, fragment) in expanded {
            if self.omitted_paths.contains(&path) || self.selections[&path].whole {
                continue;
            }
            let Some(raw) = self.cache.read(self.root, self.workspace, &path) else {
                continue;
            };
            let clean = strip_interface(&raw);
            let headings = MarkdownSections::new(&clean);
            let (promoted_whole, next_len) =
                match headings.accounted_excerpt(&path, &self.selections[&path].selectors) {
                    Some(next) => (false, next.len()),
                    None => {
                        self.selections
                            .get_mut(&path)
                            .expect("loaded reference")
                            .whole = true;
                        (true, clean.len())
                    }
                };
            let old_len = self.loaded[&path];
            let used = self.used - old_len + next_len;
            if used <= CAP {
                self.used = used;
                *self.loaded.get_mut(&path).expect("loaded reference") = next_len;
                let added = if promoted_whole {
                    Some(clean)
                } else {
                    headings.extract(&[fragment], false).text
                };
                if let Some(added) = added {
                    self.queue.push_back((path, added));
                }
            } else if promoted_whole {
                self.loaded.remove(&path);
                self.used -= old_len;
                self.omitted_paths.insert(path.clone());
                self.omitted.push((path, next_len));
            }
        }
    }

    fn refusal(&self) -> Option<PreflightProblem> {
        let (first, _) = self.omitted.first()?;
        let total = self.used + self.omitted.iter().map(|(_, size)| size).sum::<usize>();
        let mut omitted: Vec<_> = self
            .omitted
            .iter()
            .take(4)
            .map(|(path, size)| format!("{path} ({} B)", format_bytes(*size)))
            .collect();
        if self.omitted.len() > 4 {
            omitted.push(format!("+{} more", self.omitted.len() - 4));
        }
        let mut breakdown: Vec<_> = self
            .loaded
            .iter()
            .map(|(path, bytes)| (path, *bytes))
            .chain(self.omitted.iter().map(|(path, bytes)| (path, *bytes)))
            .collect();
        breakdown.sort_by(|(a, asize), (b, bsize)| bsize.cmp(asize).then_with(|| a.cmp(b)));
        let mut parts: Vec<_> = breakdown
            .iter()
            .take(8)
            .map(|(path, size)| format!("{path}: {} B", format_bytes(*size)))
            .collect();
        if breakdown.len() > 8 {
            parts.push(format!("+{} more", breakdown.len() - 8));
        }
        Some(PreflightProblem::new(self.prompt, CONTRACT_CAP_REFUSAL, "referenced contracts", format!(
            "Referenced contracts for {} total {} B, exceeding the {} B Hybrid frame cap; would omit: {}. Breakdown: {}.",
            self.prompt, format_bytes(total), format_bytes(CAP), omitted.join(", "), parts.join(", ")
        )).with_hint(format!("Link specific contract sections with #heading anchors (e.g. {first}#heading) or split oversized contracts so referenced content fits within {} bytes.", format_bytes(CAP))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    fn issue_4226_guide() -> String {
        format!(
            "# Project rules\n\n{}<a id=\"service-boundary\"></a>\n## Service scope\n\n{}\n### Small section\n\nTwo words.\n\n## Other notes\n\nEnd.\n",
            "Introductory text.\n".repeat(3700),
            "Required parent rule.\n".repeat(390),
        )
    }

    #[test]
    fn screen_links_cost_no_contract_bytes_or_transitive_contracts() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir(root.join("prompts")).unwrap();
        fs::create_dir(root.join("contracts")).unwrap();
        let contract = "contracts/large.md";
        let screen = "prompts/screen.prompt.md";
        let source = "prompts/home.prompt.md";
        let text = "# Home\n\n[Screen](screen.prompt.md)\n";
        fs::write(root.join(contract), "Contract content.\n".repeat(4_000)).unwrap();
        let visible = [screen.to_owned(), contract.to_owned()]
            .into_iter()
            .collect();
        let workspace = WorkspacePolicy::default();

        let content = "# Screen\n\n[Contract](../contracts/large.md)\n";
        for marker in [
            "---\nkind: screen\n---\n",
            "## Appearance\n\n![Screen](screen.ui.svg)\n\n",
            "",
        ] {
            fs::write(root.join(screen), format!("{marker}{content}")).unwrap();
            let mut cache = ContractCapCache::default();
            let result = cache.problem(root, &visible, &workspace, source, text);
            assert_eq!(
                result.is_none(),
                !marker.is_empty(),
                "{marker:?}: {result:?}"
            );
        }
    }

    #[test]
    fn partial_unmatched_fragments_fall_back_to_full_file_cap() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir_all(root.join("docs")).unwrap();
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::write(root.join("docs/guide.md"), issue_4226_guide()).unwrap();
        let visible: HashSet<String> = ["docs/guide.md".to_owned()].into_iter().collect();
        let workspace = WorkspacePolicy::default();
        let mut cache = ContractCapCache::default();

        for (name, fragments, expect_cap) in [
            ("alias", vec!["#service-boundary"], true),
            ("missing", vec!["#no-such-heading"], true),
            (
                "alias_then_child",
                vec!["#service-boundary", "#small-section"],
                true,
            ),
            (
                "child_then_alias",
                vec!["#small-section", "#service-boundary"],
                true,
            ),
            (
                "missing_then_child",
                vec!["#no-such-heading", "#small-section"],
                true,
            ),
            ("whole", vec![""], true),
            ("child", vec!["#small-section"], false),
            ("parent", vec!["#service-scope"], false),
            (
                "heading_then_child",
                vec!["#service-scope", "#small-section"],
                false,
            ),
        ] {
            let links: String = fragments
                .iter()
                .map(|frag| format!("- [Section](../docs/guide.md{frag})\n"))
                .collect();
            let text = format!("# Test\n\n## Dependencies\n\n{links}\n## Behavior\n\nOk.\n");
            let path = format!("prompts/{name}.prompt.md");
            let problem = cache.problem(root, &visible, &workspace, &path, &text);
            if expect_cap {
                let prob = problem.unwrap_or_else(|| panic!("{name}: expected cap refusal"));
                assert_eq!(prob.code(), CONTRACT_CAP_REFUSAL, "{name}");
                assert!(
                    prob.message().contains("78,997 B"),
                    "{name}: {}",
                    prob.message()
                );
            } else {
                assert!(problem.is_none(), "{name}: unexpected {problem:?}");
            }
        }
    }

    #[test]
    fn transitive_unresolved_fragment_promotes_loaded_file_to_whole_file() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir_all(root.join("docs")).unwrap();
        fs::create_dir_all(root.join("prompts")).unwrap();

        let big_a = issue_4226_guide();
        let big_a_len = big_a.trim().len();
        fs::write(root.join("docs/a.md"), &big_a).unwrap();
        let b = "# B\n\nSee [missing](a.md#no-such-heading) and [again](a.md#still-missing).\n";
        fs::write(root.join("docs/b.md"), b).unwrap();
        let small_a = "# Small A\n\n## Small\n\nTiny.\n\n## Rest\n\nMore text.\n";
        fs::write(root.join("docs/small_a.md"), small_a).unwrap();
        let small_b = "# Small B\n\nSee [missing](small_a.md#no-such-heading).\n";
        fs::write(root.join("docs/small_b.md"), small_b).unwrap();

        let visible: HashSet<String> = [
            "docs/a.md",
            "docs/b.md",
            "docs/small_a.md",
            "docs/small_b.md",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        let workspace = WorkspacePolicy::default();
        let mut cache = ContractCapCache::default();

        // Over-cap: docs/a.md starts section-scoped (#small-section), then docs/b.md links an unresolved fragment.
        let over_prompt =
            "# Over\n\n## Dependencies\n\n- [A](../docs/a.md#small-section)\n- [B](../docs/b.md)\n";
        let prob = cache
            .problem(
                root,
                &visible,
                &workspace,
                "prompts/over.prompt.md",
                over_prompt,
            )
            .expect("expected full-file cap refusal after transitive unresolved fragment");
        assert_eq!(prob.code(), CONTRACT_CAP_REFUSAL);
        let expected_size = format_bytes(big_a_len);
        assert!(
            prob.message()
                .contains(&format!("docs/a.md ({expected_size} B)")),
            "expected full size {expected_size} B in: {}",
            prob.message()
        );
        assert_eq!(
            prob.message().matches("docs/a.md (").count(),
            1,
            "duplicate unresolved fragments must not double-omit: {}",
            prob.message()
        );

        // Under-cap: docs/small_a.md promotes to whole-file cleanly without refusing.
        let under_prompt = "# Under\n\n## Dependencies\n\n- [A](../docs/small_a.md#small)\n- [B](../docs/small_b.md)\n";
        assert!(
            cache
                .problem(
                    root,
                    &visible,
                    &workspace,
                    "prompts/under.prompt.md",
                    under_prompt,
                )
                .is_none(),
            "under-cap transitive promotion should not refuse"
        );
        let mut budget = Budget::new(
            "prompts/under.prompt.md",
            root,
            &visible,
            &workspace,
            &mut cache,
        );
        budget.check(under_prompt);
        assert!(budget.selections["docs/small_a.md"].whole);
        assert_eq!(budget.loaded["docs/small_a.md"], small_a.trim().len());
    }

    #[test]
    fn prose_operation_table_outside_interface_is_counted_and_followed() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir_all(root.join("contracts")).unwrap();
        fs::create_dir_all(root.join("prompts")).unwrap();

        let base_contract = format!("# Base\n\n{}", "b".repeat(56_000));
        let store_prompt = format!(
            "---\nkind: native-only\nreason: Persists immutable profile bindings.\n---\n\n# Bridge store\n\n### Track 5c immutable profile binding\n\nSee [Lease transitions](lease.prompt.md#track-5c-signed-metadata-and-lease-transitions).\n\n| Operation | Ordered durable commits under the shared fences |\n|---|---|\n| `save_profile` | Writes binding row then increments epoch |\n\n{}\n",
            "Durable profile fence rule.\n".repeat(260)
        );
        let lease_prompt = format!(
            "# Lease continuity\n\n### Track 5c signed metadata and lease transitions\n\n{}\n",
            "Signed metadata lease rule.\n".repeat(140)
        );
        let caller = "# Render topology\n\n## Operations\n\n### `render`\n\nSee [Base](../contracts/base.md) and [Store](store.prompt.md#track-5c-immutable-profile-binding).\n";

        fs::write(root.join("contracts/base.md"), &base_contract).unwrap();
        fs::write(root.join("prompts/store.prompt.md"), &store_prompt).unwrap();
        fs::write(root.join("prompts/lease.prompt.md"), &lease_prompt).unwrap();

        let visible: HashSet<String> = [
            "contracts/base.md",
            "prompts/store.prompt.md",
            "prompts/lease.prompt.md",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        let workspace = WorkspacePolicy::default();

        let store_clean = strip_interface(&store_prompt);
        let lease_clean = strip_interface(&lease_prompt);
        assert!(is_inline_policy(&store_prompt, &store_clean));
        assert!(is_inline_policy(&lease_prompt, &lease_clean));

        let store_bytes = MarkdownSections::new(&store_clean)
            .accounted_excerpt(
                "prompts/store.prompt.md",
                &["track-5c-immutable-profile-binding".to_owned()],
            )
            .unwrap()
            .len();
        let lease_bytes = MarkdownSections::new(&lease_clean)
            .accounted_excerpt(
                "prompts/lease.prompt.md",
                &["track-5c-signed-metadata-and-lease-transitions".to_owned()],
            )
            .unwrap()
            .len();
        let expected_total = base_contract.trim().len() + store_bytes + lease_bytes;
        assert!(expected_total > CAP);

        let mut cache = ContractCapCache::default();
        let prob = cache
            .problem(
                root,
                &visible,
                &workspace,
                "prompts/caller.prompt.md",
                caller,
            )
            .expect("prose | Operation | table outside ## Interface must be counted and overflow");
        assert_eq!(prob.code(), CONTRACT_CAP_REFUSAL);
        assert!(
            prob.message()
                .contains(&format!("total {} B", format_bytes(expected_total))),
            "expected exact total {} B in: {}",
            format_bytes(expected_total),
            prob.message()
        );
        assert!(
            prob.message().contains("prompts/store.prompt.md"),
            "store must be accounted: {}",
            prob.message()
        );
        assert!(
            prob.message().contains("prompts/lease.prompt.md"),
            "transitive lease must be accounted: {}",
            prob.message()
        );

        // Under cap (without the large base contract), both store and transitive lease are loaded
        // with exact section byte counts.
        let small_caller = "# Render topology\n\n## Operations\n\n### `render`\n\nSee [Store](store.prompt.md#track-5c-immutable-profile-binding).\n";
        let mut budget = Budget::new(
            "prompts/small_caller.prompt.md",
            root,
            &visible,
            &workspace,
            &mut cache,
        );
        budget.check(small_caller);
        assert_eq!(
            budget.loaded.get("prompts/store.prompt.md"),
            Some(&store_bytes)
        );
        assert_eq!(
            budget.loaded.get("prompts/lease.prompt.md"),
            Some(&lease_bytes)
        );
        assert_eq!(budget.used, store_bytes + lease_bytes);

        // Unscoped prose tables with Operation, Command, Control, Route, or Trigger outside
        // ## Interface are all inline policy.
        for header in ["Operation", "Command", "Control", "Route", "Trigger"] {
            let doc = format!(
                "# Policy\n\n### Notes\n\n| {header} | Summary |\n|---|---|\n| `run` | Does work |\n"
            );
            let clean = strip_interface(&doc);
            assert!(
                is_inline_policy(&doc, &clean),
                "unscoped | {header} | table under ### Notes must remain inline policy"
            );
        }
    }

    #[test]
    fn interface_operation_tables_and_declarations_are_executable_while_edge_cases_stay_inline() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir_all(root.join("contracts")).unwrap();
        fs::create_dir_all(root.join("prompts")).unwrap();

        let huge_contract = format!("# Huge\n\n{}", "x".repeat(70_000));
        fs::write(root.join("contracts/huge.md"), &huge_contract).unwrap();
        let visible: HashSet<String> = ["contracts/huge.md", "prompts/peer.prompt.md"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        let workspace = WorkspacePolicy::default();
        let caller = "# Caller\n\n## Operations\n\n### `run`\n\nSee [Peer](peer.prompt.md).\n";

        let table = "| Operation | Summary |\n| --- | --- |\n| render | Renders. |";
        let ticked_table =
            "| Operation | Takes | Returns |\n|---|---|---|\n| `render` | Object | Object |";

        // Executable prompts: 0 bytes charged, transitive huge contract not expanded.
        for (label, peer_text) in [
            ("interface table", format!("# Peer\n\n## Interface\n\n{table}\n\n[Huge](../contracts/huge.md)\n")),
            ("interface ticked table", format!("# Peer\n\n## Interface\n\n{ticked_table}\n\n[Huge](../contracts/huge.md)\n")),
            ("public interface table", format!("# Peer\n\n## Public Interface\n\n{table}\n\n[Huge](../contracts/huge.md)\n")),
            ("interface command multi-word table", "# Peer\n\n## Interface\n\n| Command | Takes | Returns |\n|---|---|---|\n| `pdd lint` | paths | findings |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface control table", "# Peer\n\n## Interface\n\n| Control | Tag#id | Action |\n|---|---|---|\n| Save | `button#save` | saves |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface route table", "# Peer\n\n## Interface\n\n| Route | Takes | Returns |\n|---|---|---|\n| `GET /items` | query | list |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface single-char backticked root route", "# Peer\n\n## Interface\n\n| Route | Handler |\n|---|---|\n| `/` | home |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface single-char plain root route", "# Peer\n\n## Interface\n\n| Route | Handler |\n|---|---|\n| / | home |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface subheading controls table", "# Peer\n\n## Interface\n\n### Controls\n\n| Control | Tag#id | Action |\n|---|---|---|\n| Save | `button#save` | saves |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface subheading routes root slash", "# Peer\n\n## Interface\n\n### Routes\n\n| Route | Handler |\n|---|---|\n| `/` | home |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface trigger table", "# Peer\n\n## Interface\n\n| Trigger | Takes | Returns |\n|---|---|---|\n| `on_push` | event | status |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface crlf and bom", "\u{feff}# Peer\r\n\r\n## Interface\r\n\r\n| Operation | Summary |\r\n| --- | --- |\r\n| render | Renders. |\r\n\r\n[Huge](../contracts/huge.md)\r\n".to_owned()),
            ("interface backtick bullet", "# Peer\n\n## Interface\n\n- `render`\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface call bullet", "# Peer\n\n## Interface\n\n- render()\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface call bullet with args and desc", "# Peer\n\n## Interface\n\n- render(id) — renders item\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface subheading", "# Peer\n\n## Interface\n\n### render()\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("operations heading", "# Peer\n\n## Operations\n\nHandles rendering.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("operations and ports heading", "# Peer\n\n## Operations and ports\n\nHandles rendering.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("operations heading with closing hashes", "# Peer\n\n## Operations ##\n\nHandles rendering.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("pdd-interface json entries", "# Peer\n\n<pdd-interface>{\"entries\":[{\"operation\":\"render\"}]}</pdd-interface>\n\n[Huge](../contracts/huge.md)\n".to_owned()),
        ] {
            let clean = strip_interface(&peer_text);
            assert!(
                !is_inline_policy(&peer_text, &clean),
                "{label}: expected executable"
            );
            fs::write(root.join("prompts/peer.prompt.md"), &peer_text).unwrap();
            let mut cache = ContractCapCache::default();
            let problem = cache.problem(root, &visible, &workspace, "prompts/caller.prompt.md", caller);
            assert!(problem.is_none(), "{label}: unexpected cap refusal {problem:?}");
        }

        // Inline policy edge cases (scoped ## Interface rules and fenced code blocks):
        // must be counted and transitively pull in contracts/huge.md (>64 KiB).
        for (label, peer_text) in [
            ("no data row", "# Peer\n\n## Interface\n\n| Operation | Summary |\n| --- | --- |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("missing separator", "# Peer\n\n## Interface\n\n| Operation | Summary |\n| render | Renders. |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("field table", "# Peer\n\n## Interface\n\n| Field | Summary |\n| --- | --- |\n| render | Renders. |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("invalid multi-word op", "# Peer\n\n## Interface\n\n| Operation | Summary |\n| --- | --- |\n| two words | Renders. |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("fenced tilde table in interface", format!("# Peer\n\n## Interface\n\n~~~\n{table}\n~~~\n\n[Huge](../contracts/huge.md)\n")),
            ("fenced backtick table in interface", format!("# Peer\n\n## Interface\n\n```markdown\n{table}\n```\n\n[Huge](../contracts/huge.md)\n")),
            ("unrelated section after interface", format!("# Peer\n\n## Interface\n\n## Policy\n\n{table}\n\n[Huge](../contracts/huge.md)\n")),
            ("details closes interface", format!("# Peer\n\n<details>\n<summary>Notes</summary>\n\n## Interface\n\n</details>\n\n{table}\n\n[Huge](../contracts/huge.md)\n")),
            ("plural heading Interfaces", format!("# Peer\n\n## Interfaces\n\n{table}\n\n[Huge](../contracts/huge.md)\n")),
            ("prose mentioning operation in interface", "# Peer\n\n## Interface\n\nOperation `render` must retain the policy.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("fenced operations heading", format!("# Peer\n\n```markdown\n## Operations\n\n{table}\n```\n\n[Huge](../contracts/huge.md)\n")),
            ("fenced summary tag", "# Peer\n\n```\n<summary>Inputs, outputs &amp; dependencies</summary>\n```\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("setext interface heading", format!("# Peer\n\nInterface\n---------\n\n{table}\n\n[Huge](../contracts/huge.md)\n")),
            ("unclosed fence before interface", format!("# Peer\n\n```markdown\nexample\n## Interface\n\n{table}\n\n[Huge](../contracts/huge.md)\n")),
            ("crlf bom prose table outside interface", "\u{feff}---\r\nkind: native-only\r\nreason: Policy.\r\n---\r\n\r\n# Peer\r\n\r\n### Notes\r\n\r\n| Operation | Summary |\r\n| --- | --- |\r\n| render | Renders. |\r\n\r\n[Huge](../contracts/huge.md)\r\n".to_owned()),
            ("policy prefix heading operation ordering", "# Peer\n\n## Operation ordering\n\nAlways apply writes in order.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("policy prefix heading command history", "# Peer\n\n## Command history\n\nRetain thirty days.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("policy prefix heading control plane invariants", "# Peer\n\n## Control plane invariants\n\nFail closed.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("policy prefix heading route selection notes", "# Peer\n\n## Route selection notes\n\nPrefer local.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("policy prefix heading trigger conditions", "# Peer\n\n## Trigger conditions\n\nRetry with backoff.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface prose bullet with parenthetical", "# Peer\n\n## Interface\n\n- retention (30 days) applies to archived records\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface unclosed call bullet", "# Peer\n\n## Interface\n\n- render(\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface call bullet missing boundary", "# Peer\n\n## Interface\n\n- render()extra\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface route backticked dash placeholder", "# Peer\n\n## Interface\n\n| Route | Handler |\n|---|---|\n| `-` | none |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface route backticked question placeholder", "# Peer\n\n## Interface\n\n| Route | Handler |\n|---|---|\n| `?` | none |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface control plain dash placeholder", "# Peer\n\n## Interface\n\n| Control | Action |\n|---|---|\n| - | none |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface command single slash rejected", "# Peer\n\n## Interface\n\n| Command | Action |\n|---|---|\n| `/` | none |\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface empty controls subheading", "# Peer\n\n## Interface\n\n### Controls\n\nNo interactive controls.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
            ("interface empty routes subheading", "# Peer\n\n## Interface\n\n### Routes\n\nNo routes exposed.\n\n[Huge](../contracts/huge.md)\n".to_owned()),
        ] {
            let clean = strip_interface(&peer_text);
            assert!(
                is_inline_policy(&peer_text, &clean),
                "{label}: expected inline policy"
            );
            fs::write(root.join("prompts/peer.prompt.md"), &peer_text).unwrap();
            let mut cache = ContractCapCache::default();
            let problem = cache.problem(root, &visible, &workspace, "prompts/caller.prompt.md", caller);
            assert_eq!(
                problem.as_ref().map(PreflightProblem::code),
                Some(CONTRACT_CAP_REFUSAL),
                "{label}: expected inline policy to expand huge.md and hit cap"
            );
        }
    }

    #[test]
    fn repo_executable_prompts_all_remain_exempt_from_inline_policy() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let prompts_dir = repo_root.join("prompts");
        let mut stack = vec![prompts_dir];
        let mut checked = 0usize;
        while let Some(dir) = stack.pop() {
            for entry in fs::read_dir(&dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    stack.push(path);
                } else if path.to_string_lossy().ends_with(".prompt.md") {
                    let raw = fs::read_to_string(&path)
                        .unwrap_or_else(|e| panic!("failed reading {}: {e}", path.display()));
                    let clean = strip_interface(&raw);
                    assert!(
                        !is_inline_policy(&raw, &clean) || is_navigation_screen(&raw),
                        "real repo prompt must remain classified as executable: {}",
                        path.display()
                    );
                    checked += 1;
                }
            }
        }
        assert!(
            checked >= 50,
            "expected full repo prompt corpus, checked {checked}"
        );
    }
}
