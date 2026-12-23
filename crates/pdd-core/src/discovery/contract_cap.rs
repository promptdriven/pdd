// Prompt: prompts/cli/referenced-contract-cap.prompt.md

use super::contract_sections::{format_bytes, MarkdownSections};
use super::markdown_refs::is_navigation_screen;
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
        r"(?im)^##\s+(?:public\s+)?(?:operations?|interface|commands?|controls?|routes?|triggers?|port\s+bindings|external\s+ports|screen\s+state|shared\s+state)\b|^###\s+`[a-z][a-z0-9_-]*`\s*$|^-\s+\*\*(?:required\s+)?input\b|^own\s+\S+|<summary\b[^>]*>\s*Inputs,\s*outputs\s*&(?:amp;)?\s*dependencies\s*</summary\s*>|^\|\s*(?:Operation|Command|Control|Route|Trigger)\s*\|",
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
    !interface
        .as_ref()
        .and_then(|value| value.get("entries"))
        .and_then(Value::as_array)
        .is_some_and(|entries| !entries.is_empty())
        && !EXECUTABLE.is_match(clean)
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
}
