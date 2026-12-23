// Prompt: prompts/cli/ui-screen-connectivity.prompt.md

use crate::rules::prompt_rules::relative_posix_path;
use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::{parse_prompt_frontmatter, ui_svg_appearance_line};
use pdd_core::graph::facts::is_fixture_dir;
use pdd_core::prompt_meta::{
    extract_screen_navigation_links, is_native_only_prompt, scan_markdown_lines_and_fences,
};
use pdd_infra::path::{posix_basename, posix_dirname};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

const HOME_STEMS: &[&str] = &[
    "home", "index", "main", "inbox", "start", "app", "landing", "overview",
];

pub(super) fn is_excluded_ui_path(path: &str) -> bool {
    is_fixture_dir(path)
        || path
            .split('/')
            .any(|part| part.eq_ignore_ascii_case(".pdd") || part.eq_ignore_ascii_case("testdata"))
}

fn surface_dir(path: &str) -> &str {
    if let Some(part_end) = path
        .strip_prefix("prompts/")
        .and_then(|tail| tail.find('/'))
    {
        &path[.."prompts/".len() + part_end]
    } else {
        posix_dirname(path)
    }
}

struct Screen {
    line: usize,
    terminal: bool,
    links: BTreeSet<String>,
}

pub(super) struct UiSurface {
    pub screens: BTreeSet<String>,
    pub entries: BTreeSet<String>,
}

#[derive(Default)]
pub(super) struct Connectivity {
    pub surfaces: Vec<UiSurface>,
    pub findings: Vec<RawFinding>,
}

fn reachable<'a>(
    entries: &BTreeSet<String>,
    links: &HashMap<&'a str, Vec<&'a str>>,
) -> HashSet<&'a str> {
    let mut pending: Vec<_> = entries
        .iter()
        .filter_map(|entry| links.get_key_value(entry.as_str()).map(|(&path, _)| path))
        .collect();
    let mut seen = HashSet::new();
    while let Some(path) = pending.pop() {
        if seen.insert(path) {
            pending.extend(links[path].iter().copied());
        }
    }
    seen
}

fn is_home_stem(path: &str) -> bool {
    let stem = posix_basename(path)
        .strip_suffix(".prompt.md")
        .unwrap_or(path);
    HOME_STEMS
        .iter()
        .any(|home| stem.eq_ignore_ascii_case(home))
}

fn normalize_surface_roots(surface_roots: &[String]) -> Vec<String> {
    let mut unique: BTreeSet<String> = BTreeSet::new();
    for raw in surface_roots {
        let trimmed = raw.trim();
        let stripped = trimmed
            .strip_prefix("./")
            .unwrap_or(trimmed)
            .trim_end_matches('/');
        if !stripped.is_empty() {
            unique.insert(stripped.to_owned());
        }
    }
    let mut roots: Vec<String> = unique.into_iter().collect();
    roots.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    roots
}

fn normalize_entries(explicit_entries: &[String]) -> BTreeSet<String> {
    explicit_entries
        .iter()
        .filter_map(|raw| {
            let trimmed = raw.trim();
            let stripped = trimmed.strip_prefix("./").unwrap_or(trimmed);
            (!stripped.is_empty()).then(|| stripped.to_owned())
        })
        .collect()
}

fn match_explicit_surface_root<'a>(path: &str, roots: &'a [String]) -> Option<&'a str> {
    roots.iter().find_map(|root| {
        path.strip_prefix(root.as_str())
            .is_some_and(|rest| rest.starts_with('/'))
            .then_some(root.as_str())
    })
}

fn refine_nested_surfaces<'a>(
    dir: String,
    screens: BTreeMap<&'a str, Screen>,
    explicit_entries: &BTreeSet<String>,
) -> BTreeMap<String, BTreeMap<&'a str, Screen>> {
    if screens.keys().any(|&path| posix_dirname(path) == dir) {
        return BTreeMap::from([(dir, screens)]);
    }

    let mut children: BTreeMap<String, BTreeMap<&'a str, Screen>> = BTreeMap::new();
    for (path, screen) in screens {
        let Some(child_name) = path
            .strip_prefix(&dir)
            .and_then(|rest| rest.strip_prefix('/'))
            .and_then(|tail| tail.split('/').next())
            .filter(|seg| !seg.is_empty())
        else {
            children
                .entry(dir.clone())
                .or_default()
                .insert(path, screen);
            continue;
        };
        let child_dir = format!("{dir}/{child_name}");
        children.entry(child_dir).or_default().insert(path, screen);
    }

    if children.len() == 1 {
        let (only_child_dir, only_child_screens) = children.into_iter().next().expect("single");
        let refined = refine_nested_surfaces(only_child_dir, only_child_screens, explicit_entries);
        if refined.len() > 1 {
            return refined;
        }
        let merged = refined.into_values().next().unwrap_or_default();
        return BTreeMap::from([(dir, merged)]);
    }

    let mut child_of: HashMap<&'a str, &str> = HashMap::new();
    for (child_dir, child_screens) in &children {
        for &path in child_screens.keys() {
            child_of.insert(path, child_dir.as_str());
        }
    }
    let has_cross_child_link = children.iter().any(|(child_dir, child_screens)| {
        child_screens.values().any(|screen| {
            screen.links.iter().any(|target| {
                child_of
                    .get(target.as_str())
                    .is_some_and(|&target_child| target_child != child_dir.as_str())
            })
        })
    });
    if has_cross_child_link {
        let merged = children.into_values().flatten().collect();
        return BTreeMap::from([(dir, merged)]);
    }

    let mut all_qualify = true;
    let mut refined_children = Vec::with_capacity(children.len());
    for (child_dir, child_screens) in children {
        let has_entry_or_home = child_screens
            .keys()
            .any(|&path| explicit_entries.contains(path) || is_home_stem(path));
        let refined = refine_nested_surfaces(child_dir, child_screens, explicit_entries);
        if !has_entry_or_home && refined.len() <= 1 {
            all_qualify = false;
        }
        refined_children.push(refined);
    }

    if all_qualify {
        let mut out = BTreeMap::new();
        for group in refined_children {
            out.extend(group);
        }
        out
    } else {
        let merged = refined_children
            .into_iter()
            .flat_map(|group| group.into_values().flatten())
            .collect();
        BTreeMap::from([(dir, merged)])
    }
}

pub(super) fn check_ui_screen_connectivity(
    prompts: &BTreeMap<String, String>,
    explicit_entries: &[String],
    surface_roots: &[String],
    report_prompts: &HashSet<String>,
) -> Connectivity {
    let normalized_entries = normalize_entries(explicit_entries);
    let normalized_roots = normalize_surface_roots(surface_roots);
    let mut explicit_groups = BTreeMap::<String, BTreeMap<&str, Screen>>::new();
    let mut coarse_groups = BTreeMap::<String, BTreeMap<&str, Screen>>::new();
    for (path, text) in prompts {
        if is_excluded_ui_path(path) || is_native_only_prompt(text) {
            continue;
        }
        let frontmatter = parse_prompt_frontmatter(text);
        let appearance = ui_svg_appearance_line(text);
        let declared_screen =
            frontmatter.error.is_none() && frontmatter.kind.as_deref() == Some("screen");
        if appearance.is_none() && !declared_screen {
            continue;
        }
        let terminal = frontmatter.terminal_screen == Some(true) && frontmatter.error.is_none()
            || (text.contains("pdd:terminal-screen")
                && scan_markdown_lines_and_fences(text).terminal_screen());
        let links = extract_screen_navigation_links(text, path)
            .into_iter()
            .map(|link| link.target().to_owned())
            .collect();
        let screen = Screen {
            line: appearance.unwrap_or(1),
            terminal,
            links,
        };
        if let Some(root) = match_explicit_surface_root(path, &normalized_roots) {
            explicit_groups
                .entry(root.to_owned())
                .or_default()
                .insert(path, screen);
        } else {
            coarse_groups
                .entry(surface_dir(path).to_owned())
                .or_default()
                .insert(path, screen);
        }
    }

    let mut groups = explicit_groups;
    for (dir, screens) in coarse_groups {
        if dir.starts_with("prompts/") {
            for (surface, surface_screens) in
                refine_nested_surfaces(dir, screens, &normalized_entries)
            {
                groups.entry(surface).or_default().extend(surface_screens);
            }
        } else {
            groups.entry(dir).or_default().extend(screens);
        }
    }

    let mut result = Connectivity::default();
    for screens in groups.values() {
        let mut entries: BTreeSet<_> = normalized_entries
            .iter()
            .filter(|entry| screens.contains_key(entry.as_str()))
            .cloned()
            .collect();
        let mut outgoing: HashMap<_, Vec<_>> =
            screens.keys().map(|&path| (path, Vec::new())).collect();
        let mut incoming = outgoing.clone();
        for (&path, screen) in screens {
            for target in screen.links.iter().map(String::as_str) {
                if let Some(backs) = incoming.get_mut(target) {
                    outgoing.get_mut(path).expect("screen").push(target);
                    backs.push(path);
                }
            }
        }
        if entries.is_empty() {
            let (&entry, _) = screens
                .iter()
                .min_by_key(|&(&path, _)| {
                    let stem = posix_basename(path)
                        .strip_suffix(".prompt.md")
                        .unwrap_or(path);
                    let rank = HOME_STEMS
                        .iter()
                        .position(|home| stem.eq_ignore_ascii_case(home))
                        .unwrap_or(HOME_STEMS.len());
                    let neighbors = if rank == HOME_STEMS.len() {
                        outgoing[path].len()
                    } else {
                        0
                    };
                    (rank, std::cmp::Reverse(neighbors), path)
                })
                .expect("nonempty UI surface");
            entries.insert(entry.to_owned());
        }

        if screens.len() > 1 {
            let from_entry = reachable(&entries, &outgoing);
            let to_entry = reachable(&entries, &incoming);
            let entry = entries.first().expect("UI entry");
            for (&path, screen) in screens {
                if !report_prompts.contains(path) {
                    continue;
                }
                let (code, detail, fix) = if !from_entry.contains(path) {
                    (
                        "ui-unreachable-screen",
                        format!(
                            "Screen {path} is unreachable from UI entry {}.",
                            entries.iter().cloned().collect::<Vec<_>>().join(", ")
                        ),
                        format!(
                            "From {entry}, add a link to [{}]({}).",
                            posix_basename(path),
                            relative_posix_path(entry, path)
                        ),
                    )
                } else if screen.terminal {
                    continue;
                } else if outgoing[path].is_empty() {
                    // An explicit entry without links can still use a link to a sibling.
                    let target = screens
                        .keys()
                        .copied()
                        .find(|candidate| *candidate == entry && *candidate != path)
                        .or_else(|| screens.keys().copied().find(|candidate| *candidate != path))
                        .expect("multi-screen surface");
                    (
                        "ui-dead-end-screen",
                        format!("Screen {path} has no outgoing link to another screen in its surface."),
                        format!("Add [{}]({}), or mark an intentional exit with <!-- pdd:terminal-screen -->.", posix_basename(target), relative_posix_path(path, target)),
                    )
                } else if !to_entry.contains(path) {
                    (
                        "ui-one-way-screen",
                        format!("Screen {path} has no return route to a UI entry."),
                        format!(
                            "Add a link back to [{}]({}).",
                            posix_basename(entry),
                            relative_posix_path(path, entry)
                        ),
                    )
                } else {
                    continue;
                };
                result.findings.push(RawFinding::with_fix(
                    path,
                    screen.line,
                    6,
                    code,
                    "svg layout",
                    "warn",
                    detail,
                    fix,
                ));
            }
        }
        result.surfaces.push(UiSurface {
            screens: screens.keys().map(|&path| path.to_owned()).collect(),
            entries,
        });
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_three_screen_graphs_match_reachability_and_return_rules() {
        let paths = [
            "prompts/home.prompt.md",
            "prompts/list.prompt.md",
            "prompts/detail.prompt.md",
        ];
        let edges = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
        let report = paths.map(str::to_owned).into_iter().collect();

        // A simple path among three screens uses either a direct link or one intermediate screen.
        for mask in 0..(1 << edges.len()) {
            let mut matrix = [[false; 3]; 3];
            let mut prompts: BTreeMap<_, _> = paths
                .iter()
                .map(|&path| {
                    (
                        path.to_owned(),
                        "---\nkind: screen\n---\n# Screen\n".to_owned(),
                    )
                })
                .collect();
            for (bit, (source, target)) in edges.iter().copied().enumerate() {
                if mask & (1 << bit) != 0 {
                    matrix[source][target] = true;
                    prompts
                        .get_mut(paths[source])
                        .unwrap()
                        .push_str(&format!("\n[Screen]({})\n", posix_basename(paths[target])));
                }
            }
            let can_reach = |source: usize, target: usize| {
                source == target
                    || matrix[source][target]
                    || (0..paths.len()).any(|via| matrix[source][via] && matrix[via][target])
            };
            let result = check_ui_screen_connectivity(&prompts, &[], &[], &report);
            let findings: BTreeMap<_, _> = result
                .findings
                .iter()
                .map(|finding| (finding.file_path(), finding.code.as_str()))
                .collect();
            for (target, path) in paths.iter().copied().enumerate() {
                let expected = if !can_reach(0, target) {
                    Some("ui-unreachable-screen")
                } else if !matrix[target].iter().any(|&edge| edge) {
                    Some("ui-dead-end-screen")
                } else if !can_reach(target, 0) {
                    Some("ui-one-way-screen")
                } else {
                    None
                };
                assert_eq!(
                    findings.get(path).copied(),
                    expected,
                    "graph {mask}, {path}"
                );
            }
        }
    }

    fn screen_doc(body: &str) -> String {
        format!("---\nkind: screen\n---\n# Screen\n\n{body}\n")
    }

    #[test]
    fn nested_home_surfaces_and_deep_trees_isolate_without_hiding_intra_surface_bugs() {
        let mut prompts = BTreeMap::from([
            (
                "prompts/apps/v2/workspace/home.prompt.md".to_owned(),
                screen_doc("[Detail](detail.prompt.md)"),
            ),
            (
                "prompts/apps/v2/workspace/detail.prompt.md".to_owned(),
                screen_doc("[Home](home.prompt.md)"),
            ),
            (
                "prompts/apps/v2/visitor/home.prompt.md".to_owned(),
                screen_doc("Independent visitor home."),
            ),
        ]);
        let report: HashSet<String> = prompts.keys().cloned().collect();
        let clean = check_ui_screen_connectivity(&prompts, &[], &[], &report);
        assert!(clean.findings.is_empty(), "{:?}", clean.findings);
        assert_eq!(clean.surfaces.len(), 2);

        prompts.insert(
            "prompts/apps/v2/workspace/orphan.prompt.md".to_owned(),
            screen_doc("Unlinked sibling."),
        );
        let report: HashSet<String> = prompts.keys().cloned().collect();
        let broken = check_ui_screen_connectivity(&prompts, &[], &[], &report);
        assert_eq!(broken.findings.len(), 1, "{:?}", broken.findings);
        assert_eq!(broken.findings[0].code(), "ui-unreachable-screen");
        assert_eq!(
            broken.findings[0].file_path(),
            "prompts/apps/v2/workspace/orphan.prompt.md"
        );
    }

    #[test]
    fn explicit_entries_and_surface_roots_isolate_non_home_surfaces_with_longest_prefix() {
        let prompts = BTreeMap::from([
            (
                "prompts/v2/workspace/canvas.prompt.md".to_owned(),
                screen_doc("[Detail](detail.prompt.md)"),
            ),
            (
                "prompts/v2/workspace/detail.prompt.md".to_owned(),
                screen_doc("[Canvas](canvas.prompt.md)"),
            ),
            (
                "prompts/v2/visitor/lobby.prompt.md".to_owned(),
                screen_doc("Independent visitor."),
            ),
        ]);
        let report: HashSet<String> = prompts.keys().cloned().collect();
        let entries = vec![
            "./prompts/v2/workspace/canvas.prompt.md".to_owned(),
            "prompts/v2/visitor/lobby.prompt.md".to_owned(),
        ];
        let by_entries = check_ui_screen_connectivity(&prompts, &entries, &[], &report);
        assert!(by_entries.findings.is_empty(), "{:?}", by_entries.findings);
        assert_eq!(by_entries.surfaces.len(), 2);

        let roots = vec!["prompts/v2/".to_owned(), "./prompts/v2/visitor/".to_owned()];
        let by_roots = check_ui_screen_connectivity(&prompts, &[], &roots, &report);
        assert!(by_roots.findings.is_empty(), "{:?}", by_roots.findings);
        assert_eq!(by_roots.surfaces.len(), 2);
    }

    #[test]
    fn unlinked_non_home_subfolder_and_cross_linked_subfolders_still_warn() {
        let unlinked = BTreeMap::from([
            (
                "prompts/app/tabs/home.prompt.md".to_owned(),
                screen_doc("[List](list.prompt.md)"),
            ),
            (
                "prompts/app/tabs/list.prompt.md".to_owned(),
                screen_doc("[Home](home.prompt.md)"),
            ),
            (
                "prompts/app/modals/confirm.prompt.md".to_owned(),
                screen_doc("Forgotten modal."),
            ),
        ]);
        let report: HashSet<String> = unlinked.keys().cloned().collect();
        let res = check_ui_screen_connectivity(&unlinked, &[], &[], &report);
        assert_eq!(res.surfaces.len(), 1);
        assert_eq!(res.findings.len(), 1, "{:?}", res.findings);
        assert_eq!(res.findings[0].code(), "ui-unreachable-screen");
        assert_eq!(
            res.findings[0].file_path(),
            "prompts/app/modals/confirm.prompt.md"
        );

        let cross_linked = BTreeMap::from([
            (
                "prompts/flow/tabs/home.prompt.md".to_owned(),
                screen_doc("[Settings](../settings/index.prompt.md)"),
            ),
            (
                "prompts/flow/settings/index.prompt.md".to_owned(),
                screen_doc("Dead end."),
            ),
        ]);
        let report: HashSet<String> = cross_linked.keys().cloned().collect();
        let res = check_ui_screen_connectivity(&cross_linked, &[], &[], &report);
        assert_eq!(res.surfaces.len(), 1);
        assert_eq!(res.findings.len(), 1, "{:?}", res.findings);
        assert_eq!(res.findings[0].code(), "ui-dead-end-screen");
        assert_eq!(
            res.findings[0].file_path(),
            "prompts/flow/settings/index.prompt.md"
        );

        // Deep cross-link two levels down still merges sibling branches into one surface.
        let deep_cross = BTreeMap::from([
            (
                "prompts/deep/a/sub/home.prompt.md".to_owned(),
                screen_doc("[B](../../b/home.prompt.md)"),
            ),
            (
                "prompts/deep/b/home.prompt.md".to_owned(),
                screen_doc("Dead end across deep link."),
            ),
        ]);
        let report: HashSet<String> = deep_cross.keys().cloned().collect();
        let res = check_ui_screen_connectivity(&deep_cross, &[], &[], &report);
        assert_eq!(res.surfaces.len(), 1);
        assert_eq!(res.findings.len(), 1, "{:?}", res.findings);
        assert_eq!(res.findings[0].code(), "ui-dead-end-screen");
        assert_eq!(res.findings[0].file_path(), "prompts/deep/b/home.prompt.md");
    }
}
