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

pub(super) fn check_ui_screen_connectivity(
    prompts: &BTreeMap<String, String>,
    explicit_entries: &[String],
    report_prompts: &HashSet<String>,
) -> Connectivity {
    let mut groups = BTreeMap::<&str, BTreeMap<&str, Screen>>::new();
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
        groups.entry(surface_dir(path)).or_default().insert(
            path,
            Screen {
                line: appearance.unwrap_or(1),
                terminal,
                links,
            },
        );
    }

    let mut result = Connectivity::default();
    for screens in groups.values() {
        let mut entries: BTreeSet<_> = explicit_entries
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
            let result = check_ui_screen_connectivity(&prompts, &[], &report);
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
}
