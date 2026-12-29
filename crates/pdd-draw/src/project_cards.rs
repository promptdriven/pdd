// Prompt: prompts/cli/prompt-draw.prompt.md

use crate::paths::{canonicalize, join_normalized, ordinary_drive_path};
use crate::{markdown, svg_path_for, svg_path_for_relative, DrawError};
use pdd_infra::git::{git_exec, git_root};
use pdd_infra::path::decode_uri_component_lossy;
use regex::Regex;
use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

const IMAGE_PREFIX: &str = "![Inputs, outputs and dependencies of ";
pub(crate) const IGNORED_CARDS_WARNING: &str =
    "Warning: Git ignores .pdd/cards/; update your Git ignore rules so prompt cards can be committed.";

pub(crate) struct ProjectCards {
    pub root: PathBuf,
    pub dir: PathBuf,
    in_git: bool,
}

impl ProjectCards {
    pub fn for_target(cwd: &Path, target: &Path) -> Self {
        let directory = if target.is_dir() {
            target
        } else {
            target.parent().unwrap_or(cwd)
        };
        let git_marker = directory
            .ancestors()
            .find(|ancestor| ancestor.join(".git").exists());
        let worktree = git_marker.and_then(git_root);
        let in_git = worktree.is_some();
        let root = worktree.map_or_else(
            || {
                let project = directory.ancestors().find(|ancestor| {
                    ancestor.join("pdd.json").is_file() || ancestor.join("prompts").is_dir()
                });
                let fallback = if directory.starts_with(cwd) {
                    cwd
                } else {
                    directory
                };
                let root = git_marker.or(project).unwrap_or(fallback);
                canonicalize(root).unwrap_or_else(|_| root.to_path_buf())
            },
            ordinary_drive_path,
        );
        let dir = crate::paths::resolve_below_root(&root, Path::new(".pdd/cards"));
        Self { root, dir, in_git }
    }

    pub fn in_git(&self) -> bool {
        self.in_git
    }

    pub fn resolve_target(&self, path: PathBuf) -> PathBuf {
        // Accept a symlink to the root, but preserve symbolic links below it
        // so a subsequent card update can refuse to write through them.
        let Some(alias) = path
            .ancestors()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .find(|ancestor| {
                *ancestor == self.root || canonicalize(ancestor).is_ok_and(|p| p == self.root)
            })
        else {
            return path;
        };
        let tail = path.strip_prefix(alias).expect("ancestor is a prefix");
        crate::paths::resolve_below_root(&self.root, tail)
    }

    pub fn path_for(&self, prompt: &Path) -> Option<PathBuf> {
        let prompts = self.prompts_dir();
        let base = if prompt.starts_with(&prompts) {
            &prompts
        } else {
            &self.root
        };
        prompt.strip_prefix(base).ok()?;
        let path = svg_path_for_relative(prompt, Some(base), Some(&self.dir));
        let relative = path.strip_prefix(&self.root).ok()?;
        Some(crate::paths::resolve_below_root(&self.root, relative))
    }

    pub fn prompts_dir(&self) -> PathBuf {
        crate::paths::resolve_below_root(&self.root, Path::new("prompts"))
    }

    pub fn possible_prompts(&self, card: &Path) -> impl Iterator<Item = PathBuf> + '_ {
        let candidates = card.strip_prefix(&self.dir).ok().map(|relative| {
            let prompt = relative.with_extension("md");
            [self.root.join(&prompt), self.prompts_dir().join(prompt)]
        });
        let key = crate::paths::output_key(card);
        candidates.into_iter().flatten().filter_map(move |prompt| {
            let prompt = self.resolve_target(prompt);
            self.path_for(&prompt)
                .is_some_and(|mapped| crate::paths::output_key(&mapped) == key)
                .then_some(prompt)
        })
    }

    pub fn contains_ignored_card(&self, cards: &[crate::CardReport]) -> bool {
        if !self.in_git {
            return false;
        }
        let paths = ["check-ignore", "--no-index", "-q", "--", ".pdd/cards/"];
        if git_exec(&self.root, &paths).ok() {
            return true;
        }

        // Git's quiet form accepts one pathname. Check only cards that were generated.
        let mut command = Command::new("git");
        command
            .args(["check-ignore", "--no-index", "--stdin", "-z"])
            .current_dir(&self.root)
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let Ok(mut child) = command.spawn() else {
            return false;
        };
        if let Some(mut stdin) = child.stdin.take() {
            for card in cards
                .iter()
                .filter(|card| card.svg_path.starts_with(&self.dir))
            {
                if let Ok(path) = self.git_path(&card.svg_path) {
                    if stdin.write_all(path.as_encoded_bytes()).is_err()
                        || stdin.write_all(&[0]).is_err()
                    {
                        break;
                    }
                }
            }
        }
        child.wait().is_ok_and(|status| status.success())
    }

    pub fn legacy_path(&self, prompt: &Path) -> PathBuf {
        svg_path_for(prompt, None)
    }

    fn git_path(&self, path: &Path) -> Result<OsString, String> {
        let relative = path
            .strip_prefix(&self.root)
            .map_err(|_| format!("{} is outside the Git worktree", path.display()))?;
        let mut git_path = OsString::new();
        for (index, part) in relative.iter().enumerate() {
            if index > 0 {
                git_path.push("/");
            }
            git_path.push(part);
        }
        Ok(git_path)
    }

    fn git_command(&self) -> Command {
        let mut command = Command::new("git");
        command
            .current_dir(&self.root)
            .env("GIT_LITERAL_PATHSPECS", "1")
            .env("LC_ALL", "C")
            .stdin(Stdio::null());
        command
    }

    fn tracked(&self, path: &Path) -> Result<bool, String> {
        if !self.in_git {
            return Ok(false);
        }
        let path = self.git_path(path)?;
        Ok(self
            .git_command()
            .args(["ls-files", "--error-unmatch", "--"])
            .arg(path)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|status| status.success()))
    }

    fn run_git(&self, args: &[&str], paths: &[&Path]) -> Result<(), String> {
        let paths = paths
            .iter()
            .map(|path| self.git_path(path))
            .collect::<Result<Vec<_>, _>>()?;
        let output = self
            .git_command()
            .args(args)
            .args(paths)
            .output()
            .map_err(|err| format!("cannot run git {}: {err}", args[0]))?;
        if output.status.success() {
            Ok(())
        } else {
            Err(format!(
                "git {} failed: {}",
                args[0],
                String::from_utf8_lossy(&output.stderr).trim()
            ))
        }
    }

    pub fn move_sibling(&self, sibling: &Path, card: &Path) -> Result<bool, String> {
        if self.tracked(sibling)? {
            self.run_git(&["mv", "--"], &[sibling, card])?;
            Ok(true)
        } else {
            fs::rename(sibling, card)
                .map_err(|err| format!("could not move {}: {err}", sibling.display()))?;
            Ok(false)
        }
    }

    pub fn stage_card(&self, card: &Path) -> Result<(), String> {
        self.run_git(&["add", "--"], &[card])
    }

    pub fn remove_sibling(&self, path: &Path) -> Result<(), String> {
        if self.tracked(path)? {
            self.run_git(&["rm", "-f", "--"], &[path])
        } else {
            fs::remove_file(path).map_err(|err| format!("cannot remove {}: {err}", path.display()))
        }
    }
}

pub(crate) fn with_card_link(
    source: &str,
    prompt: &Path,
    card: &Path,
    root: &Path,
    id: &str,
    project: &ProjectCards,
) -> Result<String, DrawError> {
    let relative_prompt = prompt.strip_prefix(root).expect("mapped prompt under root");
    let relative_card = card.strip_prefix(root).expect("mapped card under root");
    let mut link_path = "../".repeat(relative_prompt.components().count().saturating_sub(1));
    // Encode Markdown delimiters and URL-reserved bytes in path components.
    for (i, component) in relative_card.iter().enumerate() {
        if i > 0 {
            link_path.push('/');
        }
        use std::fmt::Write;
        for b in component.to_string_lossy().bytes() {
            if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
                link_path.push(char::from(b));
            } else {
                let _ = write!(link_path, "%{b:02X}");
            }
        }
    }

    let lines: Vec<_> = source.lines().collect();
    let Some((opening, _)) =
        markdown::authoritative_details(&lines).map_err(|message| DrawError { message })?
    else {
        return Ok(source.to_owned());
    };
    let link = format!("{IMAGE_PREFIX}{id}]({link_path})");
    let eol = if source.contains("\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let mut output = String::with_capacity(source.len() + link.len() + 4);
    let mut fence = None;
    let mut found_adjacent_link = false;
    let mut just_removed_card_line = false;
    let double_eol = format!("{eol}{eol}");
    for (index, line) in source.split_inclusive('\n').enumerate() {
        if index == opening && !found_adjacent_link {
            if opening > 0 && !output.ends_with(&double_eol) {
                output.push_str(eol);
            }
            output.push_str(&link);
            output.push_str(eol);
            output.push_str(eol);
        }
        if index < opening && !markdown::update_fence(lines[index], &mut fence) && fence.is_none() {
            if just_removed_card_line && line.trim().is_empty() && output.ends_with(&double_eol) {
                just_removed_card_line = false;
                continue;
            }
            just_removed_card_line = false;
            let spans = card_image_spans(line, prompt, card, id, project);
            if !spans.is_empty() {
                let adjacent = lines[index + 1..opening]
                    .iter()
                    .all(|line| line.trim().is_empty());
                let replacement = adjacent.then_some(link.as_str());
                if let Some(rewritten) = rewrite_line_with_card_spans(line, &spans, replacement) {
                    output.push_str(&rewritten);
                    if adjacent {
                        found_adjacent_link = true;
                    }
                } else {
                    just_removed_card_line = true;
                }
                continue;
            }
        } else {
            just_removed_card_line = false;
        }
        output.push_str(line);
    }
    Ok(output)
}

fn has_prompt_svg_filename(decoded: &str) -> bool {
    Path::new(decoded)
        .file_name()
        .is_some_and(|name| name.to_string_lossy().ends_with(".prompt.svg"))
}

fn is_pdd_cards_prompt_svg_link(decoded: &str) -> bool {
    let mut stack: Vec<std::path::Component<'_>> = Vec::new();
    for comp in Path::new(decoded).components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if matches!(stack.last(), Some(std::path::Component::Normal(_))) {
                    stack.pop();
                } else {
                    stack.push(comp);
                }
            }
            other => stack.push(other),
        }
    }
    let leading_parents = stack
        .iter()
        .take_while(|c| matches!(c, std::path::Component::ParentDir))
        .count();
    let after_parents = &stack[leading_parents..];
    if after_parents.len() < 3 {
        return false;
    }
    let matches_cards_prefix = matches!(
        (&after_parents[0], &after_parents[1]),
        (std::path::Component::Normal(pdd), std::path::Component::Normal(cards))
            if *pdd == ".pdd" && *cards == "cards"
    );
    if !matches_cards_prefix {
        return false;
    }
    let rest = &after_parents[2..];
    if !rest
        .iter()
        .all(|c| matches!(c, std::path::Component::Normal(_)))
    {
        return false;
    }
    matches!(
        rest.last(),
        Some(std::path::Component::Normal(name))
            if name.to_string_lossy().ends_with(".prompt.svg")
    )
}

fn inline_code_spans(line: &str) -> Vec<Range<usize>> {
    let bytes = line.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i = (i + 2).min(bytes.len());
            continue;
        }
        if bytes[i] != b'`' {
            i += 1;
            continue;
        }
        let open_start = i;
        while i < bytes.len() && bytes[i] == b'`' {
            i += 1;
        }
        let ticks = i - open_start;
        let mut j = i;
        let mut closed = None;
        while j < bytes.len() {
            if bytes[j] == b'`' {
                let close_start = j;
                while j < bytes.len() && bytes[j] == b'`' {
                    j += 1;
                }
                if j - close_start == ticks {
                    closed = Some(j);
                    break;
                }
            } else {
                j += 1;
            }
        }
        if let Some(end) = closed {
            spans.push(open_start..end);
            i = end;
        }
    }
    spans
}

fn is_escaped_at(line: &str, byte_idx: usize) -> bool {
    let bytes = line.as_bytes();
    let mut backslashes = 0usize;
    let mut i = byte_idx;
    while i > 0 && bytes[i - 1] == b'\\' {
        backslashes += 1;
        i -= 1;
    }
    backslashes % 2 == 1
}

fn rewrite_line_with_card_spans(
    line: &str,
    spans: &[Range<usize>],
    replacement: Option<&str>,
) -> Option<String> {
    let line_ending = if line.ends_with("\r\n") {
        "\r\n"
    } else if line.ends_with('\n') {
        "\n"
    } else {
        ""
    };
    let body = &line[..line.len() - line_ending.len()];
    let mut out = String::with_capacity(line.len());
    let mut cursor = 0usize;
    for (i, span) in spans.iter().enumerate() {
        let gap = &body[cursor..span.start];
        if i == 0 {
            out.push_str(gap);
            if let Some(link) = replacement {
                out.push_str(link);
            }
        } else if !gap.trim().is_empty() {
            out.push_str(gap);
        }
        cursor = span.end;
    }
    let tail = &body[cursor..];
    if tail.trim().is_empty() {
        let trimmed_len = out.trim_end_matches([' ', '\t']).len();
        out.truncate(trimmed_len);
    } else if out.is_empty() || out.ends_with([' ', '\t']) {
        out.push_str(tail.trim_start_matches([' ', '\t']));
    } else if replacement.is_some() && spans.len() > 1 && !tail.starts_with([' ', '\t']) {
        out.push(' ');
        out.push_str(tail);
    } else {
        out.push_str(tail);
    }
    if replacement.is_none() && out.trim().is_empty() {
        return None;
    }
    out.push_str(line_ending);
    Some(out)
}

fn card_image_spans(
    line: &str,
    prompt: &Path,
    card: &Path,
    id: &str,
    project: &ProjectCards,
) -> Vec<Range<usize>> {
    static IMAGE: OnceLock<Regex> = OnceLock::new();
    static NONLOCAL: OnceLock<Regex> = OnceLock::new();
    let image = IMAGE.get_or_init(|| {
        Regex::new(
            r#"!\[([^\[\]\r\n]*)\]\(\s*(?:<([^>\r\n]+)>|([^()\s<>]+))(?:[ \t]+(?:"[^"\r\n]*"|'[^'\r\n]*'))?[ \t]*\)"#,
        )
        .expect("image regex")
    });
    let nonlocal =
        NONLOCAL.get_or_init(|| Regex::new(r"(?i)^(?:[a-z][a-z0-9+.-]*:|/|#)").expect("URI regex"));
    let Some(prompt_dir) = prompt.parent() else {
        return Vec::new();
    };
    let legacy = svg_path_for(prompt, None);
    let code_spans = inline_code_spans(line);
    let mut matches = Vec::new();
    for matched in image.captures_iter(line) {
        let Some(full) = matched.get(0) else {
            continue;
        };
        if is_escaped_at(line, full.start())
            || code_spans
                .iter()
                .any(|span| full.start() >= span.start && full.start() < span.end)
        {
            continue;
        }
        let Some(target) = matched
            .get(2)
            .or_else(|| matched.get(3))
            .map(|m| m.as_str())
        else {
            continue;
        };
        let Some(path_part) = target.split(['#', '?']).next() else {
            continue;
        };
        let decoded = decode_uri_component_lossy(path_part);
        if nonlocal.is_match(&decoded) || decoded.contains('\\') {
            continue;
        }
        let resolved = join_normalized(prompt_dir, Path::new(&decoded));
        let label = matched.get(1).map(|m| m.as_str()).unwrap_or("");
        let identified = label.strip_prefix(&IMAGE_PREFIX[2..]) == Some(id);
        let matches_path = |expected: &Path| {
            resolved == expected
                || canonicalize(&resolved).ok().is_some_and(|actual| {
                    canonicalize(expected).is_ok_and(|expected| actual == expected)
                })
        };
        let broken_or_unowned_card = is_pdd_cards_prompt_svg_link(&decoded)
            && (!resolved.is_file() || !project.possible_prompts(&resolved).any(|p| p.is_file()));
        if matches_path(card)
            || matches_path(&legacy)
            || broken_or_unowned_card
            || (identified && has_prompt_svg_filename(&decoded) && !resolved.is_file())
        {
            matches.push(full.range());
        }
    }
    matches
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_project(root: &Path) -> ProjectCards {
        ProjectCards {
            root: root.to_path_buf(),
            dir: root.join(".pdd/cards"),
            in_git: false,
        }
    }

    #[test]
    fn rewrites_edited_alt_text_without_dropping_trailing_prose() {
        let root = Path::new("/repo");
        let project = test_project(root);
        let prompt = root.join("prompts/cli/example.prompt.md");
        let card = root.join(".pdd/cards/cli/example.prompt.svg");
        let details =
            "<details><summary>Inputs, outputs &amp; dependencies</summary>\n</details>\n";
        for title in ["Inputs, outputs & dependencies of Example", "Edited title"] {
            let source = format!(
                "# Example\n\n![{title}](example.prompt.svg) Preserve **this**.\n\n{details}"
            );
            let updated =
                with_card_link(&source, &prompt, &card, root, "cli/example", &project).unwrap();
            assert!(updated.contains(
                "](../../.pdd/cards/cli/example.prompt.svg) Preserve **this**.\n\n<details>"
            ));
            assert_eq!(updated.matches("![").count(), 1);
            assert_eq!(
                with_card_link(&updated, &prompt, &card, root, "cli/example", &project).unwrap(),
                updated
            );
            let noncanonical = source.replace(
                "](example.prompt.svg)",
                "](../../.pdd/cards/cli/./example.prompt.svg)",
            );
            assert_eq!(
                with_card_link(&noncanonical, &prompt, &card, root, "cli/example", &project)
                    .unwrap(),
                updated
            );
        }
    }

    #[test]
    fn rewrites_only_generated_images_and_keeps_the_card_next_to_the_details() {
        let source = concat!(
            "# Example\r\n\r\n",
            "![Inputs, outputs and dependencies of cli/example](example.prompt.svg)\r\n",
            "![Inputs, outputs and dependencies of an API](https://example.invalid/example.prompt.svg)\r\n\r\n",
            "~~~md\r\n",
            "![Inputs, outputs and dependencies of demo](demo.prompt.svg)\r\n",
            "~~~\r\n\r\n",
            "Some prose.\r\n\r\n",
            "<details><summary>Inputs, outputs &amp; dependencies</summary>\r\n",
            "</details>\r\n",
        );
        let root = Path::new("/repo");
        let project = test_project(root);
        let prompt = root.join("prompts/cli/example.prompt.md");
        let card = root.join(".pdd/cards/cli/example with #.prompt.svg");
        let updated =
            with_card_link(source, &prompt, &card, root, "cli/example", &project).unwrap();
        assert!(updated.contains("](https://example.invalid/example.prompt.svg)\r\n"));
        assert!(updated.contains("](demo.prompt.svg)\r\n~~~"));
        assert!(!updated.contains("](example.prompt.svg)"));
        assert!(updated.contains(
            "Some prose.\r\n\r\n![Inputs, outputs and dependencies of cli/example](../../.pdd/cards/cli/example%20with%20%23.prompt.svg)\r\n\r\n<details>"
        ));
        assert_eq!(
            with_card_link(&updated, &prompt, &card, root, "cli/example", &project).unwrap(),
            updated
        );
    }

    #[test]
    fn repairs_broken_or_flat_pdd_cards_links_in_nested_prompts_without_duplicating() {
        let root = Path::new("/repo");
        let project = test_project(root);
        let prompt = root.join("prompts/orders/create.prompt.md");
        let card = root.join(".pdd/cards/orders/create.prompt.svg");
        let details =
            "<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n</details>\n";

        for wrong in [
            "../.pdd/cards/create.prompt.svg",
            "../../.pdd/cards/create.prompt.svg",
            ".pdd/cards/create.prompt.svg",
            "../../../.pdd/cards/orders/create.prompt.svg",
            "../../.pdd/cards/old-name.prompt.svg",
            "../../.pdd/cards/old/../gone.prompt.svg",
        ] {
            let source = format!(
                "# Create order\n\n## Appearance\n\n![Ready](views/ready__form.ui.svg)\n\n![Card]({wrong})\n\n{details}"
            );
            let updated =
                with_card_link(&source, &prompt, &card, root, "orders/create", &project).unwrap();
            assert!(
                updated.contains("![Ready](views/ready__form.ui.svg)"),
                "wrong={wrong}: must keep .ui.svg mockup: {updated}"
            );
            assert!(
                updated.contains(
                    "![Inputs, outputs and dependencies of orders/create](../../.pdd/cards/orders/create.prompt.svg)"
                ),
                "wrong={wrong}: missing canonical card link: {updated}"
            );
            assert!(
                !updated.contains(wrong),
                "wrong={wrong}: stale card link remained: {updated}"
            );
            assert_eq!(
                updated.matches("![").count(),
                2,
                "wrong={wrong}: expected exactly 1 mockup + 1 card link: {updated}"
            );
            assert_eq!(
                with_card_link(&updated, &prompt, &card, root, "orders/create", &project).unwrap(),
                updated,
                "wrong={wrong}: second draw must be idempotent"
            );
        }

        // Already-duplicated broken flat link + canonical link collapses cleanly to one link.
        let duplicated = format!(
            "# Create order\n\n![Flat](../.pdd/cards/create.prompt.svg)\n\n![Inputs, outputs and dependencies of orders/create](../../.pdd/cards/orders/create.prompt.svg)\n\n{details}"
        );
        let repaired =
            with_card_link(&duplicated, &prompt, &card, root, "orders/create", &project).unwrap();
        assert_eq!(repaired.matches("![").count(), 1, "{repaired}");
        assert!(
            !repaired.contains("../.pdd/cards/create.prompt.svg"),
            "{repaired}"
        );
        assert!(
            repaired.contains(
                "# Create order\n\n![Inputs, outputs and dependencies of orders/create](../../.pdd/cards/orders/create.prompt.svg)\n\n<details>"
            ),
            "{repaired}"
        );

        // Two card images on the same line collapse to a single canonical card link.
        let same_line = format!(
            "# Create order\n\n![Flat](../.pdd/cards/create.prompt.svg) ![Canonical](../../.pdd/cards/orders/create.prompt.svg)\n\n{details}"
        );
        let repaired_same_line =
            with_card_link(&same_line, &prompt, &card, root, "orders/create", &project).unwrap();
        assert_eq!(
            repaired_same_line.matches("![").count(),
            1,
            "{repaired_same_line}"
        );
        assert!(
            !repaired_same_line.contains("../.pdd/cards/create.prompt.svg"),
            "{repaired_same_line}"
        );
        assert!(
            repaired_same_line.contains(
                "![Inputs, outputs and dependencies of orders/create](../../.pdd/cards/orders/create.prompt.svg)\n\n<details>"
            ),
            "{repaired_same_line}"
        );

        // Path normalization & extension rules:
        assert!(!is_pdd_cards_prompt_svg_link(
            "../../.pdd/cards/../views/ready.prompt.svg"
        ));
        assert!(!is_pdd_cards_prompt_svg_link("../.pdd/cards/demo.ui.svg"));
        assert!(!is_pdd_cards_prompt_svg_link("assets/.pdd/cards/logo.png"));
        assert!(!is_pdd_cards_prompt_svg_link(
            "assets/.pdd/cards/foo.prompt.svg"
        ));
        assert!(is_pdd_cards_prompt_svg_link(
            "../.pdd/cards/create.prompt.svg"
        ));
        assert!(is_pdd_cards_prompt_svg_link(
            "../../.pdd/cards/./orders/create.prompt.svg"
        ));
        assert!(is_pdd_cards_prompt_svg_link(
            "../../.pdd/cards/old/../gone.prompt.svg"
        ));
    }

    #[test]
    fn preserves_non_card_images_and_other_live_prompt_cards() {
        let tmp = tempfile::tempdir().unwrap();
        let root = canonicalize(tmp.path()).unwrap();
        let prompt = root.join("prompts/orders/create.prompt.md");
        let card = root.join(".pdd/cards/orders/create.prompt.svg");
        let other_prompt = root.join("prompts/users/list.prompt.md");
        let other_card = root.join(".pdd/cards/users/list.prompt.svg");
        fs::create_dir_all(prompt.parent().unwrap()).unwrap();
        fs::create_dir_all(other_prompt.parent().unwrap()).unwrap();
        fs::create_dir_all(other_card.parent().unwrap()).unwrap();
        fs::write(&prompt, "# Create order\n").unwrap();
        fs::write(&other_prompt, "# List users\n").unwrap();
        fs::write(&other_card, "<svg/>").unwrap();
        let project = ProjectCards::for_target(&root, &prompt);
        let details =
            "<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n</details>\n";

        let source = format!(
            "# Create order\n\n![Logo](assets/.pdd/cards/logo.png)\n\n![Other card](../../.pdd/cards/users/list.prompt.svg)\n\n![Inputs, outputs and dependencies of orders/create](views/missing.ui.svg)\n\n![Preview](../.pdd/cards/demo.ui.svg)\n\n{details}"
        );
        let updated =
            with_card_link(&source, &prompt, &card, &root, "orders/create", &project).unwrap();
        assert!(
            updated.contains("![Logo](assets/.pdd/cards/logo.png)"),
            "earlier .png must be preserved: {updated}"
        );
        assert!(
            updated.contains("![Other card](../../.pdd/cards/users/list.prompt.svg)"),
            "another live prompt card must be preserved: {updated}"
        );
        assert!(
            updated.contains(
                "![Inputs, outputs and dependencies of orders/create](views/missing.ui.svg)"
            ),
            "missing .ui.svg with matching alt text must be preserved: {updated}"
        );
        assert!(
            updated.contains("![Preview](../.pdd/cards/demo.ui.svg)"),
            "adjacent .ui.svg under .pdd/cards/ must be preserved: {updated}"
        );
        assert!(
            updated.contains(
                "![Inputs, outputs and dependencies of orders/create](../../.pdd/cards/orders/create.prompt.svg)\n\n<details>"
            ),
            "canonical card link must be inserted before details: {updated}"
        );
        assert_eq!(updated.matches("![").count(), 5, "{updated}");
        assert_eq!(
            with_card_link(&updated, &prompt, &card, &root, "orders/create", &project).unwrap(),
            updated
        );
    }
}
