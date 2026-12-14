// Prompt: prompts/cli/prompt-draw.prompt.md

use crate::paths::{canonicalize, join_normalized, ordinary_drive_path};
use crate::{markdown, svg_path_for, svg_path_for_relative, DrawError};
use pdd_infra::git::{git_exec, git_root};
use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const IMAGE_PREFIX: &str = "![Inputs, outputs and dependencies of ";
pub(crate) const IGNORED_CARDS_WARNING: &str =
    "Warning: Git ignores .pdd/cards/; update your Git ignore rules so prompt cards can be committed.";

pub(crate) struct ProjectCards {
    pub root: PathBuf,
    pub dir: PathBuf,
    in_git: bool,
}

impl ProjectCards {
    pub fn new(cwd: &Path) -> Self {
        let worktree = git_root(cwd);
        let in_git = worktree.is_some();
        let root = worktree.map_or_else(|| cwd.to_path_buf(), ordinary_drive_path);
        let dir = root.join(".pdd").join("cards");
        Self { root, dir, in_git }
    }

    pub fn resolve_target(&self, path: PathBuf) -> PathBuf {
        if path.starts_with(&self.root) {
            return path;
        }

        // Resolve aliases above the worktree, keeping any symlinks beneath it
        // visible to the existing prompt and output path checks.
        let ancestors: Vec<_> = path.ancestors().collect();
        for ancestor in ancestors.into_iter().rev().filter(|path| path.is_dir()) {
            if let Ok(resolved) = canonicalize(ancestor) {
                if resolved.starts_with(&self.root) {
                    let tail = path.strip_prefix(ancestor).expect("ancestor is a prefix");
                    return join_normalized(&resolved, tail);
                }
            }
        }
        path
    }

    pub fn path_for(&self, prompt: &Path) -> Option<PathBuf> {
        let base = if prompt.starts_with(self.root.join("prompts")) {
            self.root.join("prompts")
        } else {
            self.root.clone()
        };
        prompt.strip_prefix(&base).ok()?;
        Some(svg_path_for_relative(prompt, Some(&base), Some(&self.dir)))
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

    pub fn orphan_in_scope(&self, card: &Path, walked: &[PathBuf]) -> bool {
        let Ok(rel) = card.strip_prefix(&self.dir) else {
            return false;
        };
        let Some(name) = rel.to_str().and_then(|p| p.strip_suffix(".prompt.svg")) else {
            return false;
        };
        let prompt = format!("{name}.prompt.md");
        let relative = Path::new(&prompt);
        let possible = [
            join_normalized(&self.root, relative),
            join_normalized(&self.root.join("prompts"), relative),
        ];
        possible
            .iter()
            .any(|p| walked.iter().any(|dir| p.starts_with(dir)))
            && !possible
                .iter()
                .any(|p| p.is_file() && !walked.iter().any(|dir| p.starts_with(dir)))
    }
}

pub(crate) fn with_card_link(
    source: &str,
    prompt: &Path,
    card: &Path,
    root: &Path,
    id: &str,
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
    for (index, line) in source.split_inclusive('\n').enumerate() {
        if index == opening && !found_adjacent_link {
            if opening > 0 && !output.ends_with(&format!("{eol}{eol}")) {
                output.push_str(eol);
            }
            output.push_str(&link);
            output.push_str(eol);
            output.push_str(eol);
        }
        if index < opening
            && !markdown::update_fence(lines[index], &mut fence)
            && fence.is_none()
            && is_card_image(lines[index], id)
        {
            if lines[index + 1..opening]
                .iter()
                .all(|line| line.trim().is_empty())
            {
                output.push_str(&link);
                output.push_str(if line.ends_with("\r\n") { "\r\n" } else { "\n" });
                found_adjacent_link = true;
            }
        } else {
            output.push_str(line);
        }
    }
    Ok(output)
}

fn is_card_image(line: &str, id: &str) -> bool {
    let Some((label, target)) = line
        .trim()
        .strip_prefix(IMAGE_PREFIX)
        .and_then(|line| line.split_once("]("))
    else {
        return false;
    };
    let target = target.trim_start_matches('<').trim_end_matches([')', '>']);
    !target.contains("://")
        && !target.starts_with("//")
        && (label == id || target.ends_with(".prompt.svg"))
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let prompt = root.join("prompts/cli/example.prompt.md");
        let card = root.join(".pdd/cards/cli/example with #.prompt.svg");
        let updated = with_card_link(source, &prompt, &card, root, "cli/example").unwrap();
        assert!(updated.contains("](https://example.invalid/example.prompt.svg)\r\n"));
        assert!(updated.contains("](demo.prompt.svg)\r\n~~~"));
        assert!(!updated.contains("](example.prompt.svg)"));
        assert!(updated.contains(
            "Some prose.\r\n\r\n![Inputs, outputs and dependencies of cli/example](../../.pdd/cards/cli/example%20with%20%23.prompt.svg)\r\n\r\n<details>"
        ));
        assert_eq!(
            with_card_link(&updated, &prompt, &card, root, "cli/example").unwrap(),
            updated
        );
    }
}
