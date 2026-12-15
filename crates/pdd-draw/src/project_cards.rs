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
        if index < opening && !markdown::update_fence(lines[index], &mut fence) && fence.is_none() {
            if let Some(image) = card_image_span(line, prompt, card, id) {
                let adjacent = lines[index + 1..opening]
                    .iter()
                    .all(|line| line.trim().is_empty());
                let before = &line[..image.start];
                let after = &line[image.end..];
                if adjacent {
                    output.push_str(before);
                    output.push_str(&link);
                    output.push_str(after);
                    found_adjacent_link = true;
                } else if !after.trim().is_empty() {
                    output.push_str(before);
                    output.push_str(after.trim_start_matches([' ', '\t']));
                }
                continue;
            }
        }
        output.push_str(line);
    }
    Ok(output)
}

fn card_image_span(line: &str, prompt: &Path, card: &Path, id: &str) -> Option<Range<usize>> {
    static IMAGE: OnceLock<Regex> = OnceLock::new();
    static NONLOCAL: OnceLock<Regex> = OnceLock::new();
    let image = IMAGE.get_or_init(|| {
        Regex::new(
            r#"^ {0,3}(!\[([^\[\]\r\n]*)\]\(\s*(?:<([^>\r\n]+)>|([^()\s<>]+))(?:[ \t]+(?:"[^"\r\n]*"|'[^'\r\n]*'))?[ \t]*\))"#,
        ).expect("image regex")
    });
    let nonlocal =
        NONLOCAL.get_or_init(|| Regex::new(r"(?i)^(?:[a-z][a-z0-9+.-]*:|/|#)").expect("URI regex"));
    let matched = image.captures(line)?;
    let target = matched.get(3).or_else(|| matched.get(4))?.as_str();
    let decoded = decode_uri_component_lossy(target.split(['#', '?']).next()?);
    if nonlocal.is_match(&decoded) || decoded.contains('\\') {
        return None;
    }
    let resolved = join_normalized(prompt.parent()?, Path::new(&decoded));
    let legacy = svg_path_for(prompt, None);
    let label = matched.get(2)?.as_str();
    let identified = label.strip_prefix(&IMAGE_PREFIX[2..]) == Some(id);
    let matches_path = |expected: &Path| {
        resolved == expected
            || canonicalize(&resolved).ok().is_some_and(|actual| {
                canonicalize(expected).is_ok_and(|expected| actual == expected)
            })
    };
    if matches_path(card) || matches_path(&legacy) || (identified && !resolved.is_file()) {
        Some(matched.get(1)?.range())
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewrites_edited_alt_text_without_dropping_trailing_prose() {
        let root = Path::new("/repo");
        let prompt = root.join("prompts/cli/example.prompt.md");
        let card = root.join(".pdd/cards/cli/example.prompt.svg");
        let details =
            "<details><summary>Inputs, outputs &amp; dependencies</summary>\n</details>\n";
        for title in ["Inputs, outputs & dependencies of Example", "Edited title"] {
            let source = format!(
                "# Example\n\n![{title}](example.prompt.svg) Preserve **this**.\n\n{details}"
            );
            let updated = with_card_link(&source, &prompt, &card, root, "cli/example").unwrap();
            assert!(updated.contains(
                "](../../.pdd/cards/cli/example.prompt.svg) Preserve **this**.\n\n<details>"
            ));
            assert_eq!(updated.matches("![").count(), 1);
            assert_eq!(
                with_card_link(&updated, &prompt, &card, root, "cli/example").unwrap(),
                updated
            );
            let noncanonical = source.replace(
                "](example.prompt.svg)",
                "](../../.pdd/cards/cli/./example.prompt.svg)",
            );
            assert_eq!(
                with_card_link(&noncanonical, &prompt, &card, root, "cli/example").unwrap(),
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
