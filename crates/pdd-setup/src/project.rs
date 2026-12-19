// Prompt: prompts/cli/project-setup.prompt.md

use pdd_core::test_runner::detect_repo_test_command;
use pdd_infra::fs_safe::open_options_mode;
use pdd_infra::git::git_root;
use pdd_infra::project_ignore::{upgrade_project_ignore, IgnoreUpgrade};
use pdd_infra::subprocess::lookup_env_ci;
use std::collections::{BTreeMap, HashSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

mod block_check;
mod global_file;
pub use block_check::{
    find_deprecated_refs, global_instruction_candidates, inspect_global_pdd_blocks,
    inspect_pdd_block_bytes, inspect_pdd_blocks, BlockScope, BlockState, InspectedBlockStatus,
    InspectedInstructionFile,
};
#[cfg(windows)]
pub(crate) use global_file::global_instruction_owned_by_user;

const START: &str = "<!-- pdd:start -->";
const END: &str = "<!-- pdd:end -->";

const GITATTRIBUTES_PROMPT_SVG_RULE: &str = "*.prompt.svg linguist-generated=true eol=lf";

pub const PDD_BLOCK: &str = concat!(
    "<!-- pdd:start -->\n",
    "Build and run new apps, features, and behavior changes in Prompt Space first — write zero implementation code until the user asks to move to Code Space.\n",
    "Author or update the owning `.prompt.md`, diagrams (`pdd draw`), and Story cases, then prove and run them live on the Prompt Interpreter (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`) so the user can use and iterate on the working app directly in Prompt Space.\n",
    "If Prompt Interpreter checks fail or are unavailable, stop and report the blocker. Do not write implementation code past that blocker unless the person explicitly opts out. If the Interpreter is unavailable, help the person check `pdd request-access --status` and finish access with `gh auth login` and `pdd request-access` as needed.\n",
    "Move to Code Space only when the user asks (and verify against the same Story cases and repo checks). Follow the installed `pdd` skill (`$pdd` in Codex; `/pdd` in Claude Code, Gemini, and Antigravity).\n",
    "<!-- pdd:end -->",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectStack {
    pub language: Option<String>,
    pub test_command: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetupProjectOutcome {
    pub file: PathBuf,
    pub files: Vec<PathBuf>,
    pub updated_files: Vec<PathBuf>,
    pub changed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InitProjectOutcome {
    pub root: PathBuf,
    pub in_git: bool,
    pub file: PathBuf,
    pub files: Vec<PathBuf>,
    pub updated_files: Vec<PathBuf>,
    pub changed: bool,
    pub gitattributes_changed: bool,
    pub project_ignore: IgnoreUpgrade,
    pub language: Option<String>,
    pub test_command: Option<String>,
}

pub fn detect_project_stack(root: &Path) -> ProjectStack {
    if root.as_os_str().is_empty() {
        return ProjectStack {
            language: None,
            test_command: None,
        };
    }
    let has = |name: &str| root.join(name).exists();

    let language = if has("package.json") {
        Some(if has("tsconfig.json") {
            "typescript"
        } else {
            "javascript"
        })
    } else if has("pyproject.toml") || has("pytest.ini") || has("setup.py") {
        Some("python")
    } else if has("go.mod") {
        Some("go")
    } else if has("Cargo.toml") {
        Some("rust")
    } else if has("Gemfile") {
        Some("ruby")
    } else if has("pom.xml") || has("build.gradle") || has("build.gradle.kts") {
        Some("java")
    } else {
        None
    };
    ProjectStack {
        language: language.map(String::from),
        test_command: detect_repo_test_command(root),
    }
}

fn instruction_error(file: &Path, reason: &str, invariant: &str, fix: &str) -> String {
    format!(
        "{}: {reason}\n  Invariant: {invariant}\n  Fix: {fix}\n  Rerun: pdd init",
        file.display()
    )
}

fn target_error(file: &Path, reason: &str) -> String {
    instruction_error(
        file,
        reason,
        "Instruction targets must be readable regular files inside the project root.",
        "Use a readable regular file or repair the symbolic link to point to one inside the project.",
    )
}

fn entry_metadata(file: &Path) -> Result<Option<fs::Metadata>, String> {
    match fs::symlink_metadata(file) {
        Ok(metadata) => Ok(Some(metadata)),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(target_error(file, &format!("cannot inspect entry: {err}"))),
    }
}

fn resolve_target(
    file: &Path,
    root: &Path,
    entry: Option<&fs::Metadata>,
) -> Result<(PathBuf, Option<fs::Metadata>), String> {
    let Some(entry) = entry else {
        return Ok((file.to_path_buf(), None));
    };
    if entry.is_symlink() {
        let target = fs::canonicalize(file)
            .map_err(|err| target_error(file, &format!("cannot resolve symbolic link: {err}")))?;
        if !target.starts_with(root) {
            return Err(target_error(
                file,
                "symbolic link points outside the project root",
            ));
        }
        let metadata = fs::symlink_metadata(&target).map_err(|err| {
            target_error(file, &format!("cannot inspect symbolic link target: {err}"))
        })?;
        if !metadata.is_file() {
            return Err(target_error(
                file,
                "symbolic link target is not a regular file",
            ));
        }
        return Ok((target, Some(metadata)));
    }
    if !entry.is_file() {
        return Err(target_error(file, "target is not a regular file"));
    }
    Ok((file.to_path_buf(), Some(entry.clone())))
}

fn write_atomic_regular(file: &Path, content: &[u8], mode: u32) -> Result<(), String> {
    let tmp = file.with_extension(format!("pdd-tmp-{}", uuid::Uuid::new_v4()));
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    open_options_mode(&mut opts, 0o600);
    let mut f = opts.open(&tmp).map_err(|err| {
        format!(
            "{}: cannot create sibling temporary file: {err}",
            file.display()
        )
    })?;
    let res = (|| -> std::io::Result<()> {
        f.write_all(content)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            f.set_permissions(fs::Permissions::from_mode(mode))?;
        }
        #[cfg(not(unix))]
        let _ = mode;
        drop(f);
        fs::rename(&tmp, file)
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res.map_err(|err| format!("{}: {err}", file.display()))
}

fn detect_claude_code(env: &BTreeMap<String, String>) -> bool {
    let home = lookup_env_ci(env, "HOME")
        .or_else(|| lookup_env_ci(env, "USERPROFILE"))
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_default();
    let claude_dir = env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".claude"));
    let claude_file = if env.get("CLAUDE_CONFIG_DIR").is_some_and(|s| !s.is_empty()) {
        claude_dir.join(".claude.json")
    } else {
        home.join(".claude.json")
    };
    if !claude_file.as_os_str().is_empty() && claude_file.exists() {
        return true;
    }
    if !claude_dir.as_os_str().is_empty()
        && (claude_dir.join("settings.json").exists() || claude_dir.join("plugins").exists())
    {
        return true;
    }
    crate::skills::executable_on_path("claude", env)
}

fn metadata_mode(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o7777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0o644
    }
}

fn plan_instruction_content(file: &Path, old: &[u8]) -> Result<Vec<u8>, String> {
    instruction_content(old).ok_or_else(|| marker_error(file))
}

fn instruction_content(old: &[u8]) -> Option<Vec<u8>> {
    let mut start = None;
    let mut end = None;
    let mut offset = 0;
    for raw_line in old.split_inclusive(|&byte| byte == b'\n') {
        let line = match raw_line.strip_suffix(b"\n") {
            Some(line) => line.strip_suffix(b"\r").unwrap_or(line),
            None => raw_line,
        };
        let duplicate = if line == START.as_bytes() {
            start.replace(offset).is_some()
        } else if line == END.as_bytes() {
            end.replace(offset + line.len()).is_some()
        } else {
            false
        };
        if duplicate {
            return None;
        }
        offset += raw_line.len();
    }
    // Appending after a lone final CR completes it as CRLF. Use that
    // line ending for the new block so a subsequent init is a no-op.
    let complete_crlf = start.is_none() && end.is_none() && old.ends_with(b"\r");
    let eol = if complete_crlf || old.windows(2).any(|pair| pair == b"\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let block = PDD_BLOCK.replace('\n', eol);
    let mut text = Vec::new();
    match (start, end) {
        (None, None) => {
            text.extend(old);
            if !old.is_empty() {
                if complete_crlf {
                    text.push(b'\n');
                } else if !old.ends_with(b"\n") {
                    text.extend(eol.as_bytes());
                }
                text.extend(eol.as_bytes());
            }
            text.extend(block.as_bytes());
            text.extend(eol.as_bytes());
        }
        (Some(start), Some(end)) if start < end => {
            text.extend(&old[..start]);
            text.extend(block.as_bytes());
            text.extend(&old[end..]);
        }
        _ => return None,
    }
    Some(text)
}

fn marker_error(file: &Path) -> String {
    instruction_error(
        file,
        &format!("expected exactly one {START} line followed by one {END} line"),
        "Managed markers must be balanced and ordered to preserve surrounding instructions.",
        "Repair the marker pair or remove all managed marker lines.",
    )
}

#[derive(Debug, PartialEq, Eq)]
struct FileSnapshot {
    modified: Option<std::time::SystemTime>,
    mode: u32,
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
}

impl FileSnapshot {
    fn from_metadata(metadata: &fs::Metadata) -> Self {
        #[cfg(unix)]
        use std::os::unix::fs::MetadataExt;
        Self {
            modified: metadata.modified().ok(),
            mode: metadata_mode(metadata),
            #[cfg(unix)]
            identity: (
                metadata.dev(),
                metadata.ino(),
                metadata.ctime(),
                metadata.ctime_nsec(),
            ),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct InstructionTarget {
    path: PathBuf,
    state: Option<FileSnapshot>,
    old: Vec<u8>,
    content: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstructionChange {
    Create,
    Update,
}

/// Read-only repository setup preview. Apply rechecks the worktree and the
/// instruction inputs before writing any of the planned files.
#[derive(Debug, PartialEq, Eq)]
pub struct ProjectPlan {
    root: PathBuf,
    entries: Vec<(PathBuf, Option<FileSnapshot>)>,
    targets: Vec<InstructionTarget>,
}

impl ProjectPlan {
    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn changes(&self) -> impl Iterator<Item = (InstructionChange, &Path)> {
        self.targets
            .iter()
            .filter(|target| target.old != target.content)
            .map(|target| {
                let change = if target.state.is_some() {
                    InstructionChange::Update
                } else {
                    InstructionChange::Create
                };
                (
                    change,
                    target
                        .path
                        .strip_prefix(&self.root)
                        .expect("validated target"),
                )
            })
    }

    pub fn apply(
        self,
        cwd: &Path,
        env: &BTreeMap<String, String>,
    ) -> Result<SetupProjectOutcome, String> {
        if preview_repository_setup(cwd, env)?.as_ref() != Some(&self) {
            return Err(format!(
                "{}: repository instructions changed after the preview. Rerun pdd init or pdd setup to review them.",
                self.root.display()
            ));
        }
        self.write()
    }

    fn write(self) -> Result<SetupProjectOutcome, String> {
        let mut updated_files = Vec::new();
        let mut files = Vec::new();
        for target in self.targets {
            if target.old != target.content {
                let mode = target.state.map_or(0o644, |state| state.mode);
                write_atomic_regular(&target.path, &target.content, mode)?;
                updated_files.push(target.path.clone());
            }
            files.push(target.path);
        }
        Ok(SetupProjectOutcome {
            file: files[0].clone(),
            files,
            changed: !updated_files.is_empty(),
            updated_files,
        })
    }
}

fn plan_project(cwd: &Path, env: &BTreeMap<String, String>) -> Result<ProjectPlan, String> {
    let root = fs::canonicalize(cwd).map_err(|err| format!("{}: {err}", cwd.display()))?;
    let mut entries = Vec::new();
    let mut targets = Vec::new();
    let mut seen = HashSet::new();
    for name in ["AGENTS.md", "CLAUDE.md"] {
        let file = root.join(name);
        let entry = entry_metadata(&file)?;
        if name == "CLAUDE.md" && entry.is_none() && !detect_claude_code(env) {
            continue;
        }
        let (path, metadata) = resolve_target(&file, &root, entry.as_ref())?;
        entries.push((
            path.clone(),
            entry.as_ref().map(FileSnapshot::from_metadata),
        ));
        if seen.insert(path.clone()) {
            let old = if metadata.is_some() {
                fs::read(&path)
                    .map_err(|err| target_error(&path, &format!("cannot read target: {err}")))?
            } else {
                Vec::new()
            };
            let content = plan_instruction_content(&path, &old)?;
            let state = metadata.as_ref().map(FileSnapshot::from_metadata);
            targets.push(InstructionTarget {
                path,
                state,
                old,
                content,
            });
        }
    }
    Ok(ProjectPlan {
        root,
        entries,
        targets,
    })
}

pub fn preview_repository_setup(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Option<ProjectPlan>, String> {
    git_root(cwd)
        .map(|root| plan_project(&root, env))
        .transpose()
}

pub fn setup_project_with_env(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<SetupProjectOutcome, String> {
    plan_project(cwd, env)?.write()
}

pub fn setup_project(cwd: &Path) -> Result<SetupProjectOutcome, String> {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    setup_project_with_env(cwd, &env)
}

fn plan_gitattributes_content(old: &[u8]) -> Vec<u8> {
    let missing_rules = [
        ("*.prompt.svg", GITATTRIBUTES_PROMPT_SVG_RULE),
        (
            ".pdd/cards/**",
            ".pdd/cards/** linguist-generated=true eol=lf",
        ),
    ]
    .into_iter()
    .filter(|(pattern, _)| {
        !old.split(|&b| b == b'\n')
            .filter_map(|line| std::str::from_utf8(line).ok())
            .any(|line| {
                let mut parts = line.split_whitespace();
                parts.next() == Some(pattern)
                    && parts.any(|attr| {
                        matches!(attr, "linguist-generated=true" | "linguist-generated")
                    })
            })
    })
    .map(|(_, rule)| rule)
    .collect::<Vec<_>>();
    if missing_rules.is_empty() {
        return old.to_vec();
    }
    let complete_crlf = old.ends_with(b"\r");
    let eol = if complete_crlf || old.windows(2).any(|pair| pair == b"\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let mut text = Vec::with_capacity(old.len() + GITATTRIBUTES_PROMPT_SVG_RULE.len() + 4);
    text.extend_from_slice(old);
    if !old.is_empty() {
        if complete_crlf {
            text.push(b'\n');
        } else if !old.ends_with(b"\n") {
            text.extend_from_slice(eol.as_bytes());
        }
    }
    for rule in missing_rules {
        text.extend_from_slice(rule.as_bytes());
        text.extend_from_slice(eol.as_bytes());
    }
    text
}

fn plan_gitattributes(root: &Path) -> Result<InstructionTarget, String> {
    let canonical_root =
        fs::canonicalize(root).map_err(|err| format!("{}: {err}", root.display()))?;
    let file = canonical_root.join(".gitattributes");
    let entry = entry_metadata(&file)?;
    let (path, metadata) = resolve_target(&file, &canonical_root, entry.as_ref())?;
    let old = if metadata.is_some() {
        fs::read(&path).map_err(|err| target_error(&path, &format!("cannot read target: {err}")))?
    } else {
        Vec::new()
    };
    let content = plan_gitattributes_content(&old);
    let state = metadata.as_ref().map(FileSnapshot::from_metadata);
    Ok(InstructionTarget {
        path,
        state,
        old,
        content,
    })
}

pub fn init_project_with_env(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<InitProjectOutcome, String> {
    let repo_root = git_root(cwd);
    let in_git = repo_root.is_some();
    let root = repo_root.unwrap_or_else(|| cwd.to_path_buf());
    let plan = plan_project(&root, env)?;
    let gitattributes = plan_gitattributes(&root)?;
    let setup = plan.write()?;
    let gitattributes_changed = gitattributes.old != gitattributes.content;
    if gitattributes_changed {
        let mode = gitattributes.state.map_or(0o644, |state| state.mode);
        write_atomic_regular(&gitattributes.path, &gitattributes.content, mode)?;
    }
    let project_ignore = upgrade_project_ignore(&root)?;
    let stack = detect_project_stack(&root);
    Ok(InitProjectOutcome {
        root,
        in_git,
        file: setup.file,
        files: setup.files,
        updated_files: setup.updated_files,
        changed: setup.changed || gitattributes_changed || project_ignore == IgnoreUpgrade::Updated,
        gitattributes_changed,
        project_ignore,
        language: stack.language,
        test_command: stack.test_command,
    })
}

pub fn init_project(cwd: &Path) -> Result<InitProjectOutcome, String> {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    init_project_with_env(cwd, &env)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GlobalPromptSpaceOutcome {
    pub updated_files: Vec<PathBuf>,
    pub unchanged_files: Vec<PathBuf>,
    pub errors: Vec<GlobalInstructionError>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GlobalInstructionError {
    pub path: PathBuf,
    pub reason: String,
    pub fix: &'static str,
}

/// Resolve the global user-level instruction files strictly for detected coding agents.
///
/// Mapping:
/// - `codex` -> `$CODEX_HOME/AGENTS.md` (when absolute) or `<home>/.codex/AGENTS.md`
/// - `claude` -> `$CLAUDE_CONFIG_DIR/CLAUDE.md` (when absolute) or `<home>/.claude/CLAUDE.md`
/// - `gemini` / `agy` -> `<home>/.gemini/GEMINI.md`
pub fn global_prompt_space_targets(
    home: &Path,
    env: &BTreeMap<String, String>,
    detected_agents: &[&str],
) -> Vec<PathBuf> {
    let mut targets = Vec::new();
    let mut seen = HashSet::new();
    let codex_home = crate::skills::parse_abs_env_path(env, "CODEX_HOME");
    let claude_config_dir = crate::skills::parse_abs_env_path(env, "CLAUDE_CONFIG_DIR");
    let has_home = !home.as_os_str().is_empty();

    let mut push_unique = |path: PathBuf| {
        if seen.insert(path.clone()) {
            targets.push(path);
        }
    };

    for &agent in detected_agents {
        match agent {
            "codex" => {
                if let Some(ref ch) = codex_home {
                    push_unique(ch.join("AGENTS.md"));
                } else if has_home {
                    push_unique(home.join(".codex").join("AGENTS.md"));
                }
            }
            "claude" => {
                if let Some(ref cc) = claude_config_dir {
                    push_unique(cc.join("CLAUDE.md"));
                } else if has_home {
                    push_unique(home.join(".claude").join("CLAUDE.md"));
                }
            }
            "gemini" | "agy" if has_home => {
                push_unique(home.join(".gemini").join("GEMINI.md"));
            }
            _ => {}
        }
    }
    targets
}

/// Insert or update the block independently for each detected agent.
pub fn apply_global_prompt_space_default(
    home: &Path,
    env: &BTreeMap<String, String>,
    detected_agents: &[&str],
) -> GlobalPromptSpaceOutcome {
    let mut outcome = GlobalPromptSpaceOutcome {
        updated_files: Vec::new(),
        unchanged_files: Vec::new(),
        errors: Vec::new(),
    };
    for path in global_prompt_space_targets(home, env, detected_agents) {
        match global_file::update(&path) {
            Ok(true) => outcome.updated_files.push(path),
            Ok(false) => outcome.unchanged_files.push(path),
            Err((reason, fix)) => outcome
                .errors
                .push(GlobalInstructionError { path, reason, fix }),
        }
    }
    outcome
}

/// Auto-refresh stale `<!-- pdd:start -->`...`<!-- pdd:end -->` spans inside already-existing
/// user-global instruction files only. Never creates new files, never edits text outside the
/// markers, and never touches repository files.
pub fn refresh_existing_global_pdd_blocks(
    home: &Path,
    env: &BTreeMap<String, String>,
) -> GlobalPromptSpaceOutcome {
    let mut outcome = GlobalPromptSpaceOutcome {
        updated_files: Vec::new(),
        unchanged_files: Vec::new(),
        errors: Vec::new(),
    };
    let mut seen_canon = HashSet::new();

    for path in global_instruction_candidates(home, env) {
        let Ok(canon) = fs::canonicalize(&path) else {
            continue;
        };
        if !seen_canon.insert(canon) {
            continue;
        }
        match global_file::refresh_existing(&path) {
            Ok(global_file::RefreshOutcome::Updated) => outcome.updated_files.push(path),
            Ok(global_file::RefreshOutcome::Unchanged) => outcome.unchanged_files.push(path),
            Ok(global_file::RefreshOutcome::Skipped) => {}
            Err((reason, fix)) => outcome
                .errors
                .push(GlobalInstructionError { path, reason, fix }),
        }
    }
    outcome
}

#[derive(Debug, Clone)]
pub struct SyncSkillsAndBlocksOutcome {
    pub updated: Vec<PathBuf>,
    pub updated_instructions: Vec<PathBuf>,
    pub errors: Vec<(PathBuf, String)>,
    pub newer_skills: Vec<crate::skills::NewerSkillEntry>,
    pub warnings: Vec<String>,
}

/// Sync owned user skills (once per CLI version unless forced) and, on that sync pass
/// when no strictly newer skills are installed, refresh stale existing global PDD
/// instruction blocks fail-open.
pub fn sync_owned_user_skills_and_global_blocks(
    opts: &crate::skills::SyncSkillsOptions<'_>,
) -> SyncSkillsAndBlocksOutcome {
    let skills = crate::skills::sync_owned_user_skills(opts);
    let mut warnings = skills.warnings;
    let updated_instructions = if skills.ran_version_sync && skills.newer_skills.is_empty() {
        let mut env_copy = opts.env.clone();
        if let Some(cc) = opts.claude_config_dir {
            env_copy.insert(
                "CLAUDE_CONFIG_DIR".to_string(),
                cc.to_string_lossy().into_owned(),
            );
        }
        if let Some(ch) = opts.codex_home {
            env_copy.insert("CODEX_HOME".to_string(), ch.to_string_lossy().into_owned());
        }
        let home_str = opts.home.to_string_lossy().into_owned();
        let home_opt = (!home_str.is_empty()).then_some(home_str.as_str());
        let outcome = refresh_existing_global_pdd_blocks(opts.home, &env_copy);
        for err in outcome.errors {
            let shown = pdd_infra::path::display_path(&err.path.to_string_lossy(), home_opt);
            warnings.push(format!("Warning: {shown}: {} ({})", err.reason, err.fix));
        }
        outcome.updated_files
    } else {
        Vec::new()
    };
    SyncSkillsAndBlocksOutcome {
        updated: skills.updated,
        updated_instructions,
        errors: skills.errors,
        newer_skills: skills.newer_skills,
        warnings,
    }
}
