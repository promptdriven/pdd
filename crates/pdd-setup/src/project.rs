// Prompt: prompts/cli/project-setup.prompt.md

use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow_nonblock};
use pdd_infra::git::git_root;
use pdd_infra::subprocess::lookup_env_ci;
use std::collections::{BTreeMap, HashSet};
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

const START: &str = "<!-- pdd:start -->";
const END: &str = "<!-- pdd:end -->";

pub const GITATTRIBUTES_PROMPT_SVG_RULE: &str = "*.prompt.svg linguist-generated=true eol=lf";

pub const PDD_BLOCK: &str = concat!(
    "<!-- pdd:start -->\n",
    "Build and run new apps, features, and behavior changes in Prompt Space first — write zero implementation code until the user asks to move to Code Space.\n",
    "Author or update the owning `.prompt.md`, diagrams (`pdd draw`), and Story cases, then prove and run them live on the Prompt Interpreter (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`) so the user can use and iterate on the working app directly in Prompt Space.\n",
    "If the Prompt Interpreter is unavailable, tell the person and help them check `pdd request-access --status` and finish access with `gh auth login` and `pdd request-access` as needed. Wait to write code until Prompt Space works.\n",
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

    if has("package.json") {
        let pkg = read_json_object_quiet(&root.join("package.json"));
        let raw_test = pkg
            .as_ref()
            .and_then(|o| o.get("scripts"))
            .and_then(|s| s.as_object())
            .and_then(|s| s.get("test"))
            .and_then(|v| v.as_str())
            .map(str::trim)
            .unwrap_or("");
        let has_real_test =
            !raw_test.is_empty() && !raw_test.to_ascii_lowercase().contains("no test specified");
        let pm = if has("pnpm-lock.yaml") {
            "pnpm"
        } else if has("yarn.lock") {
            "yarn"
        } else if has("bun.lock") || has("bun.lockb") {
            "bun"
        } else {
            "npm"
        };
        let language = if has("tsconfig.json") {
            "typescript"
        } else {
            "javascript"
        };
        return ProjectStack {
            language: Some(language.to_string()),
            test_command: has_real_test.then(|| format!("{pm} test")),
        };
    }

    if has("pyproject.toml") || has("pytest.ini") || has("setup.py") {
        let cmd = if has("uv.lock") {
            "uv run pytest"
        } else {
            "pytest"
        };
        return ProjectStack {
            language: Some("python".to_string()),
            test_command: Some(cmd.to_string()),
        };
    }
    if has("go.mod") {
        return ProjectStack {
            language: Some("go".to_string()),
            test_command: Some("go test ./...".to_string()),
        };
    }
    if has("Cargo.toml") {
        return ProjectStack {
            language: Some("rust".to_string()),
            test_command: Some("cargo test".to_string()),
        };
    }
    if has("Gemfile") {
        let cmd = if has(".rspec") {
            "bundle exec rspec"
        } else {
            "bundle exec rake test"
        };
        return ProjectStack {
            language: Some("ruby".to_string()),
            test_command: Some(cmd.to_string()),
        };
    }
    if has("pom.xml") {
        return ProjectStack {
            language: Some("java".to_string()),
            test_command: Some("mvn test".to_string()),
        };
    }
    if has("build.gradle") || has("build.gradle.kts") {
        let cmd = if has("gradlew") {
            "./gradlew test"
        } else {
            "gradle test"
        };
        return ProjectStack {
            language: Some("java".to_string()),
            test_command: Some(cmd.to_string()),
        };
    }
    ProjectStack {
        language: None,
        test_command: None,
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
    let has_rule = old
        .split(|&b| b == b'\n')
        .map(|raw| raw.strip_suffix(b"\r").unwrap_or(raw))
        .any(|line| {
            let Ok(text) = std::str::from_utf8(line) else {
                return false;
            };
            let trimmed = text.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                return false;
            }
            let mut parts = trimmed.split_whitespace();
            let pattern = parts.next();
            pattern == Some("*.prompt.svg")
                && parts
                    .any(|attr| attr == "linguist-generated=true" || attr == "linguist-generated")
        });
    if has_rule {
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
    text.extend_from_slice(GITATTRIBUTES_PROMPT_SVG_RULE.as_bytes());
    text.extend_from_slice(eol.as_bytes());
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
    let stack = detect_project_stack(&root);
    Ok(InitProjectOutcome {
        root,
        in_git,
        file: setup.file,
        files: setup.files,
        updated_files: setup.updated_files,
        changed: setup.changed || gitattributes_changed,
        gitattributes_changed,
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
        match update_global_instruction(&path) {
            Ok(true) => outcome.updated_files.push(path),
            Ok(false) => outcome.unchanged_files.push(path),
            Err((reason, fix)) => outcome
                .errors
                .push(GlobalInstructionError { path, reason, fix }),
        }
    }
    outcome
}

fn update_global_instruction(path: &Path) -> Result<bool, (String, &'static str)> {
    const REGULAR_FILE_FIX: &str = "Use a regular instruction file you own.";
    const SYMLINK_FIX: &str = "Repair the symbolic link to point to a regular file you own.";
    const ACCESS_FIX: &str = "Check permissions on the instruction file and its directory.";

    let entry = match fs::symlink_metadata(path) {
        Ok(entry) => Some(entry),
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        Err(error) => return Err((format!("cannot inspect target: {error}"), ACCESS_FIX)),
    };
    let resolved;
    let target = if entry.as_ref().is_some_and(fs::Metadata::is_symlink) {
        resolved = fs::canonicalize(path).map_err(|error| {
            let reason = if error.kind() == io::ErrorKind::NotFound {
                "dangling symbolic link".to_owned()
            } else {
                format!("cannot resolve symbolic link: {error}")
            };
            (reason, SYMLINK_FIX)
        })?;
        resolved.as_path()
    } else {
        path
    };

    let mut old = Vec::new();
    let mut mode = 0o644;
    if entry.is_some() {
        let metadata = fs::symlink_metadata(target)
            .map_err(|error| (format!("cannot inspect target: {error}"), ACCESS_FIX))?;
        if !metadata.is_file() {
            return Err(("target is not a regular file".to_owned(), REGULAR_FILE_FIX));
        }
        let mut options = OpenOptions::new();
        let mut file = open_options_nofollow_nonblock(options.read(true))
            .open(target)
            .map_err(|error| (format!("cannot open target: {error}"), ACCESS_FIX))?;
        let metadata = file
            .metadata()
            .map_err(|error| (format!("cannot inspect open target: {error}"), ACCESS_FIX))?;
        if !metadata.is_file() {
            return Err(("target is not a regular file".to_owned(), REGULAR_FILE_FIX));
        }
        if !global_instruction_owned_by_user(&file, &metadata)
            .map_err(|error| (format!("cannot check target owner: {error}"), ACCESS_FIX))?
        {
            return Err((
                "target file is not owned by the current user".to_owned(),
                "Use an instruction file you own.",
            ));
        }
        file.read_to_end(&mut old)
            .map_err(|error| (format!("cannot read target: {error}"), ACCESS_FIX))?;
        mode = metadata_mode(&metadata);
    }
    let content = instruction_content(&old).ok_or_else(|| {
        (
            format!(
                "malformed_markers: expected exactly one {START} line followed by one {END} line"
            ),
            "Repair the marker pair or remove all managed marker lines.",
        )
    })?;
    if old == content {
        return Ok(false);
    }
    if let Some(parent) = target.parent() {
        fs::create_dir_all(parent).map_err(|error| {
            (
                format!("cannot create directory {}: {error}", parent.display()),
                "Make the instruction directory writable.",
            )
        })?;
    }
    write_atomic_regular(target, &content, mode).map_err(|error| (error, ACCESS_FIX))?;
    Ok(true)
}

#[cfg(unix)]
fn global_instruction_owned_by_user(_: &fs::File, metadata: &fs::Metadata) -> io::Result<bool> {
    use std::os::unix::fs::MetadataExt;
    Ok(metadata.uid() == pdd_infra::fs_safe::current_uid())
}

#[cfg(windows)]
fn global_instruction_owned_by_user(file: &fs::File, _: &fs::Metadata) -> io::Result<bool> {
    use std::mem::size_of;
    use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
    use std::ptr::null_mut;
    use windows_sys::Win32::Foundation::{LocalFree, ERROR_SUCCESS};
    use windows_sys::Win32::Security::Authorization::{GetSecurityInfo, SE_FILE_OBJECT};
    use windows_sys::Win32::Security::{
        EqualSid, GetTokenInformation, TokenUser, OWNER_SECURITY_INFORMATION,
        SECURITY_MAX_SID_SIZE, TOKEN_QUERY, TOKEN_USER,
    };
    use windows_sys::Win32::System::Threading::{GetCurrentProcess, OpenProcessToken};

    let mut token = null_mut();
    // The token is owned by this function and the descriptor is freed after comparing the SIDs.
    unsafe {
        if OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &mut token) == 0 {
            return Err(io::Error::last_os_error());
        }
        let token = OwnedHandle::from_raw_handle(token);
        let words =
            (size_of::<TOKEN_USER>() + SECURITY_MAX_SID_SIZE as usize).div_ceil(size_of::<usize>());
        let mut storage = vec![0usize; words];
        let mut length = 0;
        if GetTokenInformation(
            token.as_raw_handle(),
            TokenUser,
            storage.as_mut_ptr().cast(),
            (words * size_of::<usize>()) as u32,
            &mut length,
        ) == 0
        {
            return Err(io::Error::last_os_error());
        }

        let mut owner = null_mut();
        let mut descriptor = null_mut();
        let status = GetSecurityInfo(
            file.as_raw_handle(),
            SE_FILE_OBJECT,
            OWNER_SECURITY_INFORMATION,
            &mut owner,
            null_mut(),
            null_mut(),
            null_mut(),
            &mut descriptor,
        );
        if status != ERROR_SUCCESS {
            return Err(io::Error::from_raw_os_error(status as i32));
        }
        let user = &*storage.as_ptr().cast::<TOKEN_USER>();
        let owned = !owner.is_null() && EqualSid(owner, user.User.Sid) != 0;
        LocalFree(descriptor);
        Ok(owned)
    }
}
