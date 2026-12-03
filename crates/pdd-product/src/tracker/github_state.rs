use super::fast_saved_evidence::read_saved_story_evidence_fast;
pub use super::fast_saved_evidence::{SavedStoryEvidenceReply, SavedStoryEvidenceRow};
use super::pr_matching::{
    own_product_marker, product_marker, LocalRunRecord, LocalSavedPr, PullRequestRecord,
    PRODUCT_PREFIX,
};
use pdd_infra::fs_safe::open_options_mode;
use pdd_infra::fs_safe::write_atomic_private;

fn metadata_dev_ino(meta: &fs::Metadata) -> (u64, u64) {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        (meta.dev(), meta.ino())
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        (0, 0)
    }
}
use pdd_infra::git::git_context;
use pdd_infra::github::{github_origin_repository, github_reply, is_valid_repo_name, same_repo};
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::redact::cause_text;
use pdd_infra::subprocess::default_is_pid_alive;
use pdd_infra::subprocess::{current_env_map, run_direct_command};
use percent_encoding::{utf8_percent_encode, NON_ALPHANUMERIC};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use uuid::Uuid;

pub(crate) const PAGE_SIZE: usize = 10;
pub const DEFAULT_GH_TIMEOUT_MS: u64 = 8_000;
pub const DEFAULT_GIT_TIMEOUT_MS: u64 = 10_000;
pub const DEFAULT_GITHUB_BUDGET_MS: u64 = 10_000;
pub const MAX_GITHUB_CONCURRENCY: usize = 6;

pub fn format_timeout_ms(ms: u64) -> String {
    if ms >= 1000 {
        let secs = (ms as f64) / 1000.0;
        let rounded = (secs * 10.0).round() / 10.0;
        if (rounded - rounded.trunc()).abs() < f64::EPSILON {
            format!("{}s", rounded as u64)
        } else {
            format!("{rounded:.1}s")
        }
    } else {
        format!("{ms}ms")
    }
}

pub fn format_timeout_error(file: &str, args: &[&str], ms: u64, budget_exceeded: bool) -> String {
    let subcmd: String = args
        .iter()
        .take(2)
        .copied()
        .filter(|a| !a.starts_with('-'))
        .collect::<Vec<_>>()
        .join(" ");
    let label = if subcmd.is_empty() {
        file.to_string()
    } else {
        format!("{file} {subcmd}")
    };
    let detail = if budget_exceeded {
        format!("GitHub time budget ({}) exceeded", format_timeout_ms(ms))
    } else {
        format!("after {}", format_timeout_ms(ms))
    };
    format!("Timed out running {label} ({detail}). Check network connectivity and gh auth status, then rerun.")
}

fn canonical_root(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn non_control_text(value: &str) -> bool {
    !value.is_empty()
        && !value.chars().any(|c| {
            let code = c as u32;
            code <= 0x1f || code == 0x7f
        })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProductRepoInfo {
    pub repository: String,
    pub default_branch: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProductIssueRecord {
    pub number: u64,
    pub body: String,
    #[serde(default)]
    pub state: Option<String>,
    #[serde(default)]
    pub author_login: Option<String>,
    #[serde(default)]
    pub author_association: Option<String>,
    #[serde(default)]
    pub created_at: Option<String>,
    #[serde(default)]
    pub repository_url: Option<String>,
    #[serde(default)]
    pub is_pull_request: bool,
}

impl ProductIssueRecord {
    pub fn from_gh_value(v: &Value) -> Option<Self> {
        let obj = v.as_object()?;
        let number = obj.get("number")?.as_u64()?;
        let body = obj.get("body").and_then(Value::as_str)?.to_string();
        let state = obj.get("state").and_then(Value::as_str).map(str::to_string);
        let author_login = obj
            .get("user")
            .and_then(|u| u.get("login"))
            .and_then(Value::as_str)
            .map(str::to_string);
        let author_association = obj
            .get("author_association")
            .and_then(Value::as_str)
            .map(str::to_string);
        let created_at = obj
            .get("created_at")
            .and_then(Value::as_str)
            .map(str::to_string);
        let repository_url = obj
            .get("repository_url")
            .and_then(Value::as_str)
            .map(str::to_string);
        let is_pull_request = obj.get("pull_request").is_some_and(|p| !p.is_null());
        Some(Self {
            number,
            body,
            state,
            author_login,
            author_association,
            created_at,
            repository_url,
            is_pull_request,
        })
    }
}

#[derive(Debug, Clone)]
pub enum IssueLookupByNumber {
    Found(ProductIssueRecord),
    HttpError { status: u16, message: String },
}

#[derive(Debug, Clone)]
pub struct IssueSearchPage {
    pub items: Vec<ProductIssueRecord>,
    pub total_count: usize,
    pub incomplete_results: bool,
}

#[derive(Debug, Clone)]
pub struct BaseSourceView {
    pub root: Option<PathBuf>,
    pub handle: Option<String>,
}

pub struct StartRunRequest<'a> {
    pub issue: u64,
    pub agent: &'a str,
    pub cwd: &'a Path,
    pub through: Option<&'a str>,
    pub base: Option<&'a str>,
}

pub struct StartRunReply {
    pub exit_code: i32,
    pub message: String,
}

pub trait ProductPorts {
    fn uses_custom_reader(&self) -> bool {
        false
    }
    fn read_file(&self, path: &Path) -> Result<String, String>;
    fn list_runs(&self, cwd: &Path) -> Result<Vec<LocalRunRecord>, String>;
    fn resolve_repository(&self, cwd: &Path) -> Result<ProductRepoInfo, String>;
    fn resolve_base_sha(&self, cwd: &Path, base_branch: &str) -> Result<Option<String>, String>;
    fn plan_on_base(&self, cwd: &Path, base_branch: &str) -> Result<bool, String>;
    fn issue_page(
        &self,
        cwd: &Path,
        repository: &str,
        marker: &str,
        page: usize,
        per_page: usize,
    ) -> Result<IssueSearchPage, String>;
    fn timeline_page(
        &self,
        cwd: &Path,
        repository: &str,
        issue: u64,
        page: usize,
        per_page: usize,
    ) -> Result<Vec<Value>, String>;
    fn pull_request(
        &self,
        cwd: &Path,
        repository: &str,
        number: u64,
    ) -> Result<PullRequestRecord, String>;
    fn issue_by_number(
        &self,
        cwd: &Path,
        repository: &str,
        number: u64,
    ) -> Result<IssueLookupByNumber, String>;
    fn current_actor(&self, cwd: &Path) -> Result<Option<String>, String>;
    fn create_issue(
        &self,
        cwd: &Path,
        repository: &str,
        title: &str,
        body: &str,
    ) -> Result<String, String>;
    fn reopen_issue(&self, cwd: &Path, repository: &str, number: u64) -> Result<(), String>;
    fn read_product_state(&self, cwd: &Path, repository: &str) -> Result<Option<String>, String>;
    fn write_product_state(
        &self,
        cwd: &Path,
        repository: &str,
        json_text: &str,
    ) -> Result<(), String>;
    fn lock_product_state(&self, cwd: &Path, repository: &str) -> Result<String, String>;
    fn unlock_product_state(&self, handle: &str) -> Result<(), String>;
    fn open_base_source(&self, cwd: &Path, base_branch: &str) -> Result<BaseSourceView, String>;
    fn close_base_source(&self, handle: &str) -> Result<(), String>;
    fn now_ms(&self) -> i64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_millis() as i64)
            .unwrap_or(0)
    }
    fn saved_story_evidence(
        &self,
        _root: &Path,
        _comparison_root: Option<&Path>,
    ) -> Result<SavedStoryEvidenceReply, String> {
        Ok(SavedStoryEvidenceReply::default())
    }
    fn custom_story_files(
        &self,
        _cwd: &Path,
        _base_branch: &str,
        _run: &str,
        _folder: &str,
    ) -> Option<Vec<String>> {
        None
    }
    fn start_run(&self, _req: &StartRunRequest<'_>) -> Option<Result<StartRunReply, String>> {
        None
    }
    fn env(&self) -> BTreeMap<String, String> {
        current_env_map()
    }
    fn fetch_issues_batch(
        &self,
        cwd: &Path,
        repository: &str,
        numbers: &[u64],
    ) -> HashMap<u64, Result<IssueLookupByNumber, String>> {
        let mut out = HashMap::with_capacity(numbers.len());
        for &n in numbers {
            out.insert(n, self.issue_by_number(cwd, repository, n));
        }
        out
    }
    fn fetch_pull_requests_batch(
        &self,
        cwd: &Path,
        repository: &str,
        numbers: &[u64],
    ) -> HashMap<u64, Result<PullRequestRecord, String>> {
        let mut out = HashMap::with_capacity(numbers.len());
        for &n in numbers {
            out.insert(n, self.pull_request(cwd, repository, n));
        }
        out
    }
}

struct OwnedLock {
    path: PathBuf,
    dev: u64,
    ino: u64,
    content: String,
}

pub type SavedStoryEvidenceHook = Box<
    dyn Fn(
            &Path,
            Option<&Path>,
            &BTreeMap<String, String>,
        ) -> Result<SavedStoryEvidenceReply, String>
        + Send
        + Sync,
>;

pub struct NativeProductPorts {
    env: BTreeMap<String, String>,
    locks: Mutex<HashMap<String, OwnedLock>>,
    owned_views: Mutex<HashMap<String, PathBuf>>,
    saved_evidence_reader: Option<SavedStoryEvidenceHook>,
    command_timeout_ms: Option<u64>,
    github_budget_ms: u64,
    gh_started_at: Mutex<Option<Instant>>,
}

impl Default for NativeProductPorts {
    fn default() -> Self {
        Self::new(current_env_map())
    }
}

impl NativeProductPorts {
    pub fn new(env: BTreeMap<String, String>) -> Self {
        Self {
            env,
            locks: Mutex::new(HashMap::new()),
            owned_views: Mutex::new(HashMap::new()),
            saved_evidence_reader: None,
            command_timeout_ms: None,
            github_budget_ms: DEFAULT_GITHUB_BUDGET_MS,
            gh_started_at: Mutex::new(None),
        }
    }

    pub fn with_saved_evidence_reader(mut self, reader: SavedStoryEvidenceHook) -> Self {
        self.saved_evidence_reader = Some(reader);
        self
    }

    pub fn with_command_timeout_ms(mut self, timeout_ms: u64) -> Self {
        if timeout_ms > 0 {
            self.command_timeout_ms = Some(timeout_ms);
        }
        self
    }

    pub fn with_github_budget_ms(mut self, budget_ms: u64) -> Self {
        if budget_ms > 0 {
            self.github_budget_ms = budget_ms;
        }
        self
    }

    fn effective_env(
        &self,
        env_override: Option<&BTreeMap<String, String>>,
    ) -> BTreeMap<String, String> {
        let mut env = env_override.unwrap_or(&self.env).clone();
        env.entry("GH_PROMPT_DISABLED".to_string())
            .or_insert_with(|| "1".to_string());
        env.entry("GIT_TERMINAL_PROMPT".to_string())
            .or_insert_with(|| "0".to_string());
        env
    }

    fn resolve_timeout_ms(&self, bin: &str, args: &[&str]) -> Result<u64, String> {
        if bin != "gh" {
            return Ok(self.command_timeout_ms.unwrap_or(DEFAULT_GIT_TIMEOUT_MS));
        }
        let gh_timeout = self.command_timeout_ms.unwrap_or(DEFAULT_GH_TIMEOUT_MS);
        let now = Instant::now();
        let elapsed_ms = {
            let mut guard = self.gh_started_at.lock().unwrap_or_else(|e| e.into_inner());
            let started = *guard.get_or_insert(now);
            now.saturating_duration_since(started).as_millis() as u64
        };
        if elapsed_ms >= self.github_budget_ms {
            return Err(format_timeout_error(bin, args, self.github_budget_ms, true));
        }
        let remaining = self.github_budget_ms - elapsed_ms;
        Ok(gh_timeout.min(remaining).max(1))
    }

    fn run_cmd(
        &self,
        cwd: &Path,
        bin: &str,
        args: &[&str],
        allow_absent: bool,
        env_override: Option<&BTreeMap<String, String>>,
    ) -> Result<Option<String>, String> {
        let timeout_ms = self.resolve_timeout_ms(bin, args)?;
        let owned_args: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
        let env = self.effective_env(env_override);
        let res = run_direct_command(bin, &owned_args, cwd, &env, timeout_ms);
        if res.timed_out() {
            return Err(format_timeout_error(bin, args, timeout_ms, false));
        }
        if let Some(err) = res.spawn_error() {
            return Err(format!("Could not run {bin}: {}", cause_text(err, &[])));
        }
        if res.exit_code() == Some(0) && res.signal().is_none() {
            return Ok(Some(res.stdout().to_string()));
        }
        if allow_absent && res.exit_code() == Some(1) {
            return Ok(None);
        }
        let detail = if !res.stderr().trim().is_empty() {
            cause_text(res.stderr(), &[])
        } else {
            res.exit_code()
                .map(|c| c.to_string())
                .unwrap_or_else(|| "unknown".to_string())
        };
        Err(format!("{bin} failed: {detail}"))
    }

    fn state_path(&self, cwd: &Path, repository: &str) -> Result<PathBuf, String> {
        let common = self
            .run_cmd(cwd, "git", &["rev-parse", "--git-common-dir"], false, None)?
            .unwrap_or_default();
        let common = common.trim();
        if common.is_empty() {
            return Err("The Git common directory is unavailable.".to_string());
        }
        let common_path = if Path::new(common).is_absolute() {
            PathBuf::from(common)
        } else {
            cwd.join(common)
        };
        let directory = canonical_root(&common_path).join("pdd").join("products");
        let name = sha256_hex(repository.to_ascii_lowercase().as_bytes());
        Ok(directory.join(format!("{name}.json")))
    }

    fn remove_observed_lock(path: &Path, dev: u64, ino: u64, content: &str) {
        if let (Ok(st), Ok(cur)) = (fs::symlink_metadata(path), fs::read_to_string(path)) {
            if metadata_dev_ino(&st) == (dev, ino) && cur == content {
                let _ = fs::remove_file(path);
            }
        }
    }
}

impl ProductPorts for NativeProductPorts {
    fn read_file(&self, path: &Path) -> Result<String, String> {
        fs::read_to_string(path).map_err(|e| e.to_string())
    }

    fn list_runs(&self, cwd: &Path) -> Result<Vec<LocalRunRecord>, String> {
        let Some(ctx) = git_context(cwd) else {
            return Ok(Vec::new());
        };
        let runs_root = ctx.common_dir.join("pdd").join("runs");
        let Ok(entries) = fs::read_dir(&runs_root) else {
            return Ok(Vec::new());
        };
        let mut out = Vec::new();
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.is_empty() || name.starts_with('0') || !name.chars().all(|c| c.is_ascii_digit())
            {
                continue;
            }
            let status_path = runs_root.join(&name).join("status.json");
            let Ok(raw) = fs::read_to_string(&status_path) else {
                continue;
            };
            let Ok(val) = serde_json::from_str::<Value>(&raw) else {
                continue;
            };
            let Some(obj) = val.as_object() else {
                continue;
            };
            let Some(number) = obj.get("number").and_then(Value::as_u64) else {
                continue;
            };
            let prs = obj
                .get("pr")
                .and_then(Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter_map(|item| {
                            let n = item.get("number")?.as_u64()?;
                            Some(LocalSavedPr {
                                number: n,
                                stage: item
                                    .get("stage")
                                    .and_then(Value::as_str)
                                    .map(str::to_string),
                                branch: item
                                    .get("branch")
                                    .and_then(Value::as_str)
                                    .map(str::to_string),
                            })
                        })
                        .collect()
                })
                .unwrap_or_default();
            out.push(LocalRunRecord {
                number,
                workflow: obj
                    .get("workflow")
                    .and_then(Value::as_str)
                    .map(str::to_string),
                product_marker: obj
                    .get("productMarker")
                    .and_then(Value::as_str)
                    .map(str::to_string),
                state: obj
                    .get("state")
                    .and_then(Value::as_str)
                    .unwrap_or("unknown")
                    .to_string(),
                stage_id: obj
                    .get("stage")
                    .and_then(|s| s.get("id"))
                    .and_then(Value::as_str)
                    .map(str::to_string),
                branch: obj
                    .get("branch")
                    .and_then(Value::as_str)
                    .map(str::to_string),
                base_branch: obj
                    .get("baseBranch")
                    .and_then(Value::as_str)
                    .map(str::to_string),
                root: obj.get("root").and_then(Value::as_str).map(str::to_string),
                prs,
                raw_json: val,
            });
        }
        out.sort_by_key(|r| r.number);
        Ok(out)
    }

    fn resolve_repository(&self, cwd: &Path) -> Result<ProductRepoInfo, String> {
        let cwd_str = cwd.to_string_lossy();
        if !non_control_text(&cwd_str) {
            return Err(
                "Git repository cwd is required to resolve product repository.".to_string(),
            );
        }
        let remote_raw = match self.run_cmd(
            cwd,
            "git",
            &["remote", "get-url", "origin"],
            false,
            None,
        ) {
            Ok(Some(s)) => s,
            Ok(None) => String::new(),
            Err(err) => {
                let low = err.to_ascii_lowercase();
                if (low.contains("no such remote")
                    || low.contains("git remote get-url origin")
                    || low.contains("failed: 2"))
                    && !low.contains("enoent")
                    && !low.contains("eacces")
                    && !low.contains("not a git repository")
                {
                    return Err("No Git \"origin\" remote configured in this repository. Add one with `git remote add origin https://github.com/OWNER/REPO.git`, then rerun pdd product.".to_string());
                }
                return Err(err);
            }
        };
        let remote = remote_raw.trim();
        if remote.is_empty() {
            return Err("No Git \"origin\" remote configured in this repository. Add one with `git remote add origin https://github.com/OWNER/REPO.git`, then rerun pdd product.".to_string());
        }
        let Some(repository) = github_origin_repository(remote).filter(|r| is_valid_repo_name(r))
        else {
            return Err("Git origin remote is not a standard GitHub repository URL. Point origin at https://github.com/OWNER/REPO or git@github.com:OWNER/REPO.git, then rerun pdd product.".to_string());
        };
        let raw = self
            .run_cmd(
                cwd,
                "gh",
                &[
                    "repo",
                    "view",
                    &repository,
                    "--json",
                    "nameWithOwner,defaultBranchRef,url",
                ],
                false,
                None,
            )?
            .unwrap_or_default();
        let actual: Value = serde_json::from_str(&raw)
            .map_err(|_| "GitHub returned unreadable JSON.".to_string())?;
        let name = actual
            .get("nameWithOwner")
            .and_then(Value::as_str)
            .unwrap_or("");
        let branch = actual
            .get("defaultBranchRef")
            .and_then(|b| b.get("name"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let url = actual.get("url").and_then(Value::as_str).unwrap_or("");
        if !non_control_text(name)
            || !is_valid_repo_name(name)
            || !same_repo(name, &repository)
            || !non_control_text(branch)
            || url != format!("https://github.com/{name}")
        {
            return Err(format!("GitHub repository metadata for {repository} did not match origin. Verify gh auth and origin remote, then rerun pdd product."));
        }
        Ok(ProductRepoInfo {
            repository: name.to_string(),
            default_branch: branch.to_string(),
        })
    }

    fn resolve_base_sha(&self, cwd: &Path, base_branch: &str) -> Result<Option<String>, String> {
        if base_branch.trim().is_empty() || !cwd.join(".git").exists() {
            return Ok(None);
        }
        for ref_name in [
            format!("refs/remotes/origin/{base_branch}"),
            format!("refs/heads/{base_branch}"),
        ] {
            let arg = format!("{ref_name}^{{commit}}");
            if let Some(out) = self.run_cmd(
                cwd,
                "git",
                &["rev-parse", "--verify", "--quiet", "--end-of-options", &arg],
                true,
                None,
            )? {
                let sha = out.trim();
                if (40..=64).contains(&sha.len()) && sha.chars().all(|c| c.is_ascii_hexdigit()) {
                    return Ok(Some(sha.to_string()));
                }
            }
        }
        Ok(None)
    }

    fn plan_on_base(&self, cwd: &Path, base_branch: &str) -> Result<bool, String> {
        for ref_name in [
            format!("refs/remotes/origin/{base_branch}"),
            format!("refs/heads/{base_branch}"),
        ] {
            let arg = format!("{ref_name}^{{commit}}");
            if self
                .run_cmd(
                    cwd,
                    "git",
                    &["rev-parse", "--verify", "--quiet", &arg],
                    true,
                    None,
                )?
                .is_none()
            {
                continue;
            }
            let out = self
                .run_cmd(
                    cwd,
                    "git",
                    &["ls-tree", "--name-only", &ref_name, "--", "product/plan.md"],
                    false,
                    None,
                )?
                .unwrap_or_default();
            return Ok(out.trim() == "product/plan.md");
        }
        Ok(false)
    }

    fn issue_page(
        &self,
        cwd: &Path,
        repository: &str,
        marker: &str,
        page: usize,
        per_page: usize,
    ) -> Result<IssueSearchPage, String> {
        let quoted = marker.replace('\\', "\\\\").replace('"', "\\\"");
        let q = format!("repo:{repository} is:issue in:body \"{quoted}\"");
        let encoded_q = utf8_percent_encode(&q, NON_ALPHANUMERIC).to_string();
        let endpoint = format!(
            "search/issues?q={encoded_q}&sort=created&order=asc&page={page}&per_page={per_page}"
        );
        let jq = "{items:[.items[]|{number,body,user:{login:.user.login},author_association,created_at,state}],total_count,incomplete_results}";
        let raw = self
            .run_cmd(cwd, "gh", &["api", &endpoint, "--jq", jq], false, None)?
            .unwrap_or_default();
        let val: Value = serde_json::from_str(&raw)
            .map_err(|_| "GitHub returned unreadable JSON.".to_string())?;
        let obj = val
            .as_object()
            .ok_or_else(|| "GitHub returned an incomplete product issue search.".to_string())?;
        let items_arr = obj
            .get("items")
            .and_then(Value::as_array)
            .ok_or_else(|| "GitHub returned an incomplete product issue search.".to_string())?;
        let total_count = obj
            .get("total_count")
            .and_then(Value::as_u64)
            .ok_or_else(|| "GitHub returned an incomplete product issue search.".to_string())?
            as usize;
        let incomplete_results = obj
            .get("incomplete_results")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let mut items = Vec::with_capacity(items_arr.len());
        for item in items_arr {
            items.push(
                ProductIssueRecord::from_gh_value(item)
                    .ok_or_else(|| "GitHub returned an invalid product issue.".to_string())?,
            );
        }
        Ok(IssueSearchPage {
            items,
            total_count,
            incomplete_results,
        })
    }

    fn timeline_page(
        &self,
        cwd: &Path,
        repository: &str,
        issue: u64,
        page: usize,
        per_page: usize,
    ) -> Result<Vec<Value>, String> {
        let endpoint =
            format!("repos/{repository}/issues/{issue}/timeline?per_page={per_page}&page={page}");
        let jq = "[.[]|{event,source:{issue:{pull_request:{html_url:.source.issue.pull_request.html_url}}}}]";
        let raw = self
            .run_cmd(cwd, "gh", &["api", &endpoint, "--jq", jq], false, None)?
            .unwrap_or_default();
        let val: Value = serde_json::from_str(&raw)
            .map_err(|_| "GitHub returned unreadable JSON.".to_string())?;
        val.as_array()
            .cloned()
            .ok_or_else(|| format!("GitHub returned an invalid timeline for issue #{issue}."))
    }

    fn pull_request(
        &self,
        cwd: &Path,
        repository: &str,
        number: u64,
    ) -> Result<PullRequestRecord, String> {
        let num_str = number.to_string();
        let raw = self
            .run_cmd(
                cwd,
                "gh",
                &[
                    "pr",
                    "view",
                    &num_str,
                    "--repo",
                    repository,
                    "--json",
                    "number,url,body,state,isDraft,updatedAt,headRefName,isCrossRepository,headRepository,headRepositoryOwner",
                ],
                false,
                None,
            )?
            .unwrap_or_default();
        let val: Value = serde_json::from_str(&raw)
            .map_err(|_| "GitHub returned unreadable JSON.".to_string())?;
        PullRequestRecord::from_gh_value(&val)
            .ok_or_else(|| format!("GitHub returned a malformed PR #{number}."))
    }

    fn issue_by_number(
        &self,
        cwd: &Path,
        repository: &str,
        number: u64,
    ) -> Result<IssueLookupByNumber, String> {
        let endpoint = format!("repos/{repository}/issues/{number}");
        let timeout_ms = self.resolve_timeout_ms("gh", &["api", &endpoint])?;
        let args = vec!["api".to_string(), endpoint.clone(), "--include".to_string()];
        let env = self.effective_env(None);
        let res = run_direct_command("gh", &args, cwd, &env, timeout_ms);
        if res.timed_out() {
            return Err(format_timeout_error(
                "gh",
                &["api", &endpoint],
                timeout_ms,
                false,
            ));
        }
        if let Some(parsed) = github_reply(res.stdout()) {
            if (200..300).contains(&parsed.status) {
                let val: Value = serde_json::from_str(&parsed.body)
                    .map_err(|_| "GitHub returned unreadable JSON.".to_string())?;
                let issue = ProductIssueRecord::from_gh_value(&val)
                    .ok_or_else(|| "GitHub returned a malformed issue".to_string())?;
                return Ok(IssueLookupByNumber::Found(issue));
            }
            let message = serde_json::from_str::<Value>(&parsed.body)
                .ok()
                .and_then(|v| v.get("message").and_then(Value::as_str).map(str::to_string))
                .unwrap_or_else(|| "GitHub issue lookup failed.".to_string());
            return Ok(IssueLookupByNumber::HttpError {
                status: parsed.status,
                message,
            });
        }
        if res.exit_code() != Some(0) || res.spawn_error().is_some() {
            return Err("GitHub issue lookup is unavailable.".to_string());
        }
        let val: Value = serde_json::from_str(res.stdout())
            .map_err(|_| "GitHub returned unreadable JSON.".to_string())?;
        let issue = ProductIssueRecord::from_gh_value(&val)
            .ok_or_else(|| "GitHub returned a malformed issue".to_string())?;
        Ok(IssueLookupByNumber::Found(issue))
    }

    fn current_actor(&self, cwd: &Path) -> Result<Option<String>, String> {
        let raw = self
            .run_cmd(cwd, "gh", &["api", "user", "--jq", "{login}"], false, None)?
            .unwrap_or_default();
        let val: Value = serde_json::from_str(&raw)
            .map_err(|_| "GitHub returned unreadable JSON.".to_string())?;
        Ok(val
            .get("login")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string))
    }

    fn create_issue(
        &self,
        cwd: &Path,
        repository: &str,
        title: &str,
        body: &str,
    ) -> Result<String, String> {
        let out = self
            .run_cmd(
                cwd,
                "gh",
                &[
                    "issue", "create", "--repo", repository, "--title", title, "--body", body,
                ],
                false,
                None,
            )?
            .unwrap_or_default();
        Ok(out.trim().to_string())
    }

    fn reopen_issue(&self, cwd: &Path, repository: &str, number: u64) -> Result<(), String> {
        let endpoint = format!("repos/{repository}/issues/{number}");
        let _ = self.run_cmd(
            cwd,
            "gh",
            &["api", &endpoint, "-X", "PATCH", "-f", "state=open"],
            false,
            None,
        )?;
        Ok(())
    }

    fn read_product_state(&self, cwd: &Path, repository: &str) -> Result<Option<String>, String> {
        let path = self.state_path(cwd, repository)?;
        match fs::read_to_string(&path) {
            Ok(s) => return Ok(Some(s)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e.to_string()),
        }
        let Some(parent) = path.parent() else {
            return Ok(None);
        };
        let Ok(rd) = fs::read_dir(parent) else {
            return Ok(None);
        };
        let mut merged_bindings: Vec<Value> = Vec::new();
        let mut merged_search: Option<Value> = None;
        for entry in rd.flatten() {
            let fname = entry.file_name().to_string_lossy().into_owned();
            if fname.len() != 69
                || !fname.ends_with(".json")
                || !fname[..64].chars().all(|c| c.is_ascii_hexdigit())
            {
                continue;
            }
            let Ok(raw) = fs::read_to_string(entry.path()) else {
                continue;
            };
            let Ok(old) = serde_json::from_str::<Value>(&raw) else {
                continue;
            };
            if old.get("version").and_then(Value::as_u64) != Some(1) {
                continue;
            }
            let Some(old_repo) = old.get("repository").and_then(Value::as_str) else {
                continue;
            };
            if !same_repo(old_repo, repository) {
                continue;
            }
            let Some(prod_root) = old.get("productRoot").and_then(Value::as_str) else {
                continue;
            };
            let legacy_key = sha256_hex(
                format!(
                    "{}\0{}",
                    old_repo.to_ascii_lowercase(),
                    canonical_root(Path::new(prod_root)).to_string_lossy()
                )
                .as_bytes(),
            );
            if fname != format!("{legacy_key}.json") {
                continue;
            }
            if let Some(arr) = old.get("bindings").and_then(Value::as_array) {
                for row in arr {
                    let run = row.get("run").and_then(Value::as_str);
                    let iss = row.get("issue").and_then(Value::as_u64);
                    if !merged_bindings.iter().any(|s| {
                        s.get("run").and_then(Value::as_str) == run
                            && s.get("issue").and_then(Value::as_u64) == iss
                    }) {
                        merged_bindings.push(row.clone());
                    }
                }
            }
            if let Some(search) = old.get("search") {
                let new_at = search.get("at").and_then(Value::as_i64).unwrap_or(0);
                let cur_at = merged_search
                    .as_ref()
                    .and_then(|s| s.get("at").and_then(Value::as_i64))
                    .unwrap_or(i64::MIN);
                if new_at > cur_at {
                    merged_search = Some(search.clone());
                }
            }
        }
        if merged_bindings.is_empty() && merged_search.is_none() {
            return Ok(None);
        }
        let mut obj = serde_json::Map::new();
        obj.insert("version".into(), json!(1));
        obj.insert("repository".into(), json!(repository));
        obj.insert(
            "productRoot".into(),
            json!(cwd.to_string_lossy().into_owned()),
        );
        obj.insert("bindings".into(), Value::Array(merged_bindings));
        if let Some(s) = merged_search {
            obj.insert("search".into(), s);
        }
        Ok(Some(Value::Object(obj).to_string()))
    }

    fn write_product_state(
        &self,
        cwd: &Path,
        repository: &str,
        json_text: &str,
    ) -> Result<(), String> {
        let path = self.state_path(cwd, repository)?;
        write_atomic_private(&path, json_text.as_bytes(), 0o700, 0o600)
    }

    fn lock_product_state(&self, cwd: &Path, repository: &str) -> Result<String, String> {
        let state_p = self.state_path(cwd, repository)?;
        let lock_path = PathBuf::from(format!("{}.lock", state_p.to_string_lossy()));
        if let Some(parent) = lock_path.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("Product state lock: {e}"))?;
        }
        let deadline = std::time::Instant::now() + Duration::from_secs(10);
        loop {
            let handle = Uuid::new_v4().to_string();
            let content = json!({ "pid": std::process::id(), "token": handle }).to_string();
            let mut lopts = OpenOptions::new();
            lopts.write(true).create_new(true);
            open_options_mode(&mut lopts, 0o600);
            match lopts.open(&lock_path) {
                Ok(mut f) => {
                    f.write_all(content.as_bytes())
                        .map_err(|e| format!("Product state lock: {e}"))?;
                    let meta = f
                        .metadata()
                        .map_err(|e| format!("Product state lock: {e}"))?;
                    if let Ok(mut guard) = self.locks.lock() {
                        guard.insert(
                            handle.clone(),
                            OwnedLock {
                                path: lock_path,
                                dev: metadata_dev_ino(&meta).0,
                                ino: metadata_dev_ino(&meta).1,
                                content,
                            },
                        );
                    }
                    return Ok(handle);
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    let Ok(st) = fs::symlink_metadata(&lock_path) else {
                        continue;
                    };
                    let cur = fs::read_to_string(&lock_path).unwrap_or_default();
                    let stale_pid = serde_json::from_str::<Value>(&cur)
                        .ok()
                        .and_then(|v| v.get("pid").and_then(Value::as_i64))
                        .is_some_and(|pid| {
                            u32::try_from(pid)
                                .ok()
                                .is_some_and(|p| p > 0 && !default_is_pid_alive(p))
                        });
                    let age_stale = st
                        .modified()
                        .ok()
                        .and_then(|m| m.elapsed().ok())
                        .is_some_and(|d| d > Duration::from_secs(30));
                    if stale_pid || age_stale {
                        let (dev, ino) = metadata_dev_ino(&st);
                        Self::remove_observed_lock(&lock_path, dev, ino, &cur);
                        continue;
                    }
                    if std::time::Instant::now() >= deadline {
                        return Err("Product state is busy; try the command again.".to_string());
                    }
                    std::thread::sleep(Duration::from_millis(5));
                }
                Err(e) => return Err(format!("Product state lock: {e}")),
            }
        }
    }

    fn unlock_product_state(&self, handle: &str) -> Result<(), String> {
        let owned = self
            .locks
            .lock()
            .ok()
            .and_then(|mut g| g.remove(handle))
            .ok_or_else(|| "Product state lock is not owned by this command.".to_string())?;
        Self::remove_observed_lock(&owned.path, owned.dev, owned.ino, &owned.content);
        Ok(())
    }

    fn open_base_source(&self, cwd: &Path, base_branch: &str) -> Result<BaseSourceView, String> {
        let listing = self
            .run_cmd(
                cwd,
                "git",
                &["worktree", "list", "--porcelain", "-z"],
                false,
                None,
            )?
            .unwrap_or_default();
        let wanted_branch = format!("branch refs/heads/{base_branch}");
        for record in listing.split("\0\0") {
            let fields: Vec<&str> = record.split('\0').collect();
            let matches_branch = fields.iter().any(|f| *f == wanted_branch);
            let wt_path = fields
                .iter()
                .find_map(|f| f.strip_prefix("worktree "))
                .map(PathBuf::from);
            if matches_branch {
                if let Some(p) = wt_path.filter(|p| p.exists()) {
                    return Ok(BaseSourceView {
                        root: Some(canonical_root(&p)),
                        handle: None,
                    });
                }
            }
        }
        let mut sha = None;
        for ref_name in [
            format!("refs/heads/{base_branch}"),
            format!("refs/remotes/origin/{base_branch}"),
        ] {
            let arg = format!("{ref_name}^{{commit}}");
            if let Some(found) = self.run_cmd(
                cwd,
                "git",
                &["rev-parse", "--verify", "--quiet", "--end-of-options", &arg],
                true,
                None,
            )? {
                sha = Some(found.trim().to_string());
                break;
            }
        }
        let Some(sha) = sha else {
            return Ok(BaseSourceView {
                root: None,
                handle: None,
            });
        };
        if sha.len() != 40 || !sha.chars().all(|c| c.is_ascii_hexdigit()) {
            return Err("The base commit could not be identified.".to_string());
        }
        let dir = std::env::temp_dir().join(format!("pdd-base-source-{}", Uuid::new_v4()));
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let mut iso_env = self.env.clone();
        iso_env.retain(|k, _| {
            !matches!(
                k.as_str(),
                "GIT_DIR"
                    | "GIT_WORK_TREE"
                    | "GIT_INDEX_FILE"
                    | "GIT_OBJECT_DIRECTORY"
                    | "GIT_ALTERNATE_OBJECT_DIRECTORIES"
                    | "GIT_COMMON_DIR"
                    | "GIT_TEMPLATE_DIR"
                    | "GIT_CONFIG_COUNT"
                    | "GIT_CONFIG_PARAMETERS"
            ) && !k.starts_with("GIT_CONFIG_KEY_")
                && !k.starts_with("GIT_CONFIG_VALUE_")
        });
        iso_env.insert("GIT_CONFIG_NOSYSTEM".into(), "1".into());
        iso_env.insert("GIT_CONFIG_GLOBAL".into(), "/dev/null".into());
        iso_env.insert("GIT_CONFIG_SYSTEM".into(), "/dev/null".into());
        iso_env.insert("GIT_TERMINAL_PROMPT".into(), "0".into());
        iso_env.insert("GIT_ATTR_NOSYSTEM".into(), "1".into());

        let real_cwd = canonical_root(cwd).to_string_lossy().into_owned();
        let dir_str = dir.to_string_lossy().into_owned();
        let clone_res = self.run_cmd(
            cwd,
            "git",
            &[
                "-c",
                "core.hooksPath=/dev/null",
                "clone",
                "--shared",
                "--no-checkout",
                "--template=",
                "--quiet",
                "--",
                &real_cwd,
                &dir_str,
            ],
            false,
            Some(&iso_env),
        );
        if let Err(err) = clone_res {
            let _ = fs::remove_dir_all(&dir);
            return Err(err);
        }
        let co_res = self.run_cmd(
            &dir,
            "git",
            &[
                "-c",
                "core.hooksPath=/dev/null",
                "checkout",
                "--detach",
                "--quiet",
                &sha,
            ],
            false,
            Some(&iso_env),
        );
        if let Err(err) = co_res {
            let _ = fs::remove_dir_all(&dir);
            return Err(err);
        }
        let handle = Uuid::new_v4().to_string();
        if let Ok(mut guard) = self.owned_views.lock() {
            guard.insert(handle.clone(), dir.clone());
        }
        Ok(BaseSourceView {
            root: Some(dir),
            handle: Some(handle),
        })
    }

    fn close_base_source(&self, handle: &str) -> Result<(), String> {
        let dir = self
            .owned_views
            .lock()
            .ok()
            .and_then(|mut g| g.remove(handle))
            .ok_or_else(|| "The base-source view is not owned by this command.".to_string())?;
        let _ = fs::remove_dir_all(dir);
        Ok(())
    }

    fn saved_story_evidence(
        &self,
        root: &Path,
        comparison_root: Option<&Path>,
    ) -> Result<SavedStoryEvidenceReply, String> {
        if let Some(ref reader) = self.saved_evidence_reader {
            return reader(root, comparison_root, &self.env);
        }
        Ok(read_saved_story_evidence_fast(
            root,
            comparison_root,
            &self.env,
        ))
    }

    fn env(&self) -> BTreeMap<String, String> {
        self.env.clone()
    }

    fn fetch_issues_batch(
        &self,
        cwd: &Path,
        repository: &str,
        numbers: &[u64],
    ) -> HashMap<u64, Result<IssueLookupByNumber, String>> {
        if numbers.len() <= 1 {
            let mut out = HashMap::with_capacity(numbers.len());
            for &n in numbers {
                out.insert(n, self.issue_by_number(cwd, repository, n));
            }
            return out;
        }
        let cursor = std::sync::atomic::AtomicUsize::new(0);
        let results: Mutex<HashMap<u64, Result<IssueLookupByNumber, String>>> =
            Mutex::new(HashMap::with_capacity(numbers.len()));
        let workers = numbers.len().min(MAX_GITHUB_CONCURRENCY);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| loop {
                    let idx = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= numbers.len() {
                        break;
                    }
                    let num = numbers[idx];
                    let res = self.issue_by_number(cwd, repository, num);
                    if let Ok(mut guard) = results.lock() {
                        guard.insert(num, res);
                    }
                });
            }
        });
        results.into_inner().unwrap_or_default()
    }

    fn fetch_pull_requests_batch(
        &self,
        cwd: &Path,
        repository: &str,
        numbers: &[u64],
    ) -> HashMap<u64, Result<PullRequestRecord, String>> {
        if numbers.len() <= 1 {
            let mut out = HashMap::with_capacity(numbers.len());
            for &n in numbers {
                out.insert(n, self.pull_request(cwd, repository, n));
            }
            return out;
        }
        let cursor = std::sync::atomic::AtomicUsize::new(0);
        let results: Mutex<HashMap<u64, Result<PullRequestRecord, String>>> =
            Mutex::new(HashMap::with_capacity(numbers.len()));
        let workers = numbers.len().min(MAX_GITHUB_CONCURRENCY);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| loop {
                    let idx = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= numbers.len() {
                        break;
                    }
                    let num = numbers[idx];
                    let res = self.pull_request(cwd, repository, num);
                    if let Ok(mut guard) = results.lock() {
                        guard.insert(num, res);
                    }
                });
            }
        });
        results.into_inner().unwrap_or_default()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct StateBinding {
    run: String,
    issue: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SearchCache {
    at: i64,
    items: Vec<ProductIssueRecord>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ProductStateFile {
    version: u64,
    repository: String,
    bindings: Vec<StateBinding>,
    #[serde(skip_serializing_if = "Option::is_none")]
    search: Option<SearchCache>,
}

#[derive(Debug, Clone)]
pub(crate) struct SelectedRunIssue {
    pub(crate) issue: ProductIssueRecord,
    pub(crate) local: Option<LocalRunRecord>,
    pub(crate) unverified: bool,
    pub(crate) reason: Option<String>,
    pub(crate) confirmed: bool,
}

pub(crate) struct IssueLookup<'a> {
    ports: &'a dyn ProductPorts,
    cwd: &'a Path,
    repository: String,
    local_runs: &'a [LocalRunRecord],
    state: ProductStateFile,
    migrating_legacy: bool,
    time_ms: i64,
    direct: HashMap<String, Option<SelectedRunIssue>>,
    excluded: HashMap<String, HashSet<u64>>,
    repair_warnings: HashMap<String, Vec<String>>,
    actor_loaded: bool,
    actor_login: Option<String>,
    snapshot: Option<Vec<ProductIssueRecord>>,
    fresh: bool,
    prefetched: HashMap<u64, Result<IssueLookupByNumber, String>>,
}

fn decode_state(raw: Option<&str>, repository: &str) -> Result<(ProductStateFile, bool), String> {
    let Some(json_str) = raw else {
        return Ok((
            ProductStateFile {
                version: 2,
                repository: repository.to_string(),
                bindings: Vec::new(),
                search: None,
            },
            false,
        ));
    };
    let val: Value = serde_json::from_str(json_str)
        .map_err(|_| "Invalid local product state JSON.".to_string())?;
    let obj = val
        .as_object()
        .ok_or_else(|| "Invalid local product bindings.".to_string())?;
    let version = obj.get("version").and_then(Value::as_u64).unwrap_or(0);
    if version != 1 && version != 2 {
        return Err("Invalid local product bindings.".to_string());
    }
    let arr = obj
        .get("bindings")
        .and_then(Value::as_array)
        .ok_or_else(|| "Invalid local product bindings.".to_string())?;
    let mut bindings = Vec::with_capacity(arr.len());
    let mut seen = HashSet::new();
    for item in arr {
        let run = item
            .get("run")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| "Invalid local product bindings.".to_string())?;
        let issue = item
            .get("issue")
            .and_then(Value::as_u64)
            .filter(|&n| n >= 1)
            .ok_or_else(|| "Invalid local product bindings.".to_string())?;
        if !seen.insert(format!("{run}\0{issue}")) {
            return Err("Invalid local product bindings.".to_string());
        }
        bindings.push(StateBinding {
            run: run.to_string(),
            issue,
        });
    }
    let repo_in_file = obj.get("repository").and_then(Value::as_str).unwrap_or("");
    if !same_repo(repo_in_file, repository) {
        if !bindings.is_empty() {
            return Err("Foreign local product bindings.".to_string());
        }
        return Ok((
            ProductStateFile {
                version: 2,
                repository: repository.to_string(),
                bindings: Vec::new(),
                search: None,
            },
            false,
        ));
    }
    let search = obj
        .get("search")
        .and_then(|s| serde_json::from_value::<SearchCache>(s.clone()).ok());
    Ok((
        ProductStateFile {
            version: 2,
            repository: repository.to_string(),
            bindings,
            search,
        },
        version == 1,
    ))
}

fn compare_issues(
    a: &ProductIssueRecord,
    b: &ProductIssueRecord,
    local_a: bool,
    local_b: bool,
) -> std::cmp::Ordering {
    local_b
        .cmp(&local_a)
        .then_with(|| {
            let ta = a
                .created_at
                .as_deref()
                .and_then(|s| chrono::DateTime::parse_from_rfc3339(s).ok())
                .map(|d| d.timestamp_millis())
                .unwrap_or(0);
            let tb = b
                .created_at
                .as_deref()
                .and_then(|s| chrono::DateTime::parse_from_rfc3339(s).ok())
                .map(|d| d.timestamp_millis())
                .unwrap_or(0);
            ta.cmp(&tb)
        })
        .then_with(|| a.number.cmp(&b.number))
}

impl<'a> IssueLookup<'a> {
    pub(crate) fn new(
        ports: &'a dyn ProductPorts,
        cwd: &'a Path,
        repository: &str,
        local_runs: &'a [LocalRunRecord],
    ) -> Result<Self, String> {
        let raw = ports.read_product_state(cwd, repository)?;
        let (state, migrating_legacy) = decode_state(raw.as_deref(), repository)?;
        let time_ms = ports.now_ms();
        let snapshot = state
            .search
            .as_ref()
            .filter(|c| time_ms >= c.at && time_ms - c.at < 60_000 && c.items.len() <= 1000)
            .map(|c| c.items.clone());
        Ok(Self {
            ports,
            cwd,
            repository: repository.to_string(),
            local_runs,
            state,
            migrating_legacy,
            time_ms,
            direct: HashMap::new(),
            excluded: HashMap::new(),
            repair_warnings: HashMap::new(),
            actor_loaded: false,
            actor_login: None,
            snapshot,
            fresh: false,
            prefetched: HashMap::new(),
        })
    }

    fn mutate(
        &mut self,
        upsert: Option<StateBinding>,
        remove: Option<StateBinding>,
        search: Option<SearchCache>,
    ) -> Result<(), String> {
        let handle = self.ports.lock_product_state(self.cwd, &self.repository)?;
        if handle.is_empty() {
            return Err("Invalid product state lock.".to_string());
        }
        let step = (|| -> Result<(), String> {
            let raw = self.ports.read_product_state(self.cwd, &self.repository)?;
            let (mut latest, _) = decode_state(raw.as_deref(), &self.repository)?;
            let commit_time = if search.is_some() {
                self.ports.now_ms()
            } else {
                self.time_ms
            };
            if let Some(ref rem) = remove {
                latest
                    .bindings
                    .retain(|r| r.run != rem.run || r.issue != rem.issue);
            }
            if let Some(up) = upsert {
                latest.bindings.retain(|r| r.run != up.run);
                latest.bindings.push(up);
            }
            if let Some(sc) = search {
                let replace = latest.search.as_ref().is_none_or(|cur| {
                    cur.at > commit_time || cur.items.len() > 1000 || sc.at > cur.at
                });
                if replace {
                    latest.search = Some(sc);
                }
            }
            let encoded = serde_json::to_string(&latest).map_err(|e| e.to_string())?;
            self.ports
                .write_product_state(self.cwd, &self.repository, &encoded)?;
            self.state = latest;
            self.migrating_legacy = false;
            Ok(())
        })();
        let _ = self.ports.unlock_product_state(&handle);
        step
    }

    pub(crate) fn bind(
        &mut self,
        run: &str,
        number: u64,
        warnings: &mut [String],
    ) -> Result<(), String> {
        if let Some(diags) = self.repair_warnings.get(run) {
            for diag in diags {
                if let Some(slot) = warnings.iter_mut().find(|w| *w == diag) {
                    if let Some(pos) = slot.find(". Run pdd product start") {
                        *slot = format!("{}.", &slot[..pos]);
                    }
                }
            }
        }
        let exact_match = !self.migrating_legacy
            && self.state.bindings.iter().filter(|r| r.run == run).count() == 1
            && self
                .state
                .bindings
                .iter()
                .any(|r| r.run == run && r.issue == number);
        if exact_match {
            return Ok(());
        }
        self.mutate(
            Some(StateBinding {
                run: run.to_string(),
                issue: number,
            }),
            None,
            None,
        )
    }

    fn actor(&mut self) -> Option<String> {
        if !self.actor_loaded {
            self.actor_loaded = true;
            self.actor_login = self.ports.current_actor(self.cwd).ok().flatten();
        }
        self.actor_login.clone()
    }

    fn trust(&mut self, issue: &ProductIssueRecord) -> &'static str {
        if matches!(
            issue.author_association.as_deref(),
            Some("OWNER" | "MEMBER" | "COLLABORATOR")
        ) {
            return "trusted";
        }
        let Some(login) = self.actor() else {
            return "unavailable";
        };
        if issue
            .author_login
            .as_deref()
            .is_some_and(|a| same_repo(&login, a))
        {
            "trusted"
        } else {
            "untrusted"
        }
    }

    fn is_valid_issue(
        &self,
        issue: &ProductIssueRecord,
        run: &str,
        expected_num: Option<u64>,
    ) -> bool {
        issue.number >= 1
            && expected_num.is_none_or(|n| issue.number == n)
            && !issue.is_pull_request
            && issue.repository_url.as_deref().is_none_or(|u| {
                same_repo(
                    u,
                    &format!("https://api.github.com/repos/{}", self.repository),
                )
            })
            && own_product_marker(&issue.body, run)
    }

    fn local_for(&self, number: u64, run: &str) -> Option<LocalRunRecord> {
        let expected_marker = product_marker(run);
        self.local_runs
            .iter()
            .find(|r| {
                r.number == number
                    && r.workflow.as_deref().is_none_or(|w| w == "feature")
                    && r.product_marker
                        .as_deref()
                        .is_none_or(|m| m == expected_marker)
            })
            .cloned()
    }

    fn record_failure(
        &mut self,
        run: &str,
        number: u64,
        reason: &str,
        confirmed: bool,
        warnings: &mut Vec<String>,
    ) -> SelectedRunIssue {
        let diag = format!(
            "Warning: Issue #{number} for {run} is unverified: {reason}. Run pdd product start {run} to link it again."
        );
        self.repair_warnings
            .entry(run.to_string())
            .or_default()
            .push(diag.clone());
        warnings.push(diag);
        SelectedRunIssue {
            issue: ProductIssueRecord {
                number,
                body: String::new(),
                state: None,
                author_login: None,
                author_association: None,
                created_at: None,
                repository_url: None,
                is_pull_request: false,
            },
            local: None,
            unverified: true,
            reason: Some(reason.to_string()),
            confirmed,
        }
    }

    fn inspect(
        &mut self,
        run: &str,
        number: u64,
        warnings: &mut Vec<String>,
    ) -> Result<SelectedRunIssue, String> {
        let fetched = match self.prefetched.remove(&number) {
            Some(res) => res,
            None => self
                .ports
                .issue_by_number(self.cwd, &self.repository, number),
        };
        let reply = match fetched {
            Ok(r) => r,
            Err(err) => {
                if err.starts_with("Timed out running ") {
                    return Err(err);
                }
                return Ok(self.record_failure(
                    run,
                    number,
                    "GitHub issue lookup is unavailable",
                    false,
                    warnings,
                ));
            }
        };
        let (reason, confirmed) = match reply {
            IssueLookupByNumber::HttpError { status, .. } => {
                let conf = status == 404;
                let msg = if conf {
                    "the saved issue is gone (404)".to_string()
                } else {
                    format!("GitHub returned HTTP {status}")
                };
                (msg, conf)
            }
            IssueLookupByNumber::Found(issue) => {
                if !self.is_valid_issue(&issue, run, Some(number)) {
                    (
                        "the issue repository or planned-run marker no longer matches".to_string(),
                        true,
                    )
                } else {
                    match self.trust(&issue) {
                        "trusted" => {
                            let local = self.local_for(number, run);
                            return Ok(SelectedRunIssue {
                                issue,
                                local,
                                unverified: false,
                                reason: None,
                                confirmed: false,
                            });
                        }
                        "untrusted" => ("the issue author is untrusted".to_string(), true),
                        _ => (
                            "the authenticated account is unavailable".to_string(),
                            false,
                        ),
                    }
                }
            }
        };
        if confirmed {
            self.excluded
                .entry(run.to_string())
                .or_default()
                .insert(number);
            self.mutate(
                None,
                Some(StateBinding {
                    run: run.to_string(),
                    issue: number,
                }),
                None,
            )?;
        }
        Ok(self.record_failure(run, number, &reason, confirmed, warnings))
    }

    fn bound_numbers_for(&self, run: &str) -> Vec<u64> {
        let expected_marker = product_marker(run);
        let excluded_for = self.excluded.get(run).cloned().unwrap_or_default();
        let mut numbers = Vec::new();
        let mut seen = HashSet::new();
        for b in &self.state.bindings {
            if b.run == run
                && b.issue >= 1
                && !excluded_for.contains(&b.issue)
                && seen.insert(b.issue)
            {
                numbers.push(b.issue);
            }
        }
        for rec in self.local_runs {
            if rec.workflow.as_deref() == Some("feature")
                && rec.product_marker.as_deref() == Some(expected_marker.as_str())
                && rec.number >= 1
                && !excluded_for.contains(&rec.number)
                && seen.insert(rec.number)
            {
                numbers.push(rec.number);
            }
        }
        numbers
    }

    pub(crate) fn prefetch_bound(&mut self, runs: &[&str]) {
        let mut unique = Vec::new();
        let mut seen = HashSet::new();
        for &run in runs {
            if self.direct.contains_key(run) {
                continue;
            }
            for num in self.bound_numbers_for(run) {
                if !self.prefetched.contains_key(&num) && seen.insert(num) {
                    unique.push(num);
                }
            }
        }
        if unique.is_empty() {
            return;
        }
        let batch = self
            .ports
            .fetch_issues_batch(self.cwd, &self.repository, &unique);
        self.prefetched.extend(batch);
    }

    pub(crate) fn clear_prefetched(&mut self) {
        self.prefetched.clear();
    }

    pub(crate) fn bound(
        &mut self,
        run: &str,
        repair: bool,
        warnings: &mut Vec<String>,
    ) -> Result<Option<SelectedRunIssue>, String> {
        if let Some(cached) = self.direct.get(run) {
            return Ok(cached.clone());
        }
        let numbers = self.bound_numbers_for(run);
        let mut candidates = Vec::new();
        let mut failed = Vec::new();
        for n in numbers {
            let cand = self.inspect(run, n, warnings)?;
            if cand.unverified {
                failed.push(cand);
            } else {
                candidates.push(cand);
            }
        }
        candidates.sort_by(|a, b| {
            compare_issues(&a.issue, &b.issue, a.local.is_some(), b.local.is_some())
        });
        let result = if let Some(first) = candidates.first().cloned() {
            if candidates.len() > 1 {
                warnings.push(format!(
                    "Warning: Multiple saved issues name {run}; using issue #{}.",
                    first.issue.number
                ));
            }
            self.bind(run, first.issue.number, warnings)?;
            Some(first)
        } else {
            failed.iter().find(|r| !r.confirmed).cloned().or_else(|| {
                if repair {
                    None
                } else {
                    failed.first().cloned()
                }
            })
        };
        self.direct.insert(run.to_string(), result.clone());
        Ok(result)
    }

    fn refresh(&mut self) -> Result<(), String> {
        if self.fresh {
            return Ok(());
        }
        let mut found: BTreeMap<u64, ProductIssueRecord> = BTreeMap::new();
        let mut page = 1usize;
        loop {
            let resp = self.ports.issue_page(
                self.cwd,
                &self.repository,
                PRODUCT_PREFIX,
                page,
                PAGE_SIZE,
            )?;
            let remaining = resp.total_count.saturating_sub((page - 1) * PAGE_SIZE);
            let expected = PAGE_SIZE.min(remaining);
            if resp.items.len() > PAGE_SIZE
                || resp.total_count > 1000
                || resp.incomplete_results
                || resp.items.len() != expected
            {
                return Err("GitHub returned an incomplete product issue search.".to_string());
            }
            for item in resp.items {
                found.insert(item.number, item);
            }
            if page * PAGE_SIZE >= resp.total_count {
                break;
            }
            page += 1;
        }
        let items: Vec<ProductIssueRecord> = found.into_values().collect();
        self.snapshot = Some(items.clone());
        self.fresh = true;
        self.mutate(
            None,
            None,
            Some(SearchCache {
                at: self.time_ms,
                items,
            }),
        )
    }

    fn select(
        &mut self,
        run: &str,
        repair: bool,
        warnings: &mut Vec<String>,
    ) -> Result<Option<SelectedRunIssue>, String> {
        let expected_marker = product_marker(run);
        let snap = self.snapshot.clone().unwrap_or_default();
        let excluded_for = self.excluded.get(run).cloned().unwrap_or_default();
        let mut trusted = Vec::new();
        let mut failed = Vec::new();
        for saved in snap {
            if excluded_for.contains(&saved.number)
                || !saved.body.contains(&expected_marker)
                || saved.is_pull_request
            {
                continue;
            }
            if !own_product_marker(&saved.body, run) {
                warnings.push(format!(
                    "Warning: Ignored issue #{} with ambiguous planned-run markers.",
                    saved.number
                ));
                continue;
            }
            if !self.fresh && self.trust(&saved) != "trusted" {
                warnings.push(format!(
                    "Warning: Ignored untrusted issue #{} for {run}.",
                    saved.number
                ));
                continue;
            }
            if !self.fresh {
                let cand = self.inspect(run, saved.number, warnings)?;
                if cand.unverified {
                    failed.push(cand);
                    continue;
                }
                trusted.push(cand.issue);
            } else if self.is_valid_issue(&saved, run, Some(saved.number))
                && self.trust(&saved) == "trusted"
            {
                trusted.push(saved);
            } else {
                warnings.push(format!(
                    "Warning: Ignored untrusted issue #{} for {run}.",
                    saved.number
                ));
            }
        }
        trusted.sort_by(|a, b| {
            compare_issues(
                a,
                b,
                self.local_for(a.number, run).is_some(),
                self.local_for(b.number, run).is_some(),
            )
        });
        if trusted.len() > 1 {
            warnings.push(format!(
                "Warning: Multiple trusted issues name {run}; using issue #{}.",
                trusted[0].number
            ));
        }
        let Some(winner) = trusted.into_iter().next() else {
            return Ok(failed.iter().find(|r| !r.confirmed).cloned().or_else(|| {
                if repair {
                    None
                } else {
                    failed.first().cloned()
                }
            }));
        };
        let num = winner.number;
        self.bind(run, num, warnings)?;
        let local = self.local_for(num, run);
        Ok(Some(SelectedRunIssue {
            issue: winner,
            local,
            unverified: false,
            reason: None,
            confirmed: false,
        }))
    }

    pub(crate) fn find(
        &mut self,
        run: &str,
        create: bool,
        warnings: &mut Vec<String>,
    ) -> Result<Option<SelectedRunIssue>, String> {
        if let Some(known) = self.bound(run, create, warnings)? {
            return Ok(Some(known));
        }
        if self.snapshot.is_none() {
            self.refresh()?;
        }
        let mut selected = self.select(run, create, warnings)?;
        if selected.is_none() && create && !self.fresh {
            self.refresh()?;
            selected = self.select(run, create, warnings)?;
        }
        Ok(selected)
    }
}
