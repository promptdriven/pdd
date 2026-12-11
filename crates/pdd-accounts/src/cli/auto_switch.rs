//! Shell auto-switch wrapper generator and atomic profile installer/refresher
//! matching `src/accounts/auto-switch.mjs` and `runAutoCommand`.

use crate::cloud::state::resolve_home_dir;
use crate::config::claude_gateway::restore_local_claude_gateway_config;
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow, set_unix_mode};
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use uuid::Uuid;

fn metadata_mode(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

fn set_file_unix_mode(file: &File, mode: u32) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(mode))
    }
    #[cfg(not(unix))]
    {
        let _ = (file, mode);
        Ok(())
    }
}

fn write_atomic_preserving_symlink_and_mode(
    target_path: &Path,
    content: &[u8],
    default_mode: u32,
) -> Result<(PathBuf, u32), String> {
    let mut write_path = target_path.to_path_buf();
    let mut mode = default_mode;
    if let Ok(lstat) = fs::symlink_metadata(target_path) {
        if lstat.file_type().is_symlink() {
            if let Ok(real) = fs::canonicalize(target_path) {
                write_path = real;
            }
        }
        if let Ok(st) = fs::metadata(&write_path) {
            let m = metadata_mode(&st);
            if m != 0 {
                mode = m;
            }
        }
    }
    if let Some(parent) = write_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    let name = write_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("pdd");
    let tmp_path = write_path.with_file_name(format!(
        "{name}.{}.{}.tmp",
        std::process::id(),
        Uuid::new_v4()
    ));
    let write_res = (|| -> Result<(), String> {
        let mut fopts = OpenOptions::new();
        fopts.write(true).create_new(true);
        open_options_mode(&mut fopts, mode);
        open_options_nofollow(&mut fopts);
        let mut f = fopts
            .open(&tmp_path)
            .map_err(|e| format!("open {}: {e}", tmp_path.display()))?;
        std::io::Write::write_all(&mut f, content)
            .map_err(|e| format!("write {}: {e}", tmp_path.display()))?;
        let _ = set_file_unix_mode(&f, mode);
        drop(f);
        fs::rename(&tmp_path, &write_path).map_err(|e| {
            format!(
                "rename {} -> {}: {e}",
                tmp_path.display(),
                write_path.display()
            )
        })?;
        let _ = set_unix_mode(&write_path, mode);
        Ok(())
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    write_res?;
    Ok((write_path, mode))
}

pub const AUTO_BEGIN: &str = "# >>> pdd accounts auto >>>";
pub const AUTO_END: &str = "# <<< pdd accounts auto <<<";

const FISH_AUTO_BLOCK: &str = r#"# >>> pdd accounts auto >>>
functions -e codex claude 2>/dev/null; or true
function codex --wraps codex
  set -l _pdd_mhome "$HOME/.local/state/pdd/codex-home"
  if set -q XDG_STATE_HOME; and test -n "$XDG_STATE_HOME"
    set _pdd_mhome (string replace -r '/+$' '' -- "$XDG_STATE_HOME")"/pdd/codex-home"
  end
  if set -q PDD_STATE_DIR; and test -n "$PDD_STATE_DIR"
    set _pdd_mhome (string replace -r '/+$' '' -- "$PDD_STATE_DIR")"/codex-home"
  end
  set _pdd_mhome (string replace -a '/./' '/' -- "$_pdd_mhome")
  set -l _pdd_cur_home ""
  set -l _pdd_is_mhome 0
  if set -q CODEX_HOME; and test -n "$CODEX_HOME"
    set _pdd_cur_home (string replace -a '/./' '/' -- (string replace -r '/+$' '' -- "$CODEX_HOME"))
    if test "$_pdd_cur_home" = "$_pdd_mhome"
      set _pdd_is_mhome 1
    else if test -e "$_pdd_cur_home"; and test -e "$_pdd_mhome"; and test "$_pdd_cur_home" -ef "$_pdd_mhome"
      set _pdd_is_mhome 1
    end
  end
  set -l _pdd_sub ""
  set -l _pdd_next ""
  set -l _pdd_skip 0
  for _pdd_arg in $argv
    if test $_pdd_skip -eq 1
      set _pdd_skip 0
      continue
    end
    if test "$_pdd_arg" = "--"
      break
    end
    if test -z "$_pdd_sub"
      switch "$_pdd_arg"
        case -c --config --enable --disable --remote --remote-auth-token-env -i --image -m --model --local-provider -p --profile -s --sandbox -C --cd --add-dir -a --ask-for-approval --color -o --output-last-message
          set _pdd_skip 1
          continue
        case '-*'
          continue
        case logout login
          set _pdd_sub "$_pdd_arg"
          continue
        case agents exec e review mcp mcp-server plugin app-server remote-control app completion update doctor sandbox debug apply a resume queue archive delete migrate-rollouts migrate-nfs-db unarchive fork cloud exec-server features help
          set _pdd_sub "$_pdd_arg"
          break
        case '*'
          break
      end
    else if test -z "$_pdd_next"
      switch "$_pdd_arg"
        case '-*'
          continue
      end
      set _pdd_next "$_pdd_arg"
      break
    end
  end
  if test "$_pdd_sub" = "logout"; or begin; test "$_pdd_sub" = "login"; and test "$_pdd_next" != "status"; end
    if test $_pdd_is_mhome -eq 1
      echo "pdd accounts: refusing to run 'codex $_pdd_sub' inside PDD-managed CODEX_HOME ($_pdd_mhome) so the Cloud token is not revoked. Use 'pdd accounts pause', 'pdd accounts remove', or 'pdd accounts use' instead (or set -e CODEX_HOME to manage ~/.codex)." >&2
      return 1
    end
    command codex $argv
    return $status
  end
  if test -z "$_pdd_cur_home"; or test $_pdd_is_mhome -eq 1
    if test "$PDD_LEGACY_PTY_ROTATE" = "1"
      set -l _pdd_cx_home ""
      if command -sq pdd
        set _pdd_cx_home (env PDD_PRINT_CODEX_HOME=1 pdd accounts sync --provider codex --quiet --timeout-ms 1200 2>/dev/null; or true)
      end
      if test -n "$_pdd_cx_home"; and test -f "$_pdd_cx_home/auth.json"
        if isatty stdin; and isatty stdout; and begin; test -z "$_pdd_sub"; or test "$_pdd_sub" = "resume"; or test "$_pdd_sub" = "fork"; end
          CODEX_HOME="$_pdd_cx_home" pdd accounts codex -- $argv
          return $status
        end
        CODEX_HOME="$_pdd_cx_home" command codex $argv
        return $status
      end
    else if command -sq pdd-codex
      if test $_pdd_is_mhome -eq 1
        env -u CODEX_HOME PDD_CODEX_AUTO_FAIL_OPEN=1 pdd-codex $argv
      else
        PDD_CODEX_AUTO_FAIL_OPEN=1 command pdd-codex $argv
      end
      return $status
    end
    if set -q CODEX_HOME
      env -u CODEX_HOME codex $argv
      return $status
    end
  end
  command codex $argv
end
function claude --wraps claude
  if set -q CLAUDE_CONFIG_DIR; and test -n "$CLAUDE_CONFIG_DIR"
    command claude $argv
    return $status
  end
  if test (count $argv) -gt 0
    switch $argv[1]
      case auth login logout setup-token -v --version -h --help
        command claude $argv
        return $status
    end
  end
  if command -sq pdd-claude
    PDD_CLAUDE_AUTO_FAIL_OPEN=1 command pdd-claude $argv
    return $status
  end
  command claude $argv
end
# <<< pdd accounts auto <<<"#;

const SH_AUTO_BLOCK: &str = r#"# >>> pdd accounts auto >>>
unalias codex claude 2>/dev/null || true
codex() {
  local _pdd_mhome="$HOME/.local/state/pdd/codex-home"
  if [ -n "${XDG_STATE_HOME:-}" ]; then
    _pdd_mhome="${XDG_STATE_HOME%/}/pdd/codex-home"
  fi
  if [ -n "${PDD_STATE_DIR:-}" ]; then
    _pdd_mhome="${PDD_STATE_DIR%/}/codex-home"
  fi
  while [ "${_pdd_mhome#*/./}" != "$_pdd_mhome" ]; do _pdd_mhome="${_pdd_mhome%%/./*}/${_pdd_mhome#*/./}"; done
  local _pdd_cur_home="${CODEX_HOME:-}" _pdd_is_mhome=0
  while [ -n "$_pdd_cur_home" ] && [ "${_pdd_cur_home%/}" != "$_pdd_cur_home" ]; do _pdd_cur_home="${_pdd_cur_home%/}"; done
  while [ "${_pdd_cur_home#*/./}" != "$_pdd_cur_home" ]; do _pdd_cur_home="${_pdd_cur_home%%/./*}/${_pdd_cur_home#*/./}"; done
  if [ -n "$_pdd_cur_home" ]; then
    if [ "$_pdd_cur_home" = "$_pdd_mhome" ]; then
      _pdd_is_mhome=1
    elif [ -e "$_pdd_cur_home" ] && [ -e "$_pdd_mhome" ] && [ "$_pdd_cur_home" -ef "$_pdd_mhome" ]; then
      _pdd_is_mhome=1
    fi
  fi
  local _pdd_sub="" _pdd_next="" _pdd_skip=0 _pdd_arg
  for _pdd_arg in "$@"; do
    if [ "$_pdd_skip" -eq 1 ]; then
      _pdd_skip=0
      continue
    fi
    if [ "$_pdd_arg" = "--" ]; then
      break
    fi
    if [ -z "$_pdd_sub" ]; then
      case "$_pdd_arg" in
        -c|--config|--enable|--disable|--remote|--remote-auth-token-env|-i|--image|-m|--model|--local-provider|-p|--profile|-s|--sandbox|-C|--cd|--add-dir|-a|--ask-for-approval|--color|-o|--output-last-message)
          _pdd_skip=1
          continue
          ;;
        -*) continue ;;
        logout|login)
          _pdd_sub="$_pdd_arg"
          continue
          ;;
        agents|exec|e|review|mcp|mcp-server|plugin|app-server|remote-control|app|completion|update|doctor|sandbox|debug|apply|a|resume|queue|archive|delete|migrate-rollouts|migrate-nfs-db|unarchive|fork|cloud|exec-server|features|help)
          _pdd_sub="$_pdd_arg"
          break
          ;;
        *)
          break
          ;;
      esac
    elif [ -z "$_pdd_next" ]; then
      case "$_pdd_arg" in
        -*) continue ;;
      esac
      _pdd_next="$_pdd_arg"
      break
    fi
  done
  if [ "$_pdd_sub" = "logout" ] || { [ "$_pdd_sub" = "login" ] && [ "$_pdd_next" != "status" ]; }; then
    if [ "$_pdd_is_mhome" -eq 1 ]; then
      printf '%s\n' "pdd accounts: refusing to run 'codex $_pdd_sub' inside PDD-managed CODEX_HOME ($_pdd_mhome) so the Cloud token is not revoked. Use 'pdd accounts pause', 'pdd accounts remove', or 'pdd accounts use' instead (or unset CODEX_HOME to manage ~/.codex)." >&2
      return 1
    fi
    command codex "$@"
    return $?
  fi
  if [ -z "$_pdd_cur_home" ] || [ "$_pdd_is_mhome" -eq 1 ]; then
    if [ "${PDD_LEGACY_PTY_ROTATE:-}" = "1" ]; then
      local _pdd_cx_home=""
      if command -v pdd >/dev/null 2>&1; then
        _pdd_cx_home="$(PDD_PRINT_CODEX_HOME=1 pdd accounts sync --provider codex --quiet --timeout-ms 1200 2>/dev/null || true)"
      fi
      if [ -n "$_pdd_cx_home" ] && [ -f "$_pdd_cx_home/auth.json" ]; then
        if [ -t 0 ] && [ -t 1 ] && { [ -z "$_pdd_sub" ] || [ "$_pdd_sub" = "resume" ] || [ "$_pdd_sub" = "fork" ]; }; then
          CODEX_HOME="$_pdd_cx_home" pdd accounts codex -- "$@"
          return $?
        fi
        CODEX_HOME="$_pdd_cx_home" command codex "$@"
        return $?
      fi
    elif command -v pdd-codex >/dev/null 2>&1; then
      if [ "$_pdd_is_mhome" -eq 1 ]; then
        (unset CODEX_HOME; PDD_CODEX_AUTO_FAIL_OPEN=1 command pdd-codex "$@")
      else
        PDD_CODEX_AUTO_FAIL_OPEN=1 command pdd-codex "$@"
      fi
      return $?
    fi
    if [ -n "${CODEX_HOME:-}" ]; then
      (unset CODEX_HOME; command codex "$@")
      return $?
    fi
  fi
  command codex "$@"
}
claude() {
  if [ -n "${CLAUDE_CONFIG_DIR:-}" ]; then
    command claude "$@"
    return $?
  fi
  case "${1:-}" in
    auth|login|logout|setup-token|-v|--version|-h|--help)
      command claude "$@"
      return $?
      ;;
  esac
  if command -v pdd-claude >/dev/null 2>&1; then
    PDD_CLAUDE_AUTO_FAIL_OPEN=1 command pdd-claude "$@"
    return $?
  fi
  command claude "$@"
}
# <<< pdd accounts auto <<<"#;

pub fn render_auto_switch_block(shell: &str) -> &'static str {
    if shell == "fish" {
        FISH_AUTO_BLOCK
    } else {
        SH_AUTO_BLOCK
    }
}

pub fn apply_auto_switch_block(existing_text: &str, shell: &str) -> String {
    let block = format!("{}\n", render_auto_switch_block(shell));
    if let Some(start) = existing_text.find(AUTO_BEGIN) {
        if let Some(rel_end) = existing_text[start + AUTO_BEGIN.len()..].find(AUTO_END) {
            let mut end = start + AUTO_BEGIN.len() + rel_end + AUTO_END.len();
            if existing_text.as_bytes().get(end) == Some(&b'\n') {
                end += 1;
            }
            let mut out = String::with_capacity(existing_text.len() + block.len());
            out.push_str(&existing_text[..start]);
            out.push_str(&block);
            out.push_str(&existing_text[end..]);
            return out;
        }
    }
    if existing_text.is_empty() {
        block
    } else if existing_text.ends_with('\n') {
        format!("{existing_text}\n{block}")
    } else {
        format!("{existing_text}\n\n{block}")
    }
}

pub fn remove_auto_switch_block(existing_text: &str) -> String {
    if !existing_text.contains(AUTO_BEGIN) {
        return existing_text.to_string();
    }
    let mut text = existing_text.to_string();
    while let Some(start) = text.find(AUTO_BEGIN) {
        let Some(rel_end) = text[start + AUTO_BEGIN.len()..].find(AUTO_END) else {
            break;
        };
        let mut end = start + AUTO_BEGIN.len() + rel_end + AUTO_END.len();
        if text.as_bytes().get(end) == Some(&b'\n') {
            end += 1;
        }
        if start >= 2 && &text[start - 2..start] == "\n\n" {
            let mut next = String::new();
            next.push_str(&text[..start - 2]);
            next.push('\n');
            next.push_str(&text[end..]);
            text = next;
        } else if start >= 1 && &text[start - 1..start] == "\n" {
            let mut next = String::new();
            next.push_str(&text[..start - 1]);
            next.push_str(&text[end..]);
            text = next;
        } else {
            let mut next = String::new();
            next.push_str(&text[..start]);
            next.push_str(&text[end..]);
            text = next;
        }
    }
    text
}

pub struct ShellProfileEntry {
    path: PathBuf,
    shell: &'static str,
}

impl ShellProfileEntry {
    pub fn path(&self) -> &PathBuf {
        &self.path
    }

    pub fn shell(&self) -> &'static str {
        self.shell
    }
}

pub fn shell_profile_entries(
    env: &BTreeMap<String, String>,
    require_explicit_home: bool,
) -> Vec<ShellProfileEntry> {
    let has_explicit_home = env
        .get("HOME")
        .map(|s| s.trim())
        .is_some_and(|s| !s.is_empty());
    if require_explicit_home && !has_explicit_home {
        return Vec::new();
    }
    let home = resolve_home_dir(env);
    let xdg_config = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".config"));
    vec![
        ShellProfileEntry {
            path: home.join(".zshrc"),
            shell: "zsh",
        },
        ShellProfileEntry {
            path: home.join(".bashrc"),
            shell: "bash",
        },
        ShellProfileEntry {
            path: xdg_config.join("fish").join("config.fish"),
            shell: "fish",
        },
    ]
}

pub fn refresh_installed_auto_switch_blocks(env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let entries = shell_profile_entries(env, true);
    let mut upgraded = Vec::new();
    for entry in entries {
        let Ok(existing) = fs::read_to_string(&entry.path) else {
            continue;
        };
        let Some(begin_idx) = existing.find(AUTO_BEGIN) else {
            continue;
        };
        if !existing[begin_idx + AUTO_BEGIN.len()..].contains(AUTO_END) {
            continue;
        }
        let next = apply_auto_switch_block(&existing, entry.shell);
        if next == existing {
            continue;
        }
        if write_atomic_preserving_symlink_and_mode(&entry.path, next.as_bytes(), 0o644).is_ok() {
            upgraded.push(entry.path);
        }
    }
    upgraded
}

pub fn run_auto_command(mode: Option<&str>, env: &BTreeMap<String, String>) -> (i32, String) {
    let targets = shell_profile_entries(env, false);
    match mode {
        Some("status") => {
            let active: Vec<String> = targets
                .iter()
                .filter(|e| {
                    fs::read_to_string(&e.path)
                        .map(|s| s.contains(AUTO_BEGIN))
                        .unwrap_or(false)
                })
                .map(|e| e.path.display().to_string())
                .collect();
            if active.is_empty() {
                (0, "Terminal auto-switch: off (default).".to_string())
            } else {
                (
                    0,
                    format!("Terminal auto-switch: on ({}).", active.join(", ")),
                )
            }
        }
        Some("on") => {
            for entry in targets {
                let current = match fs::read_to_string(&entry.path) {
                    Ok(s) => s,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
                    Err(e) => {
                        return (1, format!("Failed to read {}: {e}", entry.path.display()));
                    }
                };
                let updated = apply_auto_switch_block(&current, entry.shell);
                if updated != current {
                    if let Err(e) = write_atomic_preserving_symlink_and_mode(
                        &entry.path,
                        updated.as_bytes(),
                        0o644,
                    ) {
                        return (1, format!("Failed to update {}: {e}", entry.path.display()));
                    }
                }
            }
            (
                0,
                "Enabled opt-in terminal auto-switch in ~/.zshrc, ~/.bashrc, and ~/.config/fish/config.fish. Open a new shell or source your profile.".to_string(),
            )
        }
        Some("off") => {
            for entry in targets {
                let current = match fs::read_to_string(&entry.path) {
                    Ok(s) => s,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    Err(e) => {
                        return (1, format!("Failed to read {}: {e}", entry.path.display()));
                    }
                };
                let updated = remove_auto_switch_block(&current);
                if updated != current {
                    if let Err(e) = write_atomic_preserving_symlink_and_mode(
                        &entry.path,
                        updated.as_bytes(),
                        0o644,
                    ) {
                        return (1, format!("Failed to update {}: {e}", entry.path.display()));
                    }
                }
            }
            let _ = restore_local_claude_gateway_config(env, None, true);
            (
                0,
                "Removed terminal auto-switch wrapper from ~/.zshrc, ~/.bashrc, and ~/.config/fish/config.fish.".to_string(),
            )
        }
        _ => (2, "Use pdd accounts auto on|off|status.".to_string()),
    }
}
