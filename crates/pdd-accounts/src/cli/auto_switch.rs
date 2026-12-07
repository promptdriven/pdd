// Prompt: prompts/cli/accounts-cli.prompt.md

//! Shell auto-switch wrappers, PATH shims, and profile installation.

use crate::cloud::state::resolve_home_dir;
use crate::config::claude_gateway::restore_local_claude_gateway_config;
use pdd_infra::fs_safe::write_atomic_preserving_symlink_and_mode;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

#[cfg(unix)]
use pdd_infra::fs_safe::{create_private_dir_atomic, write_atomic_private};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::Path;

pub const AUTO_BEGIN: &str = "# >>> pdd accounts auto >>>";
pub const AUTO_END: &str = "# <<< pdd accounts auto <<<";

const FISH_AUTO_BLOCK: &str = r#"# >>> pdd accounts auto >>>
functions -e codex claude 2>/dev/null; or true
function codex --wraps codex
  if test -x "$HOME/.pdd/shims/codex"
    "$HOME/.pdd/shims/codex" $argv
    return $status
  end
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
  if test -x "$HOME/.pdd/shims/claude"
    "$HOME/.pdd/shims/claude" $argv
    return $status
  end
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
_pdd_auto_launch() {
  if [ "${_pdd_in_shim:-}" = 1 ]; then
    exec "$@"
  fi
  command "$@"
}
_pdd_auto_launch_without_codex_home() {
  if [ "${_pdd_in_shim:-}" = 1 ]; then
    unset CODEX_HOME
    exec "$@"
  fi
  (unset CODEX_HOME; command "$@")
}
codex() {
  if [ "${_pdd_in_shim:-}" != 1 ] && [ -x "$HOME/.pdd/shims/codex" ]; then
    "$HOME/.pdd/shims/codex" "$@"
    return $?
  fi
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
    _pdd_auto_launch codex "$@"
    return $?
  fi
  if [ "${PDD_ACCOUNTS_DIRECT:-}" = 1 ]; then
    if [ "$_pdd_is_mhome" -eq 1 ]; then
      _pdd_auto_launch_without_codex_home codex "$@"
    else
      _pdd_auto_launch codex "$@"
    fi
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
          CODEX_HOME="$_pdd_cx_home" _pdd_auto_launch pdd accounts codex -- "$@"
          return $?
        fi
        CODEX_HOME="$_pdd_cx_home" _pdd_auto_launch codex "$@"
        return $?
      fi
    elif command -v pdd-codex >/dev/null 2>&1; then
      if [ "$_pdd_is_mhome" -eq 1 ]; then
        PDD_CODEX_AUTO_FAIL_OPEN=1 _pdd_auto_launch_without_codex_home pdd-codex "$@"
      else
        PDD_CODEX_AUTO_FAIL_OPEN=1 _pdd_auto_launch pdd-codex "$@"
      fi
      return $?
    fi
    if [ -n "${CODEX_HOME:-}" ]; then
      _pdd_auto_launch_without_codex_home codex "$@"
      return $?
    fi
  fi
  _pdd_auto_launch codex "$@"
}
claude() {
  if [ "${_pdd_in_shim:-}" != 1 ] && [ -x "$HOME/.pdd/shims/claude" ]; then
    "$HOME/.pdd/shims/claude" "$@"
    return $?
  fi
  if [ "${PDD_ACCOUNTS_DIRECT:-}" = 1 ] || [ -n "${CLAUDE_CONFIG_DIR:-}" ]; then
    _pdd_auto_launch claude "$@"
    return $?
  fi
  case "${1:-}" in
    auth|login|logout|setup-token|-v|--version|-h|--help)
      _pdd_auto_launch claude "$@"
      return $?
      ;;
  esac
  if command -v pdd-claude >/dev/null 2>&1; then
    PDD_CLAUDE_AUTO_FAIL_OPEN=1 _pdd_auto_launch pdd-claude "$@"
    return $?
  fi
  _pdd_auto_launch claude "$@"
}
# <<< pdd accounts auto <<<"#;

#[cfg(unix)]
const SHIM_HEADER: &str = "#!/bin/sh\n# Managed by pdd accounts auto\n";
#[cfg(unix)]
const SHIM_PATH_FILTER: &str = r#"_pdd_in_shim=1
case "$0" in
  */*) _pdd_shim_dir=${0%/*} ;;
  *) _pdd_shim_dir=. ;;
esac
_pdd_path_rest=${PATH-}:
_pdd_clean_path=
_pdd_separator=
while [ -n "$_pdd_path_rest" ]; do
  _pdd_entry=${_pdd_path_rest%%:*}
  _pdd_path_rest=${_pdd_path_rest#*:}
  if [ "${_pdd_entry:-.}" -ef "$_pdd_shim_dir" ]; then
    continue
  fi
  _pdd_clean_path=$_pdd_clean_path$_pdd_separator$_pdd_entry
  _pdd_separator=:
done
# An empty search list must not add the current directory implicitly.
if [ -z "$_pdd_separator" ]; then _pdd_clean_path=/dev/null; fi
export PATH="$_pdd_clean_path"
"#;

#[cfg(unix)]
const SHIM_COMMANDS: [&str; 2] = ["codex", "claude"];

#[cfg(unix)]
fn shim_dir(env: &BTreeMap<String, String>) -> PathBuf {
    pdd_infra::fs_safe::resolve_absolute(&resolve_home_dir(env).join(".pdd/shims"))
}

#[cfg(unix)]
fn shim_metadata(path: &Path) -> std::io::Result<Option<fs::Metadata>> {
    match fs::symlink_metadata(path) {
        Ok(metadata) => Ok(Some(metadata)),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(err),
    }
}

#[cfg(unix)]
fn is_managed_shim(path: &Path, metadata: &fs::Metadata) -> bool {
    use std::io::Read;

    let mut header = [0; SHIM_HEADER.len()];
    metadata.is_file()
        && fs::File::open(path)
            .and_then(|mut file| file.read_exact(&mut header))
            .is_ok()
        && header == SHIM_HEADER.as_bytes()
}

#[cfg(unix)]
fn manage_shims(dir: &Path, install: bool) -> Result<(), String> {
    match shim_metadata(dir).map_err(|err| err.to_string())? {
        Some(metadata) if !metadata.is_dir() => {
            return if install {
                Err(format!("{} must be a directory", dir.display()))
            } else {
                Ok(())
            };
        }
        None if !install => return Ok(()),
        _ => {}
    }
    let mut entries = Vec::new();
    for name in SHIM_COMMANDS {
        let path = dir.join(name);
        let metadata = shim_metadata(&path).map_err(|err| err.to_string())?;
        let managed = metadata
            .as_ref()
            .is_some_and(|meta| is_managed_shim(&path, meta));
        if install && metadata.is_some() && !managed {
            return Err(format!("{} is not a managed shim", path.display()));
        }
        entries.push((name, path, managed));
    }
    if install {
        create_private_dir_atomic(dir, true).map_err(|err| err.to_string())?;
    }
    for (name, path, managed) in entries {
        if install {
            let script = format!("{SHIM_HEADER}{SHIM_PATH_FILTER}{SH_AUTO_BLOCK}\n{name} \"$@\"\n");
            write_atomic_private(&path, script.as_bytes(), 0o700, 0o700)?;
        } else if managed {
            match fs::remove_file(&path) {
                Ok(()) => {}
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
                Err(err) => return Err(format!("{}: {err}", path.display())),
            }
        }
    }
    if !install {
        match fs::remove_dir(dir) {
            Ok(()) => {}
            Err(err)
                if matches!(
                    err.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::DirectoryNotEmpty
                ) => {}
            Err(err) => return Err(err.to_string()),
        }
    }
    Ok(())
}

#[cfg(unix)]
pub(crate) fn path_without_managed_shim(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    let path = env.get("PATH")?;
    let dir = shim_dir(env);
    if !fs::symlink_metadata(&dir).is_ok_and(|meta| meta.is_dir())
        || !SHIM_COMMANDS.iter().any(|name| {
            let shim = dir.join(name);
            fs::symlink_metadata(&shim).is_ok_and(|meta| is_managed_shim(&shim, &meta))
        })
    {
        return None;
    }
    let dir = fs::canonicalize(dir).ok()?;
    let original: Vec<_> = std::env::split_paths(path).collect();
    let entries: Vec<_> = original
        .iter()
        .filter(|entry| fs::canonicalize(cwd.join(entry)).as_ref().ok() != Some(&dir))
        .collect();
    if entries.len() == original.len() {
        return None;
    }
    if entries.is_empty() {
        Some("/dev/null".into())
    } else {
        std::env::join_paths(entries).ok()?.into_string().ok()
    }
}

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
    let explicit_home = env
        .get("HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    if require_explicit_home && explicit_home.is_none() {
        return Vec::new();
    }
    let home = explicit_home.unwrap_or_else(|| resolve_home_dir(env));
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
    #[cfg(unix)]
    let shims = shim_dir(env);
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
            #[allow(unused_mut)]
            let mut message = if active.is_empty() {
                "Terminal auto-switch: off (default).".to_string()
            } else {
                format!("Terminal auto-switch: on ({}).", active.join(", "))
            };
            #[cfg(unix)]
            {
                let count = if fs::symlink_metadata(&shims).is_ok_and(|meta| meta.is_dir()) {
                    SHIM_COMMANDS
                        .iter()
                        .filter(|name| {
                            let path = shims.join(name);
                            fs::symlink_metadata(&path).is_ok_and(|meta| {
                                meta.permissions().mode() & 0o100 != 0
                                    && is_managed_shim(&path, &meta)
                            })
                        })
                        .count()
                } else {
                    0
                };
                let status = match count {
                    0 => "off",
                    n if n == SHIM_COMMANDS.len() => "on",
                    _ => "incomplete",
                };
                message.push_str(&format!("\nPATH shims: {status} ({}).", shims.display()));
            }
            (0, message)
        }
        Some("on") => {
            #[cfg(unix)]
            if let Err(err) = manage_shims(&shims, true) {
                return (1, format!("Failed to install PATH shims: {err}"));
            }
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
            #[allow(unused_mut)]
            let mut message = "Enabled opt-in terminal auto-switch in ~/.zshrc, ~/.bashrc, and ~/.config/fish/config.fish. Open a new shell or source your profile.".to_string();
            #[cfg(unix)]
            {
                let dir = shims.to_string_lossy().replace('\'', "'\\''");
                message.push_str(&format!("\nFor scripts and non-interactive shells, prepend the shim directory to PATH:\n  export PATH='{dir}':\"$PATH\"\nSet PDD_ACCOUNTS_DIRECT=1 to use stock executables."));
            }
            (0, message)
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
            #[cfg(unix)]
            if let Err(err) = manage_shims(&shims, false) {
                return (1, format!("Failed to remove PATH shims: {err}"));
            }
            (
                0,
                "Removed terminal auto-switch wrappers and managed PATH shims.".to_string(),
            )
        }
        _ => (2, "Use pdd accounts auto on|off|status.".to_string()),
    }
}
