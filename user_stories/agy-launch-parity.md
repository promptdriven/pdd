# Keep pdd agy fast, idle-quiet, and clean

As a developer using `pdd agy` across multiple terminals, I want offline commands to skip wrapper setup, idle sessions to avoid re-reading `last_conversations.json`, warm shared leases to reuse locally without blocking network probes, dead metadata-less folders to be swept safely, and `-r`/`--resume` flags to restore in Herdr, so that `pdd agy` matches stock `agy` responsiveness and idle efficiency.

## Acceptance criteria

1. **offline-commands-bypass-wrapper-setup** `pdd agy --version`, `pdd agy mcp list`, and `pdd agy conversations list` route offline directly to stock `agy`, whereas `pdd agy --help --model gemini-2.5-pro`, `pdd agy --account team-a --version`, and `pdd agy -p hello` do not take offline passthrough.
2. **stat-fingerprint-skips-idle-resume-reads** When `last_conversations.json` has an unchanged 7-field `stat()` fingerprint, the watcher skips reading (`should_read` false, reason "unchanged"); when `ino` or `mtime_nsec` changes, or on exit with `force_final_check` true, it reads the file; when absent, it skips (`file_absent`).
3. **warm-shared-lease-reuses-without-cloud-probes** A live unexpired shared Gemini lease heartbeated `12000` ms ago (within `60000` ms) with `cached_pool` "gemini" and `cached_gemini_depleted` false returns `fast_reuse` ("warm_local_match") for a plain launch, while a stale heartbeat (`75000` ms), a `--model claude-*` request against a Gemini lease, a conflicting `pinned_default_id`, or a labelless lease falls back to `probe_cloud`, and an invalidated or zero-PID lease returns `invalid_local`.
4. **sweep-metadata-less-orphans-past-grace-window** A metadata-less valid session folder aged `600000` ms (`10` minutes) is swept (`stale_metadata_less_orphan`) while a `30000`-ms-old folder stays intact (`within_grace_window`), symlinks or foreign-owned folders stay untouched (`unsafe_dir`), and dead recorded-PID folders sweep immediately (`dead_recorded_pids`).
5. **capture-resume-and-short-r-flags** Forwarding `-r conv-7`, `--resume=conv-8`, or `--conversation conv-9` extracts the conversation ID before `--`, while flags after `--` return `null`.
6. **herdr-resume-skips-ephemeral-and-recognizes-continue** `classify_agy_herdr_resume` returns `mode: "disabled_ephemeral"` for `-p`, `--print`, `--prompt`, or `--no-session-persistence` (even when paired with `--conversation` or `--continue`), returns `mode: "continue_workspace"` with `continue_latest: true` for `--continue` or `-c`, returns `mode: "explicit_id"` for `-r conv-7`, and returns `mode: "watch_index"` for plain interactive runs, `-i "-p"`, or `-- -p`.

## Rules to check

- Offline passthrough never activates when an inference or wrapper session flag is present. Forbidden: returning `offline_passthrough` true when `--model`, `-p`, or `--account` is set.
- Orphan sweeping never deletes symlinks, foreign-owned directories, live sessions, or metadata-less folders younger than `grace_window_ms`. Forbidden: returning `sweep` true for `is_safe_dir` false, `any_pid_alive` true, or `dir_age_ms < grace_window_ms`.
- Warm lease fast-path never bypasses Cloud probes on invalidated, stale, labelless, or pool-mismatched leases. Forbidden: returning `fast_reuse` when `invalidated` is true, `heartbeat_age_ms > warm_window_ms`, `account_id` is empty, or `requested_pool` mismatches `cached_pool`.
- Non-interactive or ephemeral `agy` runs never report to Herdr. Forbidden: returning anything other than `disabled_ephemeral` when `-p`, `--print`, `--prompt`, or `--no-session-persistence` appears before `--`.
