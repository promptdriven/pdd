---
kind: native-only
reason: Uses filesystem metadata and descriptors, exclusive creation, Unix modes, and same-directory rename.
---

# Bounded file reads and private state writes

Reads regular repository files safely, mirrors selected worktree paths, and creates or replaces private state.

Callers need bounded reads and explicit refusal when a path points somewhere unsafe.

**In short**
- Starts when a caller reads a repository file, overlays selected paths, or prepares private state.
- The shared limits are 2 MiB for a default full read and 4096 bytes for headers.
- Path and file refusals report read status or a diagnostic. Atomic writes clean up their temporary file on failure.

![Inputs, outputs and dependencies of cli/infra-fs-safe](../../.pdd/cards/cli/infra-fs-safe.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Function | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `read_regular_bytes`, `read_safe_utf8`, `read_safe_head_utf8`, `read_bounded_utf8` | Root and relative path or direct path, byte limit and applicable options | Read status, optional text or text result | Read status or diagnostic | Filesystem |
| `copy_working_tree_overlay` | Root, destination worktree, paths and delete-missing flag | Changed paths in input order | Overlay diagnostic | Filesystem |
| `write_atomic_private`, `create_private_dir_atomic`, `assert_safe_private_dir` | Target paths, modes or ownership policy, and write data as applicable | Success or checked absolute path | Filesystem diagnostic | Filesystem |
| `set_unix_mode`, `open_options_mode`, `open_options_nofollow`, `remove_symlink_cross_platform` | Path or open options and optional mode | Updated options or OS result | OS error | Filesystem |
| `resolve_pdd_state_base`, `resolve_absolute`, `expand_home`, `is_path_at_or_inside` | Environment or path inputs | Path or containment decision | Home-expansion diagnostic | Filesystem or OS environment |
| `short_hash`, `read_json_object_quiet`, `current_uid`, `unlink_quiet` | Text, path, or no input for uid | Digest prefix, optional object, uid, or no value | — | Filesystem, SHA-256 or effective uid |

## Dependencies

- [Repository path rules](infra-path.prompt.md)
- [SHA-256 digest](infra-glob-regex.prompt.md#sha256_hex)

</details>

## Reading a prompt header and saving state

Maya reads the first `4096` bytes of `src/main.rs`. The repository read checks that the path leads through real directories to a regular file. She then saves her state under a private directory. The state file becomes visible through a rename after the temporary file is written. **Bound the read by bytes and use a same-directory rename for atomic replacement.**

## Reading and mirroring files

**Repository reads accept canonical relative paths and reject observed symlinks.** Walk existing parents as directories and require the final path to be a regular file. On Unix open the leaf with no-follow and nonblocking flags and compare opened device and inode with those observed before opening. Full reads check the size and detect growth beyond the limit. Truncated reads return up to the limit. Safe text wrappers reject NUL bytes and decode malformed UTF-8 lossily. Direct bounded text reads require a regular file, use nonblocking open and optional no-follow on Unix, and reject malformed UTF-8.

Overlay paths use canonical relative spelling. Resolve both roots and reject links and paths that escape the roots or use non-directory parents. Copy regular file bytes into each destination regular file, creating safe parent directories as needed and applying source mode on Unix. Delete a destination regular file for an absent source only when requested. Return the paths copied or deleted in input order. A failure can follow earlier successful changes.

## Creating and locating state

**Atomic writes use a new sibling temporary file and rename it over the target.** Create missing parents with the requested directory mode and apply the requested file mode on Unix. A separate private-directory operation creates directories with Unix mode `0700`, with optional recursion. The checked private-directory operation normalizes the target to an absolute path, optionally rejects ancestor symlinks owned by anyone except root or the expected UID, checks that an existing or newly created target is an owned real directory, and tries to enforce `0700`. The default owner is the effective UID, or `0` on non-Unix.

Use a trimmed nonblank `PDD_STATE_DIR` as given, otherwise `XDG_STATE_HOME/pdd`, otherwise `.local/state/pdd` under trimmed `HOME`, the platform home or `.`. Home expansion applies to `~`, `~/` and `~\` and uses a supplied nonempty home. If home is optional it can use the platform default and leave unresolved input unchanged. Absolute resolution removes current and parent components lexically, starting relative paths at the working directory or `.`. Containment accepts a lexical match first, otherwise compares canonicalized paths when both resolve.

The open and mode helpers apply Unix flags where supported. The cross-platform unlink helper removes a symlink, accounting for Windows directory links. Quiet unlink discards file removal errors and quiet JSON read returns only a parsed object. A short hash is the first `20` lowercase hexadecimal characters of SHA-256 of the UTF-8 input.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| Invalid repository path or missing entry | `Missing` | Returns no bytes. |
| Link or observed leaf identity changes | `Symlink` | Refuses the read. |
| Wrong file or parent type | `NonFile` | Refuses the read. |
| Full read exceeds its limit | `TooLarge` | Returns no bytes. |
| Other repository read error | `IoError` with single-line text capped at `200` characters | Returns no bytes. |
| Unsafe overlay or private directory | Diagnostic naming the rejected path or I/O failure | Stops the operation. |
| Atomic write fails | Path-specific diagnostic | Attempts to remove the temporary file. |
| Required home is absent during expansion | Home-required diagnostic | Returns no expanded path. |

## Local file checks

1. In a temporary directory, bound a regular file read, then point a symlink at the file and confirm the read is refused.
2. Create and replace state in a temporary directory. Check the final content and Unix file mode, and confirm an unsafe private-directory target is refused.
