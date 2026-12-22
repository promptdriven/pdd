---
kind: native-only
reason: Runs local Git subprocesses and reads real directories and ignore files.
---

# Git worktree queries and workspace file listing

Reads repository roots, refs and files using local Git, with a filesystem walk for workspaces outside Git.

Callers receive a stable file list and can identify the base commit for local checks.

**In short**
- Starts with a working directory, Git arguments, or a workspace path.
- The filesystem walk reads regular .gitignore files up to 512 KiB and skips symlinks.
- Git lookup failures return an absent value or diagnostic. A workspace walk skips entries it cannot read.

![Inputs, outputs and dependencies of cli/infra-git](../../.pdd/cards/cli/infra-git.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Function | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `git_exec` | Working directory and arguments | Status, output and spawn error | — | Git subprocess |
| `git_root`, `git_context` | Working directory | Optional root or root and common Git directory | — | Git subprocess, filesystem |
| `git_files`, `walk_workspace_files` | Root path | Sorted repository-relative files | Listing diagnostic | Git subprocess or filesystem |
| `git_workspace_files` | Root path | Workspace files and sparse exclusions | Listing diagnostic | Git subprocess, filesystem |
| `resolve_default_base_ref`, `resolve_commit`, `merge_base` | Working directory and applicable refs | Optional ref or commit | — | Git subprocess |
| `git_show` | Root and Git object specifier | Git output text | Git stderr | Git subprocess |
| `split_null_tokens` | NUL-delimited text | Ordered strings | — | — |

## Dependencies

- [Glob matching](infra-glob-regex.prompt.md)

</details>

## Finding files from a subdirectory

Sam runs a local check from `docs/` within a worktree. Git returns the top-level directory and the shared Git directory. The file list includes tracked files and unignored untracked files. The default base resolves to `origin/main` when the remote HEAD is unavailable. **These queries use the local repository and available refs.**

Run Git with the supplied arguments, null stdin, captured output, and `LC_ALL=C` and `LANGUAGE=C`. Preserve leading global Git options (`--literal-pathspecs`, `-c <key>=<value>`, and `--attr-source=<ref>`) before the injected safety overrides (`-c core.hooksPath=/dev/null -c core.fsmonitor=false`) and the verb. Text output replaces malformed UTF-8 lossily. Success requires exit code `0` and no spawn error. Root and common-directory queries trim nonempty results and canonicalize when possible. Relative common directories are joined to the query working directory. List files with `git ls-files -z -co --exclude-standard`, discard empty entries, deduplicate and sort. The general NUL splitter retains internal empty fields and removes a single trailing empty field.

Try `origin/HEAD`, `origin/main`, `origin/master`, `main` and `master` in order for the default base, requiring a nonempty verified commit. Resolve a supplied ref to a commit, and trim the nonempty merge-base output for a pair of refs. `git_show` returns its stdout as captured, or stderr on failure.

## Listing the selected worktree

**Workspace discovery omits a tracked path only when Git marks it `skip-worktree` and the working-tree path is absent.** Return those sparse exclusions separately from the sorted, unique workspace files. Include materialized files even if their skip flag remains set. Include unignored untracked files and tracked paths missing from disk without the flag, including paths deleted by worktree edits. Preserve spaces and newlines in paths by reading NUL-delimited Git records. Accept both ordinary and sparse indexes and use each linked worktree's own index. Index-wide callers can still list all tracked files with `git_files`.

## Listing a workspace from disk

**The fallback walks real directories and returns sorted, unique paths to regular files.** Always skip directories named `.git`, `node_modules`, `build`, `dist`, `__pycache__`, `.pytest_cache`, `.venv`, `venv` or `target`. Keep reachable regular `.gitignore` files in the output. Skip links, special files, invalid UTF-8 names and unreadable entries.

Read each real, valid UTF-8 `.gitignore` of up to `512 KiB`. Strip CR line endings and unescaped trailing whitespace, discard blank lines and comments, accept escaped leading comment and negation characters, and use `!` for negation and trailing slash for directory-only matching. A leading slash or internal slash anchors a pattern to its ignore file’s directory. A slashless pattern can match at that directory or below it. Inherit parent rules, apply later matches last, and skip entirely any directory whose final rule ignores it.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| Git cannot launch | A spawn diagnostic, no status code and empty output | Returns the captured failure. |
| A root, ref, or merge base is missing | No value | Continues to the next candidate when resolving the default ref. |
| Git cannot list workspace files | `pdd could not list the Git files of this repository.` | Returns the diagnostic. |
| Filesystem root cannot be canonicalized | OS diagnostic | Ends the walk. |

## Local checks

1. List files in a temporary Git worktree with tracked, ignored and untracked files and check the sorted output.
2. List a non-Git workspace containing a nested ignore file and a symlink. Expect the ignore rules to apply and the symlink to be omitted.
3. List the files in a sparse checkout with a deleted selected file, an excluded tracked file and an untracked file. Expect the selected deletion and untracked file to stay visible, and expect the excluded file in the sparse exclusions.
