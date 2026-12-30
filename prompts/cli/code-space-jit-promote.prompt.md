# Code Space JIT promotion

PDD turns frequently used prompts into ordinary project code and saves changes to existing files for review.

Exploring a draft should cost no generation budget. A background build must never erase a developer's work or let unverified code run as verified.

**In short**
- A qualifying run can start a background build. `pdd jit compile` requests one immediately.
- First builds and rebuilds wait for 3 distinct runs and 30 quiet seconds by default.
- Failed checks leave the repository untouched. Concurrent edits stop publication.

![Inputs, outputs and dependencies of cli/code-space-jit-promote](../../.pdd/cards/cli/code-space-jit-promote.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `evaluate_compile_hint` | `{ state, revision, runs?: {revision, id}[], quiet_seconds: int, compile_hints?: {revision, count}, explicit?: bool, mode?, auto_generate?: bool, actor?, opt_in?: bool, failed_revision?, cap_reached?: bool, cache?, agents?: int, model?, effort? }` | `{ action, count, advisory, builds, model, effort, ai_calls?, story_runs?, receipt? }` | — | — |
| `plan_code_promotion_target` | `{ state, path, prompt_path, prompt_diff?, fresh?: bool, boundary, needs_package?: bool, approved?: bool, retry?: bool, project_languages?: text[], candidate_language?: text, shared_file?: bool, tool_path?: text, tool_root_markers?: text[] }` | `{ strategy, path, header, diff, workspace, directory, boundary, read_scope, config_key, action, reason?, interpreter_calls?, install, tool_allowed? }` | — | — |
| `admit_promoted_code` | `{ revision, stories: int, passed: int, parity: bool, changed?, new_files: text[], existing_files: text[], accepted?: bool, foreign_owner?: bool, transitive_stories?: int, transitive_passed?: int, unrelated_stories?: int }` | `{ action, state?, written, saved, receipt, cleanup, failed_revision?, reason? }` | — | — |

</details>

## A calculator in a working tree

Mira runs her calculator three times. Her last edit was 30 seconds ago. PDD builds in a private copy that includes her uncommitted helper changes. Every Story passes and both versions agree. **Mira gets the new `math/add.ts` directly and reviews a saved patch for her existing `pdd.json`.**

## When to spend a build

### `evaluate_compile_hint`

A developer can keep using Prompt Space while PDD decides whether to build. **The same local frequency and quiet limits apply to `prompt-only` and `stale`.**

```mermaid
flowchart TD
  A["Workspace change"] --> B{"Code alone changed?"}
  B -- Yes --> R["Queue reverse sync"]
  B -- No --> C{"Forward build allowed?"}
  C -- No --> S["Skip generation"]
  C -- Yes --> D{"Work available?"}
  D -- Yes --> H["Share or verify locally"]
  D -- No --> E{"Requested or frequent and quiet?"}
  E -- No --> W["Wait"]
  E -- Yes --> G["Build once"]
```

Use the shared #4246 tracker. Accept only qualifying local runs for the selected unit. The local counter in `pdd` remembers distinct qualifying run IDs per unchanged revision across invocations and across completed commands inside a long-lived `pdd <STORY|PROMPT.md> --shell` session (and interactive CLI door shells). Inside an interactive shell session, credit each distinct, successful (`exit_code` `0`), settled user command once for the prompt owners and exact effective revisions it actually executed, keyed by its settled command or action identity so two real commands with identical arguments each count once while duplicate receipt deliveries and server replays are excluded. Record each qualifying shell command observation immediately on command completion so `pdd jit status` reflects live progress while the shell stays open, and once both the `3`-run and `30`-quiet-second thresholds are met under active approval, opt-out, spend-cap, and failure-suppression rules, start at most one asynchronous background build without replaying a command or altering live session state. Exclude session setup, polling, failed, refused, non-zero, or unresolved calls, and replays; give no extra credit on shell exit or setup-only `--cli` launcher runs. The revision identifies the exact prompt, contracts and build inputs. From the supplied qualifying history `runs`, report `count` for this revision alone. Missing history means `0`. Replays, excluded modes and verification retries add nothing. An edit starts a new count and resets the quiet clock, and a mid-command edit never credits the new revision with an execution from the prior revision.

Use optional #4720 server `compile_hints` as cross-user evidence. Report a matching revision's count as `advisory`, otherwise `0`. Never wait for hints or add them to local runs. With two local runs even a hundred remote runs cannot start a build.

Take the first applicable decision. For these decisions, the host supplies the tracker state, run mode and cache status. Optional switches default to false except automatic generation, which defaults on for interactive use.

| Situation | Decision |
|---|---|
| Only owned code changed (`unverified`) | Invalidate old proof and immediately queue #4264 `reverse-sync`. Never overwrite forward. Offline work stays pending within current grants. |
| Explicit `offline`, `--no-jit`, `--interpreter-only`, an `interpret-only` prompt or a `parity` run | `skip` background work. |
| Matching local proof (`ready`) | `reuse` with `ai_calls` of `0`. |
| Both sides changed (`conflict`), declared unowned code, or missing, deleted or unknown baseline | `skip`. Preserve the tracker's diagnostic or binding. Never adopt implicitly. |
| Eligible first build or stale rebuild with a verified `hit`, trusted `committed` code or a `building` entry | Share as described below. Never run stale code. |
| Spend cap reached, including reserved spend | `skip` even on explicit requests. |
| Explicit `pdd jit compile` | `build` immediately without either wait. |
| Persistent `jit.auto_generate = false`, matching `failed_revision`, or `ci` or `swarm` without explicit `opt_in` | `skip` automatic generation. |
| Fewer than `3` distinct runs or fewer than `30` seconds since the last edit | `wait`. |
| Both limits reached or exceeded | `build`. |

Report `builds` of `1` for `build`, otherwise `0`. Carry #4285 `--model` and `--effort` pins unchanged through generation and retries. Return `null` for each absent pin.

## Sharing one build

**Hundreds of agents requesting the same content on one machine share one build with zero duplicates.** Key the content-addressed cache by `(prompt_hash, contract_hashes, inputs_hash)` including full Story and scenario content hashes, copied source and config inputs, `pdd.json`, toolchain, and verification context. Hold a single-flight lock per `(machine, hash)` through verification. Followers `join` the in-flight result (sharing both verified candidates and in-flight failures without duplicate builds). Recheck proof, exact Story hashes, workspace inputs, context-bearing receipt digest (migrating contextless receipts through local verification), package approval for any candidate requiring packages, and workspace identity before use — never emit a local execution receipt for a second checkout without running its Story suite locally. A verified local `hit` in the same workspace means `reuse` in under `5 ms` with `0` AI calls. CI and swarm agents consume cache by default.

Git shares code, never authority. Require explicit workspace command approval (`--trust-workspace`) before running any pulled or generated build or start command, including for unbound prompts and interactive background runs. A teammate without local proof uses `verify-local` on matching committed code with `story_runs` of `1` and `ai_calls` of `0`. The receipt policy is `after-pass`. Only a successful local Story suite mints that teammate's receipt. Later runs reuse it. Never auto-write `.pdd/records/` or accept team evidence as execution permission.

## Building away from live files

### `plan_code_promotion_target`

The developer gets a build plan for the project’s own repo-relative target path. **Verify in a throwaway `live-copy` under `~/.local/state/pdd/jit-work/` outside Git, including uncommitted and untracked project inputs, and limit builder file reads to that copy.**

Use the live workspace even before the first commit. Never build from HEAD, a Git worktree or a shared stash. Never create `.pdd/jit-builds/` or force a `src/` directory. Return the supplied natural `path` and execution `boundary` unchanged. Report `workspace` as `live-copy`, `directory` as `~/.local/state/pdd/jit-work/`, `read_scope` as `live-copy`, and `config_key` as the exact `prompt_path`.

- Restrict both the builder and generated build commands with workspace-scoped isolation (`read_scope` is `live-copy`): exclude secret files (`.env`, `.env.*`, `.npmrc`, `.netrc`, `.pypirc`, private keys, credentials) from the copy, pass only an explicit minimal allowlisted environment (safe `PATH`, locale, sandboxed `HOME`/`TMPDIR`, and required build vars — never ambient secrets such as `OPENAI_API_KEY` or `SSH_AUTH_SOCK`), narrow system and runtime read grants to standard runtime subdirectories (never climbing into sibling project roots or exposing live repos under `/usr/local` or `/opt/homebrew`), and deny outbound network access across all backends (Linux Landlock ABI v4+ with `FS_TRUNCATE` and network restrictions plus seccomp-BPF, falling back only to root-owned system `bwrap --unshare-net` from trusted absolute paths, or failing closed; macOS Seatbelt with `(deny network-outbound)`). Standard system installation roots (`/usr`, `/usr/local`, `/opt/homebrew`, `/opt/local`), language toolchain roots such as `/usr/local/go`, and prefixes whose only `src` sibling is an empty `src/` directory are never misclassified as user project roots, so tools in their `bin/` subdirectory (such as `/usr/local/bin/node` on systems with `/usr/local/src`) remain usable; real sibling user project roots carrying strong project markers (`.git`, `pdd.json`, `prompts`, `Cargo.toml`, `package.json`, `pyproject.toml`, `go.mod`, `pom.xml`, `build.gradle`, `CMakeLists.txt`, `.env`, `.npmrc`, `Makefile`, or a non-empty `src/` tree) and live repository directories remain strictly blocked. When `tool_path` is supplied with `tool_root_markers`, return `tool_allowed` as `true` for standard system/toolchain prefixes or an empty `src/` sibling (represented by `"src"` alone with no project markers or `src/` files) and `false` for sibling user project roots (such as `.git`, `package.json`, or non-empty `src/` files) or live repositories. Run default built-in hosted inference in an empty working directory with zero repository or host-home file reads (receiving only bounded secret-free project context over stdin with HTTPS-only egress), while offline Rust builds cryptographically verify exact locked crates.io `.crate` tarballs by SHA-256 from the canonical crates.io cache before vendoring without exposing Cargo credentials. Sandboxed generation is supported on Linux (Landlock ABI v4+ with seccomp-BPF, or root-owned system `bwrap --unshare-net` for offline builds) and macOS (Seatbelt); unsupported platforms such as Windows fail closed on generation while keeping atomic file publication and pure-Rust unified diffs portable. The same OS sandbox module (`sandbox.rs`) also provides `DenyChildProcesses` isolation for shared `DoorPool` guest execution (blocking outbound/inbound sockets, writes outside the per-case scratch directory while keeping the project worktree read-only, and child-process spawning across macOS Seatbelt `(deny process-fork)`, Linux Landlock + seccomp-BPF denying `fork`/`vfork`/non-thread `clone` with `clone3 -> ENOSYS` for in-process threads or trusted `bwrap --seccomp`, and Windows Job Object single-process limits). Bound every builder, build, verification subprocess, and flight lock wait with explicit timeouts and full process-group cleanup.
- Instruct the builder with language-neutral placeholders (`"build":["<build-program>","<argument>"]`, `"start":["<program>","<argument>"]`) and this rule: "Look at the project first. Use the language, build tool and style of the code around it, and never add a new language." Detect the project's existing `project_languages` from project manifests and source files. Enforce an explicit per-language command allowlist (rejecting unknown executables, shells, and versioned foreign interpreters such as `python3.12` or `node20`). When `project_languages` is non-empty and `candidate_language` is supplied and not in `project_languages`, refuse the build with `action` of `reject`, `reason` of `foreign-language`, and `install` of `false`.
- For existing code choose `incremental`. Give the agent the existing code and the exact `prompt_diff` unchanged as `diff`. Edit only the changed behavior. Preserve layout, imports and helpers.
- Choose `fresh` with `diff` of `null` only for `prompt-only` or explicit `--fresh`. Fresh generation gives no permission to overwrite existing files.
- Produce ordinary readable, buildable source for Python, JS/TS, Rust, Go, Java, C#, C++, Swift and Kotlin. For prompt-owned files set `header` to `// Prompt: prompts/<name>.prompt.md` using the actual `prompt_path` (`# Prompt: prompts/<name>.prompt.md` for `.py` paths) and put it in the first 4 KiB. When `shared_file` is `true` for an existing unowned shared file such as `src/lib.rs`, set `header` to `null` and do not require or add a `Prompt:` header.
- Wire `door` to `pdd.door.v2` (#4256 for JavaScript), or use `cli`, `http` or `mcp`. Show one complete `pdd.json` target entry keyed by the exact `prompt_path` (`config_key`) including `kind`, `build`, and `command` so the candidate binding and `pdd.json` always match. Enforce strict `pdd.json` diff validation: only the single target binding entry for the promoted prompt may be added or updated; reject any unrelated targets, commands, or modifications to global settings. Separate `build` once per proof (executed inside the build sandbox) from `start` on the built artifact.
- If not rejected for `foreign-language`, a needed new package without explicit approval means `action` of `ask` and `install` of `false` before installation. Otherwise `action` is `verify`, with `install` of `true` only when both `needs_package` and `approved` are `true`.
- Run every Story that reaches the selected prompt — directly or transitively through prompt links, interface calls, simulation bindings, or `pdd.json` `invokes` (including all sibling scenario files belonging to any reaching Story) — and #4271 strict `--target both` parity inside the copy. Skip unrelated Stories whose prompt graph never reaches the selected prompt so another prompt without code never blocks the build. Reuse the same Prompt Space answers for retries of the same inputs, with `interpreter_calls` of `0` and no repeat billing.

## What reaches the repository

### `admit_promoted_code`

The developer receives verified new files and a private patch for existing ones. **Every Story reaching the selected prompt — directly or transitively — and strict parity must pass before any file can land.**

Always delete the temporary copy (`cleanup` is `true`). On any stop, `written` and `saved` are empty lists and the receipt is `none`. Leave the entire repository untouched.

1. A `prompt` edit during generation means immediate `cancel` and state `conflict`. Discard obsolete work without waiting for checks.
2. An edit to a file owned by a different prompt (`foreign_owner` is `true`) means `failed` with reason `foreign-owner`. Also refuse edits to protected paths (`.git`, `.pdd`, `.env`, credentials, or paths outside the repository). Set `failed_revision` to the supplied revision.
3. Missing or incomplete proof, zero direct Stories for the selected prompt (`stories` is `0`, even when `transitive_stories` is positive), `passed` different from `stories`, or `transitive_passed` different from `transitive_stories` (with omitted `transitive_stories` and `transitive_passed` defaulting to `0`) means `failed` with reason `stories`. Ignore `unrelated_stories` (defaulting to `0`) whose prompt graph never reaches the selected prompt so an unrelated prompt without code never blocks publication. A strict mismatch means `failed` with reason `parity`. Set `failed_revision` to the supplied revision. Remember it and the reason outside Git across restarts. Never automatically retry that broken revision.
4. Snapshot baseline hashes of all copied source, manifest, config, Story, and declared inputs before generation. After 100% success compare the live prompt, `contracts`, each `target`, every copied source/config `helper`, and Stories with the starting snapshot. Include previously absent paths. Any change means action and state `conflict`. Fence the whole write with OS-atomic compare-and-exchange (`renameat2(RENAME_EXCHANGE)` on Linux, `renameatx_np(RENAME_SWAP)` on macOS, `ReplaceFileW`/`MoveFileExW` on Windows) and fd/inode-verified staged rollback so concurrent saves are never lost, publishing `verified.diff` atomically only after all drift checks pass. Repeat the check at acceptance against the expected post-publication workspace.
5. Write `new_files` straight to their natural paths in order. For any `existing_files` — including existing shared unowned files such as `src/lib.rs` (without requiring a `Prompt:` header) and `pdd.json` — return `review` and keep those paths in `saved` order as a verified patch under `~/.local/state/pdd/`. The local `candidate` receipt covers only the verified copy. It cannot authorize the partly updated live tree.
6. Bind every saved review to an immutable `review_id` digest; `pdd jit apply PROMPT --review-id ID` accepts only that exact un-superseded review and rejects any superseded or mismatched review ID. Keep durable original backups on disk until the entire multi-file transaction commits and surface any rollback error without discarding backups. With no pending edits or with explicit acceptance of that exact patch, return `publish` and an empty saved list. Report `written` for the full change in new then accepted existing order. Never rewrite new files at acceptance. Record a `local` execution receipt under `~/.local/state/pdd/` only for the matching verified live content.
