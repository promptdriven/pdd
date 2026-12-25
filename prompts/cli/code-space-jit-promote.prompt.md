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
| `plan_code_promotion_target` | `{ state, path, prompt_path, prompt_diff?, fresh?: bool, boundary, needs_package?: bool, approved?: bool, retry?: bool }` | `{ strategy, path, header, diff, workspace, directory, boundary, action, interpreter_calls?, install }` | — | — |
| `admit_promoted_code` | `{ revision, stories: int, passed: int, parity: bool, changed?, new_files: text[], existing_files: text[], accepted?: bool }` | `{ action, state?, written, saved, receipt, cleanup, failed_revision?, reason? }` | — | — |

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

Use the shared #4246 tracker. Accept only qualifying local runs for the selected unit. The local counter in `pdd` remembers distinct qualifying run IDs per unchanged revision across invocations. The revision identifies the exact prompt, contracts and build inputs. From the supplied qualifying history `runs`, report `count` for this revision alone. Missing history means `0`. Replays, excluded modes and verification retries add nothing. An edit starts a new count and resets the quiet clock.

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

**Hundreds of agents requesting the same content on one machine share one build with zero duplicates.** Key the content-addressed cache by `(prompt_hash, contract_hashes, inputs_hash)`. Include all target inputs and verification context in that identity. Hold a single-flight lock per `(machine, hash)` through verification. Followers `join` the in-flight result. Recheck proof and workspace identity before use. A verified local `hit` means `reuse` in under `5 ms` with `0` AI calls. CI and swarm agents consume cache by default.

Git shares code, never authority. Respect workspace command trust before running pulled code. A teammate without local proof uses `verify-local` on matching committed code with `story_runs` of `1` and `ai_calls` of `0`. The receipt policy is `after-pass`. Only a successful local Story suite mints that teammate's receipt. Later runs reuse it. Never auto-write `.pdd/records/` or accept team evidence as execution permission.

## Building away from live files

### `plan_code_promotion_target`

The developer gets a build plan for the project’s own repo-relative target path. **Verify in a throwaway `live-copy` under `~/.local/state/pdd/jit-work/` outside Git, including uncommitted and untracked project inputs.**

Use the live workspace even before the first commit. Never build from HEAD, a Git worktree or a shared stash. Never create `.pdd/jit-builds/` or force a `src/` directory. Return the supplied natural `path` and execution `boundary` unchanged. Report `workspace` as `live-copy` and `directory` as the temporary root above.

- For existing code choose `incremental`. Give the agent the existing code and the exact `prompt_diff` unchanged as `diff`. Edit only the changed behavior. Preserve layout, imports and helpers.
- Choose `fresh` with `diff` of `null` only for `prompt-only` or explicit `--fresh`. Fresh generation gives no permission to overwrite existing files.
- Produce ordinary readable, buildable source for Python, JS/TS, Rust, Go, Java, C#, C++, Swift and Kotlin. Set `header` to `// Prompt: prompts/<name>.prompt.md` using the actual prompt path and put it in the first 4 KiB. Python uses `# Prompt: prompts/<name>.prompt.md`.
- Wire `door` to `pdd.door.v2` (#4256 for JavaScript), or use `cli`, `http` or `mcp`. Separate `build` once per proof from `start` on the built artifact.
- A needed new package without explicit approval means `ask` before installation. Otherwise `verify`. Set `install` to `true` only for a needed, approved package.
- Run all Stories and #4271 strict `--target both` parity inside the copy. Reuse the same Prompt Space answers for retries of the same inputs, with `interpreter_calls` of `0` and no repeat billing.

## What reaches the repository

### `admit_promoted_code`

The developer receives verified new files and a private patch for existing ones. **Every Story and strict parity must pass before any file can land.**

Always delete the temporary copy (`cleanup` is `true`). On any stop, `written` and `saved` are empty lists and the receipt is `none`. Leave the entire repository untouched.

1. A `prompt` edit during generation means immediate `cancel` and state `conflict`. Discard obsolete work without waiting for checks.
2. Missing or incomplete proof, zero Stories or a passed count different from the total means `failed` with reason `stories`. A strict mismatch means `failed` with reason `parity`. Set `failed_revision` to the supplied revision. Remember it and the reason outside Git across restarts. Never automatically retry that broken revision.
3. After 100% success compare the live prompt, `contracts`, each `target` and every `helper` with the starting snapshot. Include previously absent paths. Any change means action and state `conflict`. Fence the whole write against races. Repeat the check at acceptance against the expected post-publication workspace.
4. Write `new_files` straight to their natural paths in order. For any `existing_files`, including `pdd.json`, return `review` and keep those paths in `saved` order as a verified patch under `~/.local/state/pdd/`. The local `candidate` receipt covers only the verified copy. It cannot authorize the partly updated live tree.
5. With no pending edits or with explicit acceptance of that exact patch, return `publish` and an empty saved list. Report `written` for the full change in new then accepted existing order. Never rewrite new files at acceptance. Record a `local` execution receipt under `~/.local/state/pdd/` only for the matching verified live content.
