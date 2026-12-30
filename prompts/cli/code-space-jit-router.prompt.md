# Code-Space JIT session router

Chooses where each CLI turn runs and tells the person which engine actually ran it.

A warm session should work without a network connection. A change on disk can make yesterday's proof unsafe, and replaying a lost database reply can charge someone twice.

**In short**
- Every interactive turn and Story check uses the same workspace tracker.
- Across `4` execution boundaries, a fully ready session makes `0` AI calls.
- A blocked turn explains why it stopped. An uncertain write is never replayed.

![Inputs, outputs and dependencies of cli/code-space-jit-router](../../.pdd/cards/cli/code-space-jit-router.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `route_session_turn` | `{ surface, state, boundary?, trust?, ci?, dev?, failed?, interpret_only?, no_jit?, interpreter_only?, allow_secret?, all_ready?, world_revision? }` | `{ route, reason, fast_path, ai_calls, build_eligible, reverse_sync, proof_valid, prompt_proven, visible_env, expected_world_revision, exit_code }` | — | — |
| `advance_session_turn` | `{ route, world, world_revision, expected_world_revision, outcome, side_effect_started?, next_world? }` | `{ accepted, world, world_revision, retry_allowed, fallback_allowed, error_code }` | `uncertain-effect`, `revision-mismatch`, `execution-unknown` | — |
| `plan_build` | `{ state, qualifies: bool, agents: int, explicit?, failed_before?, verified?, existing? }` | `{ builds, duplicate_builds, action, incremental, repo_changed, cache_hits, ai_calls }` | — | — |
| `summarize_session_accounting` | `{ local_turns: int, hosted_turns: int, hosted_ai_calls: int }` | `{ total_turns, ai_calls, local_ai_calls }` | — | — |

## Dependencies

- [Runtime binding](../../contracts/cli.md#runtimebinding)
- [Real-code handoff](../../contracts/cli.md#realcodehandoff)
- [Story scenario](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One board across two engines

Maya starts a turn-routed `hanoi` session across the hosted/door session bridge (#4719, #387, #386). Her first move runs locally at revision `0`. She edits the hint prompt without committing it. The Interpreter sees her board at revision `1` and gives a hint. Her next move runs locally at revision `2`. **Changing engines keeps the same session world.** (A standalone local `cli` `--shell` launches the built binary directly in a real terminal and halts with `stale-session` if its pinned inputs change on disk.)

### `route_session_turn`

**Before each turn, the dispatcher asks the unified tracker (#4246) about every required unit.**

```mermaid
flowchart TD
  A["Read current tracker decisions"] --> B{"Blocked by safety or test policy?"}
  B -- Yes --> C["Stop with a reason"]
  B -- No --> D{"Hosted execution required?"}
  D -- Yes --> E["Use Interpreter with reason"]
  D -- No --> F{"Every unit ready?"}
  F -- Yes --> G["Run locally offline"]
  F -- No --> H["Dispatch each permitted unit"]
```

Use that decision directly across `pdd .`, `pdd <PROMPT.md|STORY>` (surfaces `prompt` and `story`), `--cli --shell`, `--serve`, `--call`, `--page`, `pdd mcp` (`mcp`) and `pdd test` (`test`). No entrypoint maintains a second router, infers freshness from Git or waits for a server flag. Recheck live inputs after edits and before nested calls.

The inputs represent trusted workspace observations, never permissions supplied by a project command. Optional flags default to `false` except the pending verification result. The flags `no_jit` and `interpreter_only` correspond to the two CLI escape flags. A missing revision starts at `0`. Copy the current `world_revision` into `expected_world_revision`. Use the first applicable guard.

| Situation | Route | Reason |
|---|---|---|
| Known failed contract (`failed`) | `blocked` | `failed-contract` |
| Two-sided edit or lost baseline | `blocked` | `conflict` or `unknown` respectively |
| CI test of stale code, even with an opt-out | `blocked` | `ci-stale` |
| Unsupported surface or boundary, or missing required local binding | `blocked` | `unsupported` |
| New or changed workspace command awaiting approval | `Interpreter` with a visible approval request | `approval-required` |
| Unit marked `interpret-only` (`interpret_only`) | `Interpreter` | `interpret-only` |
| Either `--no-jit` or `--interpreter-only` | `Interpreter` | `forced` |

A prompt with no code or an interpretation marker needs no local binding. Explicit interpretation runs the prompt independently and never certifies edited code. For the remaining turns the reason is the tracker state itself.

| Tracker case | Decision |
|---|---|
| `ready` | Matching prompt and proof hashes with a passing local receipt → `local code`. |
| `prompt-only` | No implementation → `Interpreter`. |
| `stale` | Prompt or contract changed alone → `Interpreter` without using old code. |
| `unverified` | Owned code alone changed → `local code` marked `unverified` for an explicitly permitted, pinned development turn (`dev`) outside tests. Otherwise `blocked`. |
| `conflict` | Both changed → `blocked`. Preserve manual edits until resolved. |
| `declared-unowned` | Run the explicitly bound target as `local code`. Adoption requires a separate request. |
| `unknown` | Missing or deleted tracked input or unknown baseline → `blocked` with the missing evidence identified. |

An owned edit invalidates old proof immediately and queues reverse sync (#4264) once for the latest snapshot. Report `reverse_sync` as `true` for `unverified` even when execution is denied. Never use forward generation to overwrite that edit. Only local `ready` has `proof_valid` set to `true`. Only that route with every required unit locally ready (`all_ready`) has `fast_path` set to `true`. Run directly without a network round-trip. Mixed sessions retain each eligible local unit.

Report `exit_code` of `1` for blocked dispatch and `0` for permitted dispatch. A refusal executes neither engine. Local and blocked turns have `0` AI calls. For hosted work report measured calls, or `null` until known. For mixed tests show both labels against the corresponding units. Only ordinary Interpreter decisions with reason `stale` or `prompt-only` are build candidates (`build_eligible`). Both escape flags suppress all background builds.

## What may run locally

**A committed record in `.pdd/records/` never grants trust or supplies another person's local receipt.** For a clone with `pdd.json` commands, trust is `new` until the person explicitly approves this workspace once. Store approval outside Git and ask again on command changes (`changed`). Until approval, stay visibly on the Interpreter and run no workspace command, build or local verification. If hosted execution is unavailable, stop with the diagnostic. The dispatcher may omit `trust` only for an already authorized workspace (`approved`). Treat absent approval evidence on disk as `new`. A teammate with approved pulled code runs fast local Stories once with `0` AI calls to mint a receipt outside Git.

Try hides `.env` and live credentials by default, including from child processes. Give it an isolated scratch database. For the test key, `visible_env` is `[]` unless the local Try allowlist in `pdd.json` under `env` explicitly names it (`allow_secret`). Then report `["SECRET_TEST_KEY"]` for local execution. Never include values in reports or send them to the Interpreter.

When delegating a mixed Check or Try to the runtime client, pass a [RealCodeHandoff](../../contracts/cli.md#realcodehandoff) (`schema_version: "pdd.real-code-handoff.v1"`) naming the exact `commit`, canonical `worktree` folder, and only the `units` currently authorized by the unified tracker and workspace trust policy (each with its `program`, `cwd`, allowlisted `env`, `operations`, `files`, pinned SHA-256 `file_hashes`, and optional Door `setup`), together with PDD's shared Host wired as `executeReal` so the client runs local code through the single shared Host (with `setup` frames and `sql.local_query`). Admit a prompt to `RealCodeHandoff` once its own prompt-scoped local verification passes, so a mixed Story that shares state with a prompt-only module does not deadlock warming or handoff. Exclude stale, conflicting, failed-contract, interpret-only, unapproved, and non-dev unverified units. Omit `realCode` and `executeReal` entirely under `--no-jit`, `--interpreter-only`, `--target both`, `--mock`, explicit local-proof options (`--sandbox`, `--real`, `--command-manifest`, `--allow-live-writes`, `--dangerously-skip-permissions`, `--agent-sandbox`), or missing workspace approval so the client fails closed to the hosted Interpreter.

A local Door that declares an `invokes` target pointing to an existing prompt without code is not blocked with `missing-binding` (while missing prompt paths and non-Door bindings still block). When a mixed Story runs and a hosted reply omits state revision evidence completely (with no uncertain side effect), or when local code invokes a declared prompt-only callee, fall back to running that Story wholly on the Interpreter (forwarding `RealCodeHandoff` and `executeReal`) instead of failing with `revision-mismatch` or `missing-binding`. Explicit stale or contradictory hosted revisions still fail with `revision-mismatch`, and uncertain writes still halt with `uncertain-effect`.

Use the same executor for all four v1 boundaries. Separate one `build` per proof hash from direct warm `start`.

- `cli` starts the built artifact afresh in a scratch directory with a real terminal for shell use and pipes for Stories. Preserve arguments, stdin, stdout, stderr and exit status.
- `http` keeps one ready-probed server per session with optional `state.load` and `state.dump`. Restart between Stories and on code changes.
- `mcp` uses one JSON-RPC process per session.
- `door` uses persistent `pdd.door.v2` NDJSON with integer request IDs, nested invocation and transactional ports. Ignore host stderr as protocol input. JavaScript (#4256), Python and native modules share this executor. The `--page` surface does not authorize a `page` boundary.

## What a passing test means

**Every executed test prints `local code` or `Interpreter` for each unit that ran.** On refusal print `blocked` and the reason without claiming execution. Dispatch itself always returns `prompt_proven` as `false`. Only a passing independent Interpreter check can prove a prompt. For strict `--target both` (#4271), compare separate hosted and local runs from identical starting worlds. Never substitute one for the other, queue generation during parity or pass when either required side is unavailable.

### `advance_session_turn`

**A local or hosted reply may publish a transition only against its exact starting revision.** The hosted runtime (#4719) and client (#387 and #386) carry the same authoritative world through pure calls and transactional database writes. Stage nested port changes including parameterized `sql.execute` together until success. Use these outcomes in order.

- Unknown reply after an effect started (`side_effect_started` is `true`) → `uncertain-effect`. Halt for reconciliation even if the revision changed. Never assume the external effect rolled back.
- Expected and current revisions differ → `revision-mismatch`. Discard pending changes.
- Other `unknown` reply → `execution-unknown`.

Each rejection returns `accepted` as `false` with the current world and revision unchanged. Both `retry_allowed` and `fallback_allowed` are always `false`. For a known result return `accepted` as `true` and `error_code` as `null`. A `domain_error` rolls back without advancing. A `returned` result commits once and increments the revision by `1`, even for a pure call. Use `next_world` when present and non-null, otherwise retain the world.

### `plan_build`

**The shared builder (#4248) handles all requests for one machine and revision with a single build.** Pass only authorized eligible candidates to automatic generation. Interpretation-only, opt-out, parity and offline runs never enqueue work. CI and automated agents consume the cache unless explicitly opted in.

For a group of `agents` on the same revision, a `ready` hit means `reuse`. States other than `stale` and `prompt-only` then give `blocked`. A remembered failure (`failed_before`) gives `cached-failure`. Below the local frequency threshold (`qualifies` is `false`), return `wait` unless `pdd jit compile` was explicitly requested. These actions produce `0` builds and `0` AI calls.

Otherwise start `1` build immediately. A stale rebuild is `incremental` and uses the exact prompt diff against existing code. Verify all Stories and strict parity in a temporary copy of live files outside Git. With verification pending (`verified` omitted), report `compile`. Failure (`false`) means `discard` the copy and remember the failure. Recheck concurrent edits before publishing and stop on conflict. On success (`true`), evaluate each destination separately.

- Existing file (`existing`), including `pdd.json`, or stale update → `save-diff` outside Git until explicit acceptance.
- New file → `publish-new` directly into its natural project folder. Never create `.pdd/jit-builds/`.

Only `publish-new` changes the repository (`repo_changed`). Only a started stale build is incremental. Report `0` duplicate builds. Count one cache hit per agent on reuse or successful verification, otherwise `0`. A saved diff cannot make the old working copy ready. Generation AI usage is `null` until measured.

### `summarize_session_accounting`

**Count actual calls separately from provider token caching.** Add completed local and hosted turns for `total_turns`. Local turns contribute `0` to `local_ai_calls`. The session's `ai_calls` equals measured `hosted_ai_calls`. For example, `10` warm moves and no hosted turns cost `0` AI calls.

## Live acceptance without mocks

**Require real processes, real tracker decisions and measured effects before claiming end-to-end acceptance.** Story decisions alone cannot prove these results.

1. Preserve the interactive `10`-turn `hanoi` shell exercise (#4243) and repeat with a compiled Rust or Go CLI. Check every surface above. Observe zero early builds, immediate explicit compile on a separate cold revision, then one automatic build at threshold. Inspect temporary verification, natural new paths and pending existing-file diffs. Accept changes and disconnect the network for warm turns. Check test labels and both hosted overrides online.
2. Edit the prompt without committing, observe stale hosted turns, trigger incremental verification and accept the saved diff to regain `ready`. Break a build and repeat the revision to verify cleanup, unchanged repository and failure memory. Edit owned code alone and observe invalidation, reverse sync and the development warning. Then edit both sides and compare manual bytes after refusal.
3. Pass `pdd door check` with JavaScript, Python and native modules emitting stderr. Verify committed and rolled-back database rows. Exercise an `interpret-only` prompt. Plant `SECRET_TEST_KEY=do-not-leak` in `.env` and test absence before allowlisting and visibility after it.
4. Clone with committed records and a command. Confirm zero local starts before approval and after changing the command until reapproved. Measure the second user's one local Story pass. Race `10` opted-in agents on one hot revision under the single-flight lock. Require one build, `0` duplicates, all `10` sharing the result and cache hits under `5 ms`.
5. In a live mixed session exercise a pure local call, hosted stale prompt, local database write and hosted prompt-only read. Verify revision continuity and exactly one visible row. Lose a reply after a write starts and confirm no replay or engine switch. Exercise CI stale refusal and independent parity evidence.
