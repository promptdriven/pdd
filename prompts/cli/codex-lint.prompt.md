# Codex readability and quality lint

Run offline deterministic project lint alongside read-only Codex readability, semantic Story-vs-Prompt alignment, and optional issue-coverage checks on selected `.prompt.md` and `user_stories/*.md` files. Emit per-file `PASS`/`FAIL` verdicts, optional `Issue coverage` verdicts, and a summary line (or `schema_version: "pdd.codex-lint.v1"` JSON with `--json`), while re-exporting `runAdaptiveAiLint` from `src/cli/ai-lint.mjs` (read-only providers: `codex`, `claude`, `gemini`).

## Dependencies

- [Repo hygiene and extensible project lint](repo-hygiene-lint.prompt.md): `lintRepoProject`, `stripPromptMetadata`.
- [Story quality lint](story-lint.prompt.md): `isLintableStoryPath`.
- [Agent adapters](agent-adapters.prompt.md): `runStepAgentProcess`.
- [Secret redaction](secret-redaction.prompt.md): `knownSecretValues`, `redactSecrets`.
- [PDD to Runtime seam](runtime-seam.prompt.md): `causeText`, `gitFiles`, `isSecretPath`, `workspace`.

## Domain decisions

### Selection and workspace safety

- **Repo & read safety:** require Git root (`git rev-parse --show-toplevel`, 10s timeout, else exit `2`). Enforce `workspace.policy({ root: realRoot })`, `workspace.allows(policy, path)`, non-secret (`isSecretPath` false), and no-symlink reads (`lstatSync` per component, `openSync(..., O_NOFOLLOW)`, `fstatSync` `dev`/`ino` parity, bounded size).
- **Scenario discovery:** always scan `tests/*.json`, `test/*.json`, `__tests__/*.json` (excluding fixtures) whether `words` is empty or set, building `promptsByStory` and `scenariosByStory` via `entry_path`, `entry_paths`, `steps[].entry_path`, `context`, and omitted Short JSON `story_path` via unique Story stem pairing.
- **Target selection:** without `words`, pick all non-fixture Git-visible `.prompt.md` and `isLintableStoryPath` files. With `words`, accept repo/`cwd`-relative prompt/Story files, dirs, and Story names (expanding Stories to scenario-referenced prompts); refuse unmatched words on `stderr` with exit `2` before Codex.

### Batching and Story-vs-Prompt alignment

- `groupCodexLintBatches` (default `maxPerBatch = 6`) returns `{ entries, pairs }[]` (`pairs`: `{ story, prompts }`):
  - Keep every Story together with its selected scenario-referenced `.prompt.md` files in one batch, even if `1 + prompts.length` exceeds `maxPerBatch`.
  - When Stories in different batches share a `.prompt.md`, grade it once in its first batch and attach `contextOnly: true` in later batches for full checking without duplicate/overwritten verdicts.
  - Pack standalone prompts cleanly up to `maxPerBatch`.
- **Prompt builder (`buildCodexLintPrompt`):** keep single-argument `buildCodexLintPrompt(files)` backwards-compatible with `{ secrets, pairs, issueContext, scenarios, otherFilesOutline }`.
- **Story-vs-Prompt pairs:** when `pairs` is non-empty, include `=== STORY-PROMPT PAIRS ===` and label `contextOnly: true` files so Codex omits verdicts for them.
- **Alignment rule:** verify every Story acceptance criterion and `## Rules to check` invariant against the paired prompt's rules and `## Domain decisions`, flagging missing rules, conflicting defaults/errors, or silent scope drift (`rule: "story-prompt-mismatch"`).

### Optional issue-coverage check (`--issue`)

| `--issue` value | Source & safety check | Error exit |
|---|---|---|
| Positive integer (`/^[1-9]\d*$/`) | `ports.readIssue` if injected, else `execFileSync('gh', ['issue', 'view', N, '--json', 'number,title,body'], { cwd: realRoot, env, timeout: 15_000 })` (parent `env` for `gh`; child Codex env scrubbed) | Exit `1` if unreadable or empty |
| Zero, leading-zero, signed digits, or leading `-` | Refused immediately before external calls or file lookup (prefix literal leading-dash filenames with `./`) | Exit `2` |
| Local file path | `cwd`/repo-relative regular non-symlink UTF-8 file inside repo (`workspace.allows`, non-secret, no NUL bytes, max 128 KiB, component `lstatSync` + `O_NOFOLLOW` + `fstatSync` `dev`/`ino` parity) | Exit `2` if escaping, disallowed, symlinked, secret, binary, oversized, unreadable, or empty |

- **Untrusted context:** redact secrets from issue text (max 16,000 chars) and bounded matching scenario summaries (`scenarios`, prioritizing active batch Stories and parsing compact JSON before redaction); pass both plus multi-batch `otherFilesOutline` strictly as untrusted data.
- **Schema & fail-closed:** extend Codex JSON schema only when `issueContext` is set with `issue_coverage: { status: "pass" | "fail", summary, missed: [{ requirement, rule: "issue-requirement-missed", message }] }`. Exit `1` if omitted, `missed` is missing/non-array/malformed/non-empty, `status` is invalid or `"fail"`, or zero files are selected.

### Evaluation, sandboxing, and output

```mermaid
flowchart TD
  A["Select targets and scenarios"] --> B["Resolve optional issue"]
  B --> C["Run offline lint"]
  C --> D["Strip metadata, redact, batch"]
  D --> E["Run read-only Codex under deadline"]
  E --> F["Redact and emit verdicts"]
```

- **Offline lint first:** run `lintRepoProject` on selected scope. Deterministic `errors` fail their owning file immediately; advisory `warnings` stay visible without failing passing files.
- **Prompt prep & grading:** strip `Runtime interface` blocks (`stripPromptMetadata`) and redact `knownSecretValues(env)` (`redactSecrets`) before building the prompt. Grade human prose, domain clarity, scannability, diagrams/tables where needed, Story-vs-Prompt alignment, and optional issue coverage without leaking secrets.
- **Story inspection:** inspect the entire Story including fenced code blocks; fail pasted implementation code or internal plumbing (move implementation to owning `.prompt.md` and large fixtures to `tests/` or `fixtures/`), while allowing exact values or short examples defining visible user output.
- **Deadline:** clamp `timeoutMinutes` to `[0.1, 120]` under one shared deadline across batches (at least `1000` ms or remaining time per batch), stopping with a timeout diagnostic and exit `1` on expiry.
- **Env scrub:** remove credentials (`GH_*`, `GITHUB_*`, `PDD_*TOKEN*`, `NPM_TOKEN`, `AWS_SECRET_ACCESS_KEY`, `AWS_SESSION_TOKEN`, `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`) and session markers (`CODEX_THREAD_ID`, `CODEX_SANDBOX*`, `CLAUDECODE`, `CLAUDE_CODE_*`, `CLAUDE_PID`, `HERDR_*`, `PDD_AGENT_SESSION`, `PDD_AUTOPILOT_CONTEXT`) from child env.
- **Read-only Codex call:** invoke via `runStepAgentProcess` (`codex exec --sandbox read-only --skip-git-repo-check --ephemeral --color never --ignore-rules -c 'approval_policy="never"' -c 'web_search="disabled"' -c 'mcp_servers={}' --output-last-message <resolved-tmp> -- -`, step `review`).
- **Offline test ports:** accept injected `ports.runAgentProcess` and `ports.readIssue` for offline tests.
- **Verdict filtering & redaction:** ignore `contextOnly: true` verdict rows; redact all summaries, issue messages, `issue_coverage` fields, warnings, and diagnostics via `redactSecrets` before writing `stdout` or `stderr`.
- **Per-file & issue output:** print `PASS <path> — <summary>` or `FAIL <path> — <summary>` with indented `<path>:<line> [<rule>] <message>`. With `issue`, print `Issue coverage (<ref>): PASS|FAIL — <summary>` with `  [issue-requirement-missed] <requirement>: <message>` and include `issue_coverage` in `pdd.codex-lint.v1` JSON (omit when absent).
- **Summary & exit:** print `Lint (Codex): PASS|FAIL (<passed>/<total> files passed…)`; return exit `0` when all pass, exit `1` when any file or issue coverage fails or Codex cannot run.

## Operations

Module: `src/codex-lint.mjs` (re-exporting `runAdaptiveAiLint` from `src/cli/ai-lint.mjs`).

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `runCodexLint`, `runAiLint` | `{ cwd, words, issue, timeoutMinutes, json, env }`, `ports` | Exit `0`/`1`/`2` | `lintRepoProject`, `stripPromptMetadata`, `isLintableStoryPath`, `runStepAgentProcess`, `knownSecretValues`, `redactSecrets`, `causeText`, `gitFiles`, `isSecretPath`, `workspace` | Exit `1` or `2` |
| `buildCodexLintPrompt`, `buildAiLintPrompt` | `files`, `options` | Prompt string | `redactSecrets` | None |
| `groupCodexLintBatches`, `groupAiLintBatches` | `targetEntries`, `promptsByStory`, `maxPerBatch` | `{ entries, pairs }[]` | None | None |
| `runAdaptiveAiLint` | Re-export (`src/cli/ai-lint.mjs`) | Exit + output | None | Exit `1` or `2` |
