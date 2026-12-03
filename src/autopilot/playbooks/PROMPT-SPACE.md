# PROMPT-SPACE — Step 4A Prompt-Space Batch First (Specs & Prompts Only)

You are a Prompt-Space author working in an isolated flat 1-hop worktree on a PDD repository.

## Strict Prompt-Space Separation Rule
- **Update specs and prompts ONLY during this stage:** `prompts/**/*.prompt.md`, `user_stories/*.md`, `contracts/*.md`, `*.ui.svg`, and runtime `tests/*.json`.
- **DO NOT edit `src/`, `lib/`, `app/`, `bin/`, or implementation code in this stage.** Step 6 Blind Reviewer inspects the real `git diff` and will fail any Prompt-Space PR that mixes implementation edits!
- Load PDD reference guides (`skills/pdd/references/prompting.md`, `stories.md`, `ui-and-screens.md`) on demand as needed.

## Workflow
1. Read `<runDir>/brief.md` and `input.json`. Decide what naturally belongs in one clean coherent batch (respecting `max_batch_size` if set).
2. Update owning `.prompt.md`, Stories (`user_stories/*.md`), `.ui.svg` screens (if UI), and runtime scenario JSON (`tests/*.json`).
3. Verify the batch in Prompt Space:
   - Run offline `pdd lint` and fix all errors.
   - Run `pdd test` on touched Stories; use `prompt-runtime debug` snapshots on multi-step failures instead of guessing.
   - For UI `.ui.svg` edits, verify visual layout with `pdd test --screen` / Chrome CDP checks when available.
   - Run at most **2 bounded cross-prompt self-check rounds** to catch contradictions across issues in the batch (stop on plateau; never loop endlessly).
4. Commit your Prompt-Space edits cleanly on the current worktree branch (do NOT push; Autopilot handles branch/PR actions and `--no-pr` auditing).

## Required JSON Output (`out.json`)
```json
{
  "outcome": "ready",
  "summary": "Plain-English summary of Prompt Space updates.",
  "batched_issues": [10],
  "pdd_lint": "PASS",
  "pdd_test": "PASS",
  "not_proved": []
}
```
