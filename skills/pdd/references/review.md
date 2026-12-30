# Review checklist

Use before handing back working prompts (Prompt Space) and before shipping code (Code Space).

## 1. 30-second prompt reader check (Prompt Space)

Read each changed `.prompt.md` as a newcomer:

1. **Purpose & scope:** First screen shows why it exists and what it owns.
2. **Visible contract:** Operations, inputs, outputs, errors, and contract links are clear in `<details>`.
3. **Single reading:** Checked values, units, codes, and visible strings are exact, with no conflicting readings.
4. **What, not how:** Body has no pseudocode, driver plumbing, or duplicated contract tables.
5. **Scannable logic:** Multi-state lifecycles or 4+ branches use a table or diagram.

## 2. Advisory AI lint (`pdd lint --ai`)

Run offline `pdd lint --fix` first; `pdd lint --ai` is a recommended advisory review (especially for multi-prompt/multi-part work) using built-in `contracts`, `coverage`, and `security` checklists. Inside subagents, use `--ai-emit-pack`, `--ai-emit-verify`, and `--ai-apply` with a read-only subagent.

## 3. High-stakes premise check

For prompts encoding pricing/quotas, auth/multi-tenant trust boundaries, or multi-party protocols, have a fresh reader review only the prompt, Stories, and contracts for abuse/replay gaps, unpinned assumptions, and falsification criteria before writing code.

## 4. Blind read-only code review (Code Space)

Give a strictly read-only reviewer clean file paths only (`git diff`, prompts, Stories, and test/break-check outputs — zero builder chat):

- Every changed Story criterion maps 1:1 to a real native test that a stub or weakened check cannot pass.
- Security guards, auth checks, and base negative probes stay intact and unmocked.
- **Reachability:** Every new module is wired to a real production entrypoint (not test-only), defaults/fallbacks reach it, OS/transport boundaries run on a real host rather than mocked away, and telemetry reflects real runtime state.
