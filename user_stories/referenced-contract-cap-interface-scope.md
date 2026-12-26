# Scope contract-cap operation tables to Interface sections

As a prompt author linking policy and executable `.prompt.md` files, I want offline `pdd lint` to count linked prompts that only have a prose `| Operation |` table outside `## Interface` while exempting real `## Interface` operation tables, so local contract-cap accounting matches the runtime client.

## Acceptance criteria

1. **prose-operation-table-counted-and-followed** When a checkable prompt links `prompts/store.prompt.md#profile-binding` (a `kind: native-only` policy prompt with a prose `| Operation |` table under `### Profile binding` and a transitive link to `prompts/lease.prompt.md#lease-rules`), `check_contract_cap` with `cap_bytes` `250` loads `prompts/store.prompt.md`, follows its link to `prompts/lease.prompt.md`, omits `prompts/lease.prompt.md`, and returns `ok` `false` with finding code `referenced-contract-cap-exceeded`.
2. **interface-operation-table-exempt** When a checkable prompt links `prompts/worker.prompt.md` (an executable prompt declaring a `| Operation |` table with separator and valid operation row `render` under `## Interface` plus a transitive link to `prompts/lease.prompt.md`), `check_contract_cap` with `cap_bytes` `250` returns `ok` `true`, `total_bytes` `0`, `loaded` `[]`, `omitted` `[]`, and `finding` `null`.
3. **interface-edge-cases-stay-inline-policy** `is_inline_policy_prompt` returns `inline_policy` `true` for a fenced `| Operation |` table under `## Interface`, a table under `## Policy` after an empty `## Interface`, a table missing a separator row or using `| Field |`, policy headings with extra suffix words (`## Operation ordering`, `## Command history`), or prose/unclosed bullets (`- retention (30 days) applies`, `- render(`) inside `## Interface`.
4. **valid-interface-and-operations-executable** `is_inline_policy_prompt` returns `inline_policy` `false` for a prompt declaring a valid `| Operation |` table under `## Public Interface`, an operation bullet `- render()` under `## Interface`, a single-character root route `` `/` `` inside `### Routes` under `## Interface`, or an exact `## Operations` heading outside code fences.
5. **fenced-executable-heading-ignored** `is_inline_policy_prompt` returns `inline_policy` `true` when `## Operations` and `| Operation |` appear only inside a fenced code block.

## What must not change

- Real executable prompts with `<pdd-interface>` JSON `entries`, `## Operations`, `## Controls`, `<summary>Inputs, outputs &amp; dependencies</summary>`, or valid `## Interface` / `## Public Interface` operation declarations remain exempt (`0` bytes).
