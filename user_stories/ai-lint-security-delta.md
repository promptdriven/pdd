# Detect weakened security rules in a prompt diff

As a reviewer running `pdd lint --ai --diff`, I want modified prompts and contracts that weaken authentication, trust boundaries, or receipt integrity to automatically activate the `abuse` checklist, so that prompt-amendment regressions are not reviewed as trusted ground truth.

## Acceptance criteria

1. **plain-prompt-omits-abuse** Selecting review checklists for an unmodified plain prompt `prompts/notes.prompt.md` with no security terms and no `security_delta` returns only `contract`.
2. **delta-socket-term-enables-abuse** Selecting review checklists when `security_delta` adds `client.sock` or `ipc` terms activates `abuse` alongside `contract`.
3. **delta-receipt-term-enables-abuse** Selecting review checklists when `security_delta` adds a `receipt` fallback term activates `abuse` alongside `contract`.
4. **delta-on-abuse-eligible-target-enables-abuse** Selecting review checklists for an `abuse`-eligible target prompt (such as a `native-only` prompt) with a non-empty `security_delta` activates `abuse` alongside `contract`.
