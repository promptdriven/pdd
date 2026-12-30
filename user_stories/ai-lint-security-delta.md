# Detect weakened security rules in a prompt diff

As a reviewer running `pdd lint --ai --diff`, I want modified prompts and contracts that weaken authentication, trust boundaries, or receipt integrity to automatically activate the `security` checklist, so that prompt-amendment regressions are not reviewed as trusted ground truth.

## Acceptance criteria

1. **plain-prompt-omits-security** Selecting review checklists for an unmodified plain prompt `prompts/notes.prompt.md` with no security terms and no `security_delta` returns only `contracts`.
2. **benign-delta-omits-security** Selecting review checklists for a plain prompt `prompts/notes.prompt.md` with a benign non-security `security_delta` wording edit returns only `contracts` without activating `security`.
3. **delta-socket-term-enables-security** Selecting review checklists when `security_delta` adds `client.sock` or `ipc` terms activates `security` alongside `contracts`.
4. **delta-receipt-term-enables-security** Selecting review checklists when `security_delta` adds a `receipt` fallback term activates `security` alongside `contracts`.
5. **delta-on-security-eligible-target-enables-security** Selecting review checklists for a `security`-eligible target prompt (such as a `native-only` prompt) with a non-empty `security_delta` activates `security` alongside `contracts`.

```pdd-boundary
prompts/cli/ai-lint.prompt.md
```
