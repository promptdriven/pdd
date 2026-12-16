# Share my spare Codex capacity with the Prompt Interpreter pool

As Maya, a Codex seat owner with spare capacity, I want to opt my seat into the Prompt Interpreter pool and turn it back off whenever I choose, so that I can help my team without affecting my separate teammate sharing settings.

## Acceptance criteria

1. **owner-sets-pooled** Running `pdd accounts interpreter maya-codex pooled` exits with code 0, updates Prompt Interpreter access to `pooled`, and keeps existing teammate shares untouched.
2. **owner-turns-back-disabled** Running `pdd accounts interpreter maya-codex disabled` exits with code 0, returns Prompt Interpreter access to `disabled`, and keeps existing teammate shares untouched.
3. **legacy-on-off-alias** Running the older `pdd accounts interpreter off maya-codex` and `pdd accounts interpreter on maya-codex` forms still works cleanly, mapping `off` to `disabled` and `on` to `owner_only` without pooling the seat unexpectedly.
4. **reject-unknown-mode** Running `pdd accounts interpreter maya-codex everywhere` exits with code 2 and sends no update to PDD Cloud.

## Rules to check

- Opting into the pool requires an explicit `pooled` choice from the owner. Forbidden: silently pooling a seat via the legacy `on` alias, mutating teammate shares when switching modes, or sending an invalid mode to PDD Cloud.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/secret-redaction.prompt.md
```
