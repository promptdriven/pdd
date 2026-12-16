# Use my own seat for my own Prompt Interpreter runs only

As Maya, a Codex seat owner, I want to allow Prompt Interpreter access for my own runs only without changing who I share my seat with, so that only I decide how my seat is used.

## Acceptance criteria

1. **owner-sets-owner-only** Running `pdd accounts interpreter maya-codex owner_only` exits with code 0, updates Prompt Interpreter access to `owner_only`, and leaves Maya's teammate shares unchanged.
2. **refuse-non-owner-change** When Devon, an organization admin who does not own `maya-codex`, runs `pdd accounts interpreter maya-codex owner_only`, PDD exits with code 1 and explains that only the account owner can change Prompt Interpreter access and organization admins cannot change it.
3. **codex-only-today** Running `pdd accounts interpreter` on a Claude seat or an Antigravity seat exits with code 2, explains that Prompt Interpreter access is Codex-only today, and sends no update to PDD Cloud.
4. **show-and-list-mode** `pdd accounts show maya-codex` and `pdd accounts list` display `owner_only` for Maya's seat and fall back cleanly when an older server sends only the legacy on/off flag.

## Rules to check

- Only the seat owner can change Prompt Interpreter access, and changing it never alters teammate sharing. Forbidden: letting an organization admin change another person's Prompt Interpreter access, sending an update for Claude or Antigravity seats, or removing teammate shares.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/secret-redaction.prompt.md
```
