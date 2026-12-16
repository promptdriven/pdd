# Remove and destroy my key completely

As Maya, an engineer removing a subscription from PDD Cloud, I want my seat removed, my local session cache cleared, and honest next steps for revoking access at the provider, so that I know exactly what has been deleted and what still needs my action.

## Acceptance criteria

1. **remove-codex-and-clear-cache** Running `pdd accounts remove maya-codex` removes the seat from PDD Cloud, clears the local Codex shared session cache, and exits with code 0.
2. **show-backup-retention** When PDD Cloud reports a backup retention window such as `30` days on removal, PDD prints that retention window clearly in the removal confirmation.
3. **claude-manual-revoke-steps** Removing a Claude seat clears the local Claude shared session cache and prints clear manual steps to revoke the login in `claude.ai` settings.
4. **honest-upstream-revocation-note** The Claude removal message explicitly states that printing those steps alone does not confirm upstream revocation until Maya completes them in Claude settings.

## Rules to check

- Removal messages stay accurate and never claim a Claude token is revoked upstream before Maya completes the manual step. Forbidden: leaving the removed provider's local shared session cache intact after successful deletion, or omitting the honesty disclaimer on Claude seat removal.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/secret-redaction.prompt.md
```
