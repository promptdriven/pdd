# Add my AI subscription safely

As Maya, an engineer adding her coding subscriptions to PDD Cloud, I want my sign-in credentials locked before they leave my computer and kept private by default, so that my tokens are never exposed in transit, on screen, or to teammates without my permission.

## Acceptance criteria

1. **lock-before-upload** When Maya adds her Codex subscription with `pdd accounts add`, PDD locks her sign-in details on her computer before uploading so PDD Cloud receives only the locked package and never an unlocked copy.
2. **refuse-unlocked-cloud-upload** If PDD Cloud returns an invalid upload lock or asks for an unlocked upload, `pdd accounts add` stops with exit code 1 and sends nothing.
3. **hide-claude-signin-token** When Maya adds a Claude subscription, PDD hides her raw sign-in token from live terminal output and saved messages while still completing enrollment.
4. **block-active-codex-import** Running `pdd accounts import` for Codex stops with exit code 2, explains that importing an active Codex sign-in can break both sessions, leaves local sign-in files untouched, and directs Maya to `pdd accounts add` for Codex instead.
5. **default-new-seat-private** A newly added subscription starts private to Maya alone, with teammate sharing off and Prompt Interpreter access set to `disabled`.

## Rules to check

- PDD never falls back to an unlocked upload when talking to PDD Cloud, and never prints a raw Claude sign-in token to the screen. Forbidden: uploading unlocked credentials to PDD Cloud, modifying local Codex sign-in files on a blocked import, or enabling Prompt Interpreter access on a brand-new seat by default.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/login-pool.prompt.md
prompts/cli/secret-redaction.prompt.md
```
