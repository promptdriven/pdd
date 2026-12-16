# Protect active Codex sign-ins and detect invalidated tokens

As Maya, a developer managing Codex seats in PDD Cloud, I want PDD to block importing an active Codex sign-in chain and recognize invalidated refresh tokens cleanly, so that stock Codex and PDD Cloud never sign each other out.

## Acceptance criteria

1. **block-codex-import-default** Running `pdd accounts import --provider codex` exits with code 2, explains that sharing an active sign-in chain can sign out both sessions, directs Maya to `pdd accounts add --provider codex`, leaves local `auth.json` untouched, makes zero Cloud requests, and does not stop any local daemon.
2. **block-codex-import-from** Running `pdd accounts import --provider codex --from /profiles/second` exits with code 2, leaves the custom source file untouched, and makes zero Cloud requests.
3. **block-codex-import-replace** Running `pdd accounts import --provider codex --replace` exits with code 2, leaves local files untouched, and makes zero Cloud requests.
4. **recognize-invalidated-token** When the provider reports `refresh_token_invalidated` as a current Cloud error code, in error text, or in `codex exec` stderr, PDD recognizes that the seat needs a fresh sign-in.
5. **keep-transient-errors-transient** HTTP 503 and 429 responses that mention `refresh_token_invalidated` only as a previous error keep their transient classification.
