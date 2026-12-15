# Protect an imported Codex seat

As a developer moving a Codex login to PDD Cloud, I want the import to clear the local refresh token so that stock Codex cannot sign out my Cloud seat.

## Acceptance criteria

1. After Cloud accepts `pdd accounts import --provider codex` for a cooling seat, the import exits with code 0, says "lease pending", clears `tokens.refresh_token` in the source `auth.json`, and asks the source home's Codex app-server daemon to stop.
2. When Cloud says the seat is already enrolled and the new lease cannot be obtained, importing from a Codex home still exits with code 0, says "Already enrolled as", clears its source refresh token, and asks its Codex daemon to stop.
3. If a source rewrite is refused after upload and no sharing error occurs, the import exits with code 0 and warns that stock Codex may sign the seat out if it refreshes the token. The warning names the source path and also appears on re-enrollment.
4. When the provider reports `refresh_token_invalidated` as a current Cloud error code, in error text, or in `codex exec` stderr, PDD recognizes that the seat needs a fresh sign-in. HTTP 503 and 429 responses that mention the code only as a previous error keep their transient classification.
5. If a scrub is refused because the source refresh token changes during upload, PDD preserves the newer credential file and shows the source-path scrub warning.
6. If Cloud rejects the import with HTTP 403, the command exits with code 1, preserves the original `auth.json` bytes, leaves the source daemon alone, and makes no lease request.
