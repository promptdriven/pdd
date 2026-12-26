# Show authenticated email when adding or importing seats

As a developer managing multiple Codex, Claude, and Antigravity seats, I want `pdd accounts add` and `pdd accounts import` to show the authenticated email account in their confirmation output, so that I immediately know which login was enrolled or refreshed.

## Acceptance criteria

1. **codex-refresh-email** Running `pdd accounts add --provider codex --label maya-work --replace` with email "maya@example.com" exits with code 0 and prints "Already enrolled as maya-work (maya@example.com) — refreshed credentials. Existing shares remain active.".
2. **omit-missing-email** Running `pdd accounts add --provider codex --label maya-plain --replace` with no local or server email exits with code 0 and prints "Already enrolled as maya-plain — refreshed credentials. Existing shares remain active." with no empty "()".
3. **claude-server-email** Running `pdd accounts add --provider claude --label maya-claude` (fresh) and `pdd accounts add --provider claude --label maya-claude --replace` (refresh) when Cloud returns `provider_email: "maya@example.com"` includes "(maya@example.com)" in both confirmation messages and exits with code 0.
4. **agy-email-and-dedupe** Running `pdd accounts add --provider agy --label maya-agy --replace` with `id_token_email: "maya@example.com"` prints "Already enrolled as maya-agy (maya@example.com) — refreshed credentials. Existing shares remain active.", fresh enrollment with label "maya-agy-new" prints `Enrolled agy account "maya-agy-new" (maya@example.com) in PDD Cloud.`, and refreshing a seat already labeled "maya@example.com" does not repeat "(maya@example.com)".
5. **sanitize-no-token-leak** ANSI escape sequences in an email are stripped before printing, and a token-shaped or invalid email string is omitted cleanly without printing secrets or empty "()".

## Rules to check

- Never print raw OAuth tokens, refresh tokens, or secrets in enrollment output. Forbidden: leaking any credential token or emitting empty "()" when email is absent.
