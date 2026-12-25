# Auto-copy existing seat email when replacing a Cloud seat

As a developer re-signing into an existing coding-agent seat with `pdd accounts add --replace`, I want PDD to look up and copy that seat's email address before browser sign-in opens, so that I can paste the right account email immediately without checking `pdd accounts show` first.

## Acceptance criteria

1. **interactive-replace-copies-email** Running `pdd accounts add --provider codex --label maya-work --replace`, `pdd accounts add --provider claude --label maya-claude --replace`, or `pdd accounts add --provider agy --label maya-agy --replace` on an interactive terminal copies only the owned seat's sanitized email (`maya@example.com`, `maya-claude@example.com`, `maya-agy@example.com`) to the clipboard before sign-in, prints `Replacing <label> (<email>) — copied email to clipboard.`, and exits with code `0`.
2. **ci-and-non-tty-skip-clipboard** When `CI=true` or `stdin_is_tty` is `false`, `pdd accounts add --provider codex --label maya-work --replace` does not call the clipboard, prints `Replacing maya-work (maya@example.com).`, and exits with code `0`.
3. **clipboard-failure-falls-back** When copying to the clipboard fails on an interactive terminal, `pdd accounts add --provider codex --label maya-work --replace` prints `Replacing maya-work (maya@example.com).` and still completes replacement with exit code `0`.
4. **sanitize-email-and-reject-secrets** ANSI escapes and trailing newlines around `maya@example.com` are stripped before copying and printing, while a seat whose `provider_email` is token-like (`sk-ant-oat01-secret@example.com`) or contains an embedded newline is never copied or printed as a replace hint.
5. **borrowed-revoked-or-missing-emits-nothing** Replacing a label that matches only a borrowed seat (`is_owner: false`), a revoked seat, a seat without `provider_email`, or an unknown label calls the clipboard zero times, omits any `Replacing ` line, and proceeds normally.
6. **lookup-failure-never-blocks** When the pre-login `GET /v1/accounts` lookup fails with HTTP `503`, `pdd accounts add --provider codex --label maya-work --replace` calls the clipboard zero times, omits any `Replacing ` line, and still completes enrollment.

## Rules to check

- Forbidden: copying any token, credential, secret, ANSI sequence, or non-email text to the clipboard.
- Forbidden: failing or blocking enrollment when the pre-login seat lookup or clipboard copy fails.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
```
