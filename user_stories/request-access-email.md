# Supply a deliverable contact email with pdd request-access

As a developer whose GitHub email is private or inaccessible to `gh`, I want `pdd request-access` to accept `--email EMAIL` and prompt interactively when no contact email is on file, so that PDD Cloud can notify me when my waitlist request is approved without breaking `--json` or CI automation.

## Acceptance criteria

1. **email-flag-submits-contact-email** `pdd request-access --accept-terms --use-case personal --email Alice@Example.org` validates and lowercases the email, sends `contact_email: "alice@example.org"` in `POST /v1/accounts/request-access`, prints `Status: pending review` without a missing-email warning, and exits with code 0.
2. **reject-invalid-and-noreply-email** `pdd request-access --accept-terms --use-case personal --email 42+alice@users.noreply.github.com` and malformed `--email not-an-email` both fail client-side with exit code 2, empty stdout, an explanatory message on stderr, and zero network or prompt calls.
3. **reject-email-with-status-or-wait** `pdd request-access --status --email alice@example.org` fails with exit code 2, empty stdout, an error on stderr mentioning `--status`, and zero network calls.
4. **interactive-prompts-when-missing-email** On an interactive terminal without `--email`, when the server returns `pending` with `has_contact_email: false`, the CLI prompts for an optional contact email, saves a valid entry via follow-up `POST` with `contact_email`, and lets a blank Enter skip cleanly with exit code 0 and zero follow-up `POST` calls.
5. **json-and-ci-never-prompt** `--json` outputs the access snapshot JSON on stdout without prompting even on a TTY when `has_contact_email: false`, and CI runs print a tip mentioning `pdd request-access --email` without prompting on stdin.
6. **email-flag-backfills-pending** Running `pdd request-access --email alice@example.org` on an existing `pending` request with `has_contact_email: false` sends `POST /v1/accounts/request-access` with `contact_email: "alice@example.org"`, confirms the contact email was saved, and exits with code 0.

## Rules to check

- Client-side `--email` validation rejects malformed and `@users.noreply.github.com` / `@noreply.github.com` addresses before calling PDD Cloud. Forbidden: calling `cloud.request` or `tty.ask` on invalid `--email` or `--email` combined with `--status` or `--wait`.
- `--json` and non-interactive or CI runs never block waiting for terminal input. Forbidden: calling `tty.ask` when `--json` or CI is active.
