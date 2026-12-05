# PDD Cloud access service boundary

The Accounts service owns the wire contract for GET and POST `/v1/accounts/request-access` on the configured Accounts origin (default `https://accounts.promptdriven.ai`). Use a GitHub bearer token for the caller. GET has no body. POST uses boolean `accept_terms`, string `terms_version`, string `use_case` (personal, business, research, enterprise), and optional string `project_description`.

GET returns HTTP 200. POST returns HTTP 201 on creation and HTTP 200 when returning a prior request. Both reply with a snapshot containing a `status` enum (not_requested, pending, approved, rejected), string `github_login`, nullable `source` (web, cli, email), nullable ISO 8601 UTC strings `requested_at`, `reviewed_at`, `tos_accepted_at`, nullable string `tos_version`, nullable string `rejection_reason`, and string `current_terms_version`. Preserve null dates and reasons. Never infer an approval from an HTTP success code.

Error bodies carry string `code` and `message`. The CLI recognizes invalid_request and terms_required (400), github_auth_required (401), account_suspended (403), terms_version_changed and identity_conflict (409), and access_unavailable (503). Show safe actionable errors without reflecting unknown remote content or exposing bearer tokens. Require fresh assent to retry after a version conflict.

The service contract pairs with [PDD Cloud issue #4535](https://github.com/promptdriven/pdd_cloud/issues/4535).
