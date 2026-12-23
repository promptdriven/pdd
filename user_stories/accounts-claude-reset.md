# Reset a Claude Cloud account

As a developer rotating across Claude and Codex Cloud seats, I want to inspect and redeem Claude reset credits with `pdd accounts reset`, so that exhausted Claude seats recover with the same safety checks as Codex.

## Acceptance criteria

1. **claude-dry-run** Maya runs `pdd accounts reset claude-max --dry-run` for a cooling Claude seat holding the "full-reset-2612" grant. It prints "1 reset credit available" and "Full limit reset", exits with code 0, and makes no state or lease-cache writes.
2. **claude-reset-yes** Maya runs `pdd accounts reset claude-max --reset-type general --yes`. It sends `POST /v1/accounts/acc_claude_1/reset` with `dry_run: false` and `reset_type: "general"`, prints "Reset usage limits for \"claude-max\"" with "0 reset credits remaining", updates Claude active state to "ready", clears only Claude shared lease cache, and exits with code 0.
3. **claude-redeem-disabled** When PDD Cloud refuses programmatic Claude redemption with HTTP 409 ("claude_reset_manual_only"), `pdd accounts reset claude-max --yes` prints the manual redemption instructions, exits with code 1, and leaves local state and lease caches untouched.
4. **agy-rejected** Maya runs `pdd accounts reset agy-work --yes` on an Antigravity seat. It prints "Usage limit resets are only supported for Codex and Claude accounts" with exit code 2 and sends zero `/reset` requests.
5. **claude-policy-and-advisory** Maya runs `pdd accounts policy claude-max --reset-credits expiring_only`, saving `reset_credits_mode: "expiring_only"` with exit code 0, and `summarize_accounts_reset_status` sums Claude `resets_left`, recommends eligible Claude seats, and skips Claude grants marked `usable_now: false`.

## What must not change

- Real resets without `--yes` in a non-interactive terminal still exit with code 2 before calling `/reset`.
- Resetting a Claude seat never clears Codex or Antigravity shared lease caches.

## Rules to check

- Antigravity seats and `--reset-type` on Codex seats are refused with exit code 2. Forbidden: calling `POST /v1/accounts/{account_id}/reset` for an unsupported provider or flag combination.
- Dry-run or failed resets never mutate local state. Forbidden: writing `accounts-state.json` or unlinking any shared lease cache on dry-run or HTTP 409/403/503 failure.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/secret-redaction.prompt.md
```
