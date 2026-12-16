# Share my seat with teammates without giving them my key

As Devon, a teammate borrowing Maya's shared seat for multi-day work, I want my active session pass to renew quietly while I am working and stop immediately if Maya revokes sharing, so that long runs stay uninterrupted while Maya keeps full control.

## Acceptance criteria

1. **quiet-multi-day-renewal-codex** While Devon runs a Codex session for more than 48 hours within the 7-day maximum and 24-hour idle window, PDD quietly renews the active lease in the background and saves the updated expiry and renewal time.
2. **quiet-multi-day-renewal-claude** While Devon runs a Claude session for more than 48 hours within the 7-day maximum and 24-hour idle window, PDD quietly renews the active lease in the background and saves the updated expiry and renewal time.
3. **stop-immediately-on-revoke** When Maya unshares or pauses the seat and PDD Cloud rejects the next background renewal with an unauthorized or forbidden response, both Codex and Claude immediately stop renewing and clear the local lease without requesting a replacement.
4. **unshare-keeps-interpreter-setting** When Maya unshares `maya-codex` from Devon, teammate access is removed while Maya's `owner_only` Prompt Interpreter setting stays unchanged.

## Rules to check

- Teammate sessions never receive the owner's raw sign-in key, and revoking a share takes effect on the very next renewal check. Forbidden: continuing to renew or minting a replacement lease after an unauthorized or forbidden renewal reply, or altering Prompt Interpreter access when unsharing a seat.
