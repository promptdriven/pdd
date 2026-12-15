# Keep the cached runtime client current

As a developer running hosted checks, I want PDD to find compatible runtime client updates in the background so that I can keep working even when npm is offline.

## Acceptance criteria

1. With a cached client and no timestamp, `pdd test` starts a quiet npm check without waiting and records one timestamp in `~/.pdd/runtime-client/`.
2. At 86,399 seconds after that check, PDD skips npm. At 86,400 seconds it checks again and replaces the timestamp.
3. With "2.2.0" installed, PDD picks "2.10.0" over "2.9.0". Only newer stable releases in `>=2.2.0 <3.0.0` qualify, so PDD never downgrades or reinstalls the same version.
4. A newer "2.11.0" in `x-pdd-latest-runtime-client` still triggers a refresh during the 24-hour interval.
5. `PDD_RUNTIME_CLIENT_NO_BG_REFRESH=1` skips both triggers and leaves the timestamp untouched.
6. An offline registry, corrupt or future timestamp, or unwritable marker never makes the command wait, print a warning, or fail.

```pdd-boundary
prompts/cli/runtime-seam.prompt.md
```
