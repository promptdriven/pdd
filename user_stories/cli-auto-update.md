# Keep the PDD CLI current while working

As a developer running PDD in a terminal, I want safe CLI updates to run in the background so that I get fixes without interrupting the command I ran.

## Acceptance criteria

1. **background-update** An interactive `pdd test` on a supported user-owned `0.2.3` installation can start an update without waiting. PDD skips another check at 86,399 seconds and can check again at 86,400 seconds.
2. **skip-automatic-update** `PDD_NO_AUTO_UPDATE=1`, CI, redirected streams, non-interactive sessions, and offline commands skip automatic updates. Plain `pip` and unwritable installs also skip them.
3. **stay-in-channel** npm installs get `0.2.4` from npm, and `uv` and `pipx` installs get `0.2.4` from PyPI through their own tool manager. A candidate from a different channel leaves `0.2.3` installed.
4. **verified-standalone** A standalone `0.2.3` installation switches to the complete `0.2.4` executable in one replacement after its SHA-256 matches. A digest mismatch or a missing digest leaves the old executable in place.
5. **keep-working** If the network is offline or installation fails for lack of permission, `pdd test` retains its original stdout, stderr, and exit code. The installed CLI stays at `0.2.3`.
6. **newer-stable-only** An older, same-version, or prerelease candidate leaves the installed `0.2.3` CLI in place.

```pdd-boundary
prompts/cli/cli-update.prompt.md
```
