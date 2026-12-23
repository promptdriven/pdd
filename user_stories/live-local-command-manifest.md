# Keep command restrictions with local proof

As a maintainer who uses a command manifest for my-app, I want it to keep restricting local checks, so that I can use the sandbox without relaxing the commands I approved.

## Acceptance criteria

1. **manifest-restricts** `pdd test my-app --live-local --command-manifest /tmp/my-app-commands.json --json` exits 3 when the manifest excludes the required git tool. It prints "PDD blocked tool git: excluded by --command-manifest.", reports "Not proved" and starts no local check.
2. **legacy-manifest** The same command can run a manifest-only legacy git read check inside the sandbox with no `needs` declared. A passing check reports "Live-local" for the app and exits 0.
3. **fresh-write-confirmation** A manifest write cannot run without `--allow-live-writes` and a fresh terminal answer of "yes" to "Allow this sandboxed write? [y/N]". A prior confirmation does not allow a new run. When confirmation is missing, the command reports "Not proved", starts no write and exits 3.
