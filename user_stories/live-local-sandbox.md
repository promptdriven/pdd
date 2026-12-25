# Run a Story in a throwaway sandbox

As a developer checking my-app on my laptop, I want to run its checks with disposable local tools, so that I can see what passed without giving the checks access to my machine.

## Acceptance criteria

1. **sandboxed-pass** `pdd test my-app --json` exits with code 0 and reports "Live-local" for the app check when git is ready. Supplying a valid `--command-manifest` that permits git gives the same result.
2. **sandbox-refusal** When the sandbox cannot start or the sandbox self-test fails, the check does not start. The command exits with code 3, reports "Not proved" for the app check, and prints "Blocked by sandbox. Run pdd doctor."
3. **missing-need** When the app requests undeclared ffmpeg, PDD prints one line, "PDD blocked tool ffmpeg: no need covers this attempt.", reports "Not proved", and exits with code 3.
4. **host-refusal** When host database access fails because the sandbox blocks it, a supplied manifest that permits git cannot grant that access. PDD prints "PDD blocked host localhost:5432: prohibited by the sandbox.", reports "Not proved", and exits with code 3.
5. **invalid-manifest** A malformed `--command-manifest` makes the command exit with code 2 before starting the check.
6. **sandbox-required** Adding `--unsafe-no-sandbox`, combining `--mock` with a local-proof option such as `--sandbox vm`, or passing retired `--live-local` makes the command exit with code 2 before starting the check.
