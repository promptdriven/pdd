# Verify a repository's real behavior

As a developer verifying changes in an existing repository with `pdd prove`, I want an independent verifier to discover or define minimal `verify.checks` recipes and repeat approved behavior in a fresh checkout, so that real integration proof stays separate from Prompt Interpreter checks.

## Acceptance criteria

1. Before choosing or authoring a `verify.checks` recipe, PDD examines the repository's documentation, manifests, CI, and tests to find its public boundary and usable setup.
2. When setup is missing, PDD keeps the smallest repeatable `verify.checks` recipe and controlled fixture data needed for the affected behavior—covering preparation, readiness, the action, observable results and side effects, and cleanup.
3. The verifier runs `pdd prove` against the approved Story at the real public boundary and keeps native evidence separate from `pdd test` Prompt Interpreter results; a mocked dependency never establishes a real integration pass.
4. A fresh verifier can repeat the `pdd prove` recipe in an isolated fresh checkout without private conversation context, while cleanup leaves retained evidence available outside the checkout.
5. An unavailable dependency, failed setup, or unexecuted action reports `Not proved` with its scope and reason rather than a pass; a new product stays in Prompt Space until code is approved.
6. For a bug fix, `pdd prove contrast --base <ref> --test <cmd> --expect <text>` exposes the claimed old behavior on the base snapshot and passes on corrected code; an old-code crash or setup failure is never reported as a semantic failure.

## Rules to check

- Expected behavior comes from the approved Story. Forbidden: reporting a setup success, mocked integration, unrelated screenshot, or exit status alone as proof of the affected behavior.
- Preserve existing independent verifier verdicts and `pdd lint` / `pdd test` / `pdd prove` replay evidence rather than creating a separate approval authority.
