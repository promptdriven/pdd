---
kind: native-only
reason: The diagnostic creates a linked Git worktree and invokes a real OS subprocess.
---

# Native Autopilot provider probe

## Domain decisions

The doctor probe exercises the one-shot provider layer with a small read-only prompt and no GitHub operations. Resolve machine roles against executable commands from the trusted workflow or bundled defaults. The configured reviewer always wins in either mode and must be executable. Without an explicit reviewer, prefer the builder kind if available.

## Boundary and operations

- `doctor --probe ROLE [--probe-timeout-ms N] [--json]` accepts intake, builder, reviewer or fast. The timeout override is milliseconds from 10 to 120000, and is unset by default. A positive machine freeze timer also applies. Validate machine settings, including the reset-credit lock, before the provider call. Use the selected role's model and effort only for its matching CLI. Explain role fallback and reviewer selection in text and JSON. The no-tools prompt requests stdout; the runner provides the optional file destination through its child environment.
- Use a detached worktree of the trusted base without checking out files for the no-tools probe. This avoids executing repository checkout filters. Use the provider's read-only command, filtered environment, standard local login, and no configured account pool for the diagnostic. Capture bounded output and remove the worktree on completion or failure.
- The run bundle saves the synthetic issue, brief, proof and redacted agent log. A successful JSON response becomes the stage `out.json`. Log the redacted command, duration and completion classification. JSON includes boolean `ok`, string `role`, string `provider`, nullable boolean `crossFamily`, string `runDir`, and nullable string `failure`. A provider failure exits 1, and configuration or invocation refusal exits 2.

## Real-host verification

Run the installed package against a real checkout with one fake and one real provider login. Check fresh review arguments, preservation of the configured reviewer in both modes, refusal when that reviewer is unavailable, secret redaction, and process cleanup after timeout.
- Check the configured command for the requested role when present, then apply the role kind's arguments. Report the kind even when an alternate executable runs it.
