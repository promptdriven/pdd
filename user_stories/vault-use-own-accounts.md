# Use my own accounts safely across machines

As Maya, an engineer running PDD wrappers on a workstation with personal tokens and network tools, I want each launched coding agent isolated from my personal credentials and protected from unsafe flags, so that an agent session cannot read my other secrets or redirect requests.

## Acceptance criteria

1. **isolate-claude-environment** When Maya runs `pdd claude`, the launched Claude session does not receive her GitHub access tokens, proxy settings, or custom certificate and security-bypass settings from either her shell or her custom settings file.
2. **block-unsafe-codex-flags** When Maya or an agent passes a Codex configuration override flag that redirects service addresses, changes sign-in storage, alters subshell environment filters, or overrides instructions in `pdd codex` or `pdd codex exec`, PDD refuses with exit code 2 before requesting a seat lease.
3. **allow-safe-codex-flags** Safe Codex configuration flags such as choosing a model, or flags passed after `--`, are still accepted normally.
4. **clear-pinned-claude-sessions** Running `pdd claude logout` clears both the shared Claude session and every personal pinned Claude session folder Maya owns, releasing their leases while skipping symlinks and folders owned by other users.

## Rules to check

- Launching `pdd agy` also keeps personal Gemini sign-in files unlinked (including through indirect symlinks), verified on a real machine. Forbidden: leaking GitHub tokens, proxy settings, or certificate overrides into Claude, acquiring a Codex lease after a blocked configuration override, or deleting symlinks or another user's session folders during Claude sign-out.
