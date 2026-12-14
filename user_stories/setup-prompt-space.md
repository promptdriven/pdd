# Set up Prompt Space before access is ready

As a developer setting up coding agents on my laptop, I want the Prompt Space notes in each agent's instructions even while access is unavailable, so that each agent can help me finish access.

## Acceptance criteria

1. `pdd setup --yes` writes the Prompt Space notes for a detected Codex while access is unavailable. Interactive setup accepts Enter at the same offer.
2. The notes tell my agent to check `pdd request-access --status`, help me finish access, and stop and report failed or unavailable checks unless I explicitly opt out. `pdd init` uses the same block.
3. After three failed connections, setup prints "Couldn't check your access (no connection)." and lists `pdd request-access --status` under Next. A reply rejecting my request prints "Prompt Interpreter access: not approved."
4. Setup writes through my `~/.codex/AGENTS.md` symlink to my dotfiles, preserving the link and my existing instructions.
5. If that symlink is dangling, setup names it and tells me how to repair it. Setup still writes the notes for my detected Claude Code.
6. After setup writes the notes, neither its Next list nor the `pdd doctor` Next list tells me to start agents in Prompt Space after approval.

## What must not change

- `pdd setup --yes` reads access status without submitting a request or signing in on my behalf.
- `pdd setup --prompt-space` reapplies the notes for detected agents.

```pdd-boundary
prompts/cli/doctor.prompt.md
prompts/cli/pdd-cli.prompt.md
prompts/cli/project-setup.prompt.md
```
