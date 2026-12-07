# Triage rules for promptdriven/pdd

Autopilot loads this file from `origin/main` and applies it on top of the general classifier. Each rule covers a class of issues, never one issue number.

## Belongs here (`ready` or `needs-beef`)

- The `pdd` command line, its help text, and its exit codes (`crates/pdd-cli`, `crates/pdd-core`).
- `pdd lint`, `pdd prove`, `pdd metrics`, `pdd setup`, `pdd doctor`, `pdd autopilot` (`crates/**`).
- The client side of `pdd test` and direct `pdd <PROMPT.md|STORY>` runs: request building, local caching, output, and error messages.
- The shipped skills (`skills/**` and their mirror in `crates/pdd-setup/assets/skills/**`), prompts (`prompts/**`), Stories (`user_stories/**`), and public docs (`docs/**`, `README.md`).
- The npm and PyPI launchers and release tooling (`bin/**`, `python/**`, `scripts/**`).

## Somewhere else (`cross-repo`)

- How the hosted PDD interpreter runs a prompt, scores a test, or answers a request, when the local client already sends a correct request. Say "hosted runtime" and do not name a private repository.
- Bugs in a third-party agent CLI (Codex, Claude Code, Antigravity, Gemini) or in GitHub itself, when `pdd` passes correct arguments.

## No pull request can do it (`out-of-scope`)

- Account, team, billing, quota, or access requests.
- Operating hosted services, machines, or release accounts.
- Personal notes, meeting follow-ups, and planning tasks with no repository change.

## A person decides (`needs-person`)

- Removing or renaming a public command, flag, exit code, file format, or `WORKFLOW.md` key, or changing its meaning.
- Changing what `pdd setup` writes outside the user's skill folders, or any new network call.
- Release, version, or public release-note decisions.

## Mode hints

- A wrong statement in `docs/**` or `README.md` with correct code is `small-change`.
- A change to `skills/**`, `prompts/**`, or `user_stories/**` is `feature` or `bug`, never `small-change`.

## Rule log

| Date | Rule added | Flag that caused it |
|---|---|---|
