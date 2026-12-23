# Triage rules for promptdriven/pdd

Autopilot loads `PRD.md` and this file from `origin/main` and applies them on top of the general classifier alongside `product/plan.md` (`## Product Decisions`). **`origin/main:PRD.md` is the primary authority for product direction and scope:** when an issue is noisy, vague, or proposes an unaligned direction, decide from `PRD.md` first (adapting aligned goals to existing surfaces with `adapted: true`) instead of guessing from issue prose or unnecessarily escalating to a person. Each rule covers a class of issues, never one issue number.

## Belongs here (`ready`)

- The `pdd` command line, its help text, and its exit codes (`crates/pdd-cli`, `crates/pdd-core`).
- `pdd lint`, `pdd prove`, `pdd metrics`, `pdd setup`, `pdd doctor`, `pdd autopilot` (`crates/**`).
- The client side of `pdd test` and direct `pdd <PROMPT.md|STORY>` runs: request building, local caching, output, and error messages.
- The shipped skills (`skills/**`), prompts (`prompts/**`), Stories (`user_stories/**`), and public docs (`docs/**`, `README.md`).
- The npm and PyPI launchers and release tooling (`bin/**`, `python/**`, `scripts/**`).

## Somewhere else (`cross-repo`)

- How the hosted PDD interpreter runs a prompt, scores a test, or answers a request, when the local client already sends a correct request. Say "hosted runtime" and do not name a private repository.
- An issue that spans the local client and the hosted runtime is `ready` when a PR here fixes the main failure or unblocks users. It is `cross-repo` only when the hosted runtime must change first.
- Bugs in a third-party agent CLI (Codex, Claude Code, Antigravity, Gemini) or in GitHub itself, when `pdd` passes correct arguments.

## No pull request can do it (`needs-person`, `kind: "ops"`)

- Account, team, billing, quota, or access requests.
- Operating hosted services, machines, or release accounts.
- Personal notes, meeting follow-ups, and planning tasks with no repository change.

## A person decides (`needs-person`)

- Removing or renaming a public command, flag, exit code, file format, or `WORKFLOW.md` key, or changing its meaning. **Exception:** when a repository owner or maintainer (`authorAssociation` `OWNER`, `MEMBER`, or `COLLABORATOR`) specifies the new contract in the issue body or a comment, the decision is made: classify `ready`.
- Changing what `pdd setup` writes outside the user's skill folders, or any new network call.
- Release, version, or public release-note decisions.

## Mode hints

- A wrong statement in `docs/**` or `README.md` with correct code is `small-change`.
- A change to `skills/**`, `prompts/**`, or `user_stories/**` is `feature` or `bug`, never `small-change`.
- A file under `crates/` without a `// Prompt:` header can still be prompt-owned. Search `prompts/` by command or subsystem name before you choose `small-change`.

## Rule log

| Date | Rule added | Flag that caused it |
|---|---|---|
| 2026-12-07 | Local client + hosted runtime issues stay here unless the hosted runtime must change first | Live triage trial on 15 open issues |
| 2026-12-07 | A maintainer-specified contract change is not `needs-person` | Live triage trial on 15 open issues |
| 2026-12-07 | Search `prompts/` by name before treating a `crates/` file as unowned | Live triage trial on 15 open issues |
| 2026-12-17 | Use canonical `waiting`, `settled`, `cross-repo`, `ready`, and `needs-person` verdicts only | Policy gate schema alignment |
