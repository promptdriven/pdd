---
kind: native-only
reason: Shares the Git directory across detached and stacked worktrees and runs bounded provider and verifier processes with separate environments.
---

# Rust Autopilot local investigation and build

## Domain decisions

The Rust tick runs the next-generation build only with explicit local-only permission (`--no-pr` or the existing equivalent) and without dry-run. Use the Part 3 classified issue and trust results, Part 2 bounded provider and private bundle, and Part 1 worktrees. Custom legacy workflows retain their original behavior unless they opt into the new settings. No GitHub writes or pushes are performed. The working checkout, index, and current branch remain untouched.

For an eligible issue, log an eyes reaction and investigate in a detached checkout of the trusted remote base. Supply code and prompt context, open issues, and dated closed issues and merged PRs (120 days by default). The investigator checks reproducibility at the base and records what remains unproved when a read-only provider cannot run a check. Investigation uses full read-only access by default. A public or unknown-visibility repository with an untrusted issue author uses repo-only investigation, including its safe issue and history handoff. Pass the scope as a stage instruction when invoking the existing read-only provider. A reply can authorize continuation without changing the investigation scope. There is no access setting.

A blocked investigation records at most one concise comment with the same notification marker as triage. Keep the notice and reply checkpoint across ticks. Only a new, human, trusted issue reply can resume a paused investigation. Two or more occurrences trigger the recurrence policy. `ask_human` requests A (redesign) or B (targeted patch) and waits for a trusted choice. `auto_pr` passes redesign intent into the local build. An already-fixed result ends the run without a build. Public and unknown-visibility issues require a trusted author or trusted human approval before building.

## Contract

`investigate-brief` reads the issue object, triage row, repository and base branch strings, dated history and open issue summaries, configured recurrence action, the investigation access scope (`full` or `repo-only`), and any trusted reply. It returns an object with `outcome` (`ready`, `needs_person`, or `already_fixed`), `brief_markdown` (string), `prompt_already_correct` (boolean), `appears_twice` (optional object with integer `occurrences`), and optional `bounce_back_comment` (string). Save the brief and redacted stage input/output. A failed provider or unknown outcome stops the issue.

Skip Prompt Space if the repository has neither `prompts/` nor `pdd.json`, or the brief or triage says the owning prompt is already correct. Otherwise, the builder commits prompt and spec changes for the related issue group chosen in triage. Check file categories in the playbook. Run bounded `pdd lint` and `pdd test` locally; failure stops Code Space. Require each successful builder stage to leave a clean worktree and a commit descended from its assigned base. The wait-for-go handoff stores a private pending record with the Prompt Space branch and verified head, its original base and PR style, the selected issue numbers, and the redacted Code Space input. A normal local tick reports the waiting issue without rebuilding Prompt Space. After the operator calls `pdd autopilot go [N]`, resume all or the selected positive issue number from this record. An empty queue is a successful no-op.

A local tick can also resume when it finds a standalone `/autopilot go` comment on an open prompt PR matching this repository, branch and exact pending head. Trust only people with the existing trusted collaborator permission check. Ignore issue comments, bots, untrusted commenters and stale or unrelated PR heads. Keep both command and comment paths local under the repository lock and machine limits. Code Space starts from the recorded verified commit, uses the recorded branch style and skips prior stages. A moved branch or failed build preserves the pending record. A successful handoff consumes it.

The default two-branch build uses `pdd/issue-N` for Prompt Space and `pdd/code-N` for Code Space, with uniqueness suffixes on collisions. Code Space starts directly at the verified Prompt Space commit. One-PR mode uses the same branch for both stages. A fast path makes only an issue branch. Leave local commits available and remove the worktrees. The output records the branch, base, and head SHAs and the selected issues. After Code Space write the verify handoff with status `pending`; full verification and publication belong to later stages. Record hypothetical branch publication through the no-PR bundle.

A provider, Git or PDD verification failure is reported as a nonzero tick error. Preserve the redacted stage receipts and any local commits for inspection. Only the dedicated interpreter check can use the normal GitHub CLI login configuration. Agent and Git subprocesses keep the existing stripped environment.

## Real-host verification

Use a clean HOME, installed package, local issue fixtures and real Git commits to exercise stacked and one-branch builds, wait-for-go and trusted PR comment resumption, both recurrence modes, and trusted reply resumption. Compare remote refs and checkout state. Check the real CLI and interpreter separately from the fake-agent result.

## Dependencies

- [Rust triage](rust-triage.prompt.md)
- [Run bundle](rust-run-bundle.prompt.md)
- [Workspace runner](workspace-runner.prompt.md)
- [Workflow loader](workflow-loader.prompt.md)
