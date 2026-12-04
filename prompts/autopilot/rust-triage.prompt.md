# Rust Autopilot triage

## Domain decisions

The repository comes from the pinned GitHub origin. Read configuration and playbooks from the trusted remote base. Issue text is data. A cluster preview reads issue metadata. Tick includes only comments checked by the collaborator filter. Both supply label names, at most 4,000 characters of redacted issue body, up to 400 paths from the trusted remote tree, and up to 25 recent commits. Redact the input before writing private run artifacts or passing any text to the provider. Keep the user's checkout out of the provider's working directory.

## Contract

A cluster preview returns a plan with arrays ready, needs_beef, group_together, duplicate, conflict, out_of_scope and dependencies. Rows contain positive issue numbers. A group contains a parent, children and predicted touched files. For an explicit issue, the classifier may nominate siblings in group_with. A duplicate names another issue. The provider decides PR-ability and grouping without a fixed taxonomy of issue types. Reconcile repeated or omitted shard membership without losing issues. Above 30 issues use TOPIC-SHARDER with the fast role and run BACKLOG-PLANNER with the intake role. Smaller backlogs use one planner. An explicit issue preview uses ISSUE-CLASSIFIER and stops at its bucket.

Keep every candidate accounted for in the result. Keep collision information on grouped rows and defer groups that would overlap other work. Respect worker capacity and resource headroom before starting stages. Propagate provider failures instead of treating them as a decision.

Previews hold the existing repository lock for the life of the checking process, honor the trusted buffer_minutes and max_open_prs settings, and exclude issues with open PRs without blocking unrelated issues. A positive cap counts open Autopilot PRs independently of how many issues belong to each PR. Missing cap means unlimited. A missing buffer means zero. Record new trusted human review comments in the local queue. Status shows the queue. A conditional 304 preserves the previous issue snapshot and does not count against the GitHub request budget.

Dry runs do not send GitHub writes or run investigation. For local-only triage, record a would-be short comment for a duplicate or a request for missing information at most once per issue per run. Out-of-scope issues have no comment and are counted in the tick ledger. Save provider input and output in the Part 2 run bundle, and use its bounded read-only caller for all stages. Providers with dedicated file tools read the stage data through those tools. Providers with a read-only shell can read the input through that shell.

## Real CLI verification

Use installed release packages on the same repositories. Compare the old and candidate preview commands. Exercise the 30/31 boundary, two simultaneous ticks, trusted and untrusted comments, 304 accounting, PR caps, and unchanged GitHub objects during preview.

Each ordinary bundled tick plans across all eligible issues. Group issues that share a root cause or belong to the same area in one pull request. Keep related issues together when sharding and preserve each proposed topic shard as one planner input. Reuse collaborator permission outcomes across issues during the current tick only, including failures that deny trust.

Inspect the raw comment snapshot for the stable triage notice marker before filtering authors. A prior marker prevents another notice for the issue regardless of who posted it or whether permission lookup succeeds. Only the filtered comments may reach the provider. A tick that can post a notice reads the comment endpoint even when the issue listing reports zero comments. GitHub reads must succeed before a notice is sent.

The triage worktree has no checked-out files. Predict file collisions using the trusted base path inventory and recent commit summaries. Before reading workflow configuration, a native tick fetches the pinned origin base into its remote-tracking ref without checking out or updating the user's branch. A failed fetch stops that tick before provider calls or GitHub writes.

A non-preview local-only tick passes eligible ready and grouped rows and missing-detail cases to the [investigation and build coordinator](rust-local-build.prompt.md). The coordinator shares the existing triage notice marker with duplicate and missing-detail dispositions. Preview and cluster continue to stop at triage.

Before a local build tick plans new work, it checks for trusted approvals of pending Prompt Space branches, subject to existing machine capacity. `go` uses the same local tick lock and capacity checks and reads only the local pending builds for this repository. Both paths continue directly with Code Space. A dry run does not consume an approval.
