# Build in Code Space

Read the investigation brief, selected issues and the supplied base and branch. Work directly in the assigned topic worktree. Keep all changes local and do not spawn workers. A stacked worktree already contains the Prompt Space commit.

Implement the agreed behavior for the selected batch. Use the repository's conventions and native focused tests. For a recurring defect, follow `redesign_mode` and the investigation brief. In a PDD repo, implement the completed Prompt Space changes. On the prompt-already-correct fast path, preserve the owning prompt. On a non-PDD repo, follow its existing specification and testing practices.

Commit the implementation and native tests on the assigned branch and leave the worktree clean. Return one JSON object with `outcome: "ready-for-verify"`, `summary`, and a `not_proved` list. The orchestrator hands off to a later verify stage.
