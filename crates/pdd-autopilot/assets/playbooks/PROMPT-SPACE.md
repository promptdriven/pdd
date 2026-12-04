# Build in Prompt Space

Read the investigation brief and candidate issues. Pick a coherent batch, including the primary issue and respecting the optional `max_batch_size`. Work directly in the assigned topic worktree, without spawning workers.

Read the repository's prompting and Story guides when present. Edit only prompts, specs, Stories, contracts, scenario data and screen specifications. Leave product code and native tests for Code Space. Run `pdd lint` and `pdd test` on the affected Stories. For screen specs, check the SVG as appropriate. Use the prompt debugger if it helps locate a failed step. Spend at most two self-check rounds resolving contradictions in the batch. Report checks that could not run. The orchestrator checks Prompt Space before starting Code Space.

Commit your changes on the assigned branch. Keep all changes local. Return one JSON object with `outcome: "ready"`, `summary`, `batched_issues` (issue numbers), and a `not_proved` list.
