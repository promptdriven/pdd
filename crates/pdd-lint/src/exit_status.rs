// Prompt: prompts/cli/lint-exit-status.prompt.md

pub fn lint_exit_status(errors: usize, warnings: usize, max_warnings: Option<usize>) -> i32 {
    i32::from(errors > 0 || max_warnings.is_some_and(|limit| warnings > limit))
}
