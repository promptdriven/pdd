// Prompt: prompts/cli/pdd-claude.prompt.md

//! Native `pdd-claude` launcher binary.

use pdd_accounts::wrappers::claude::run_pdd_claude_cli;
use std::collections::BTreeMap;
use std::io;

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
    let env: BTreeMap<String, String> = pdd_infra::subprocess::current_env_map();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let code = run_pdd_claude_cli(&argv, &cwd, &env, &mut stdout, &mut stderr);
    std::process::exit(code);
}
