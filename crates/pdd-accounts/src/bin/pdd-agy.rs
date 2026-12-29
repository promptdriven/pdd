// Prompt: prompts/cli/pdd-agy.prompt.md

use pdd_accounts::wrappers::agy::run_pdd_agy_cli;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cwd = std::env::current_dir().unwrap_or_else(|_| ".".into());
    let env = pdd_infra::subprocess::current_env_map();
    let code = run_pdd_agy_cli(
        &args,
        &cwd,
        &env,
        &mut std::io::stdout(),
        &mut std::io::stderr(),
    );
    std::process::exit(code);
}
