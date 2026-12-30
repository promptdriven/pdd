// Prompt: prompts/cli/pdd-cli.prompt.md

use pdd_cli::{derive_package_root, run_cli, RunCliOptions};
use pdd_infra::subprocess::{current_env_map, install_sigpipe_ignore};
use std::env;
use std::io::IsTerminal;
use std::path::PathBuf;
use std::process;

fn main() {
    install_sigpipe_ignore();
    let args: Vec<String> = env::args().skip(1).collect();
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let env_map = current_env_map();
    let current_bin = env::current_exe().ok();
    let package_root = derive_package_root(&env_map, current_bin.as_deref());
    if args == [pdd_setup::install::auto_update::WORKER_ARG] {
        pdd_setup::install::auto_update::run_worker(
            &env_map,
            package_root.as_deref(),
            current_bin.as_deref(),
        );
        return;
    }
    if args == [pdd_runtime::manager::NPM_CHECK_ARG] {
        pdd_runtime::manager::run_npm_check(
            &env_map,
            package_root.as_deref(),
            current_bin.as_deref(),
        );
        return;
    }
    if args.first().map(String::as_str) == Some(pdd_runtime::code_jit::DOOR_BUILD_RUST_ARG) {
        if let Err(err) = pdd_runtime::code_jit::run_rust_door_build_cli(&cwd, &args[1..]) {
            eprintln!("{err}");
            process::exit(1);
        }
        return;
    }
    if args.first().map(String::as_str) == Some(pdd_runtime::code_jit::DOOR_BUILD_GO_ARG) {
        if let Err(err) = pdd_runtime::code_jit::run_go_door_build_cli(&cwd, &args[1..]) {
            eprintln!("{err}");
            process::exit(1);
        }
        return;
    }
    if args.first().map(String::as_str) == Some(pdd_runtime::code_jit::DOOR_BUILD_JAVA_ARG) {
        if let Err(err) = pdd_runtime::code_jit::run_java_door_build_cli(&cwd, &args[1..]) {
            eprintln!("{err}");
            process::exit(1);
        }
        return;
    }
    if args.first().map(String::as_str) == Some(pdd_runtime::code_jit::DOOR_BUILD_CSHARP_ARG) {
        if let Err(err) = pdd_runtime::code_jit::run_csharp_door_build_cli(&cwd, &args[1..]) {
            eprintln!("{err}");
            process::exit(1);
        }
        return;
    }
    if args.first().map(String::as_str) == Some(pdd_runtime::code_jit::DOOR_BUILD_CPP_ARG) {
        if let Err(err) = pdd_runtime::code_jit::run_cpp_door_build_cli(&cwd, &args[1..]) {
            eprintln!("{err}");
            process::exit(1);
        }
        return;
    }
    if args.first().map(String::as_str) == Some(pdd_runtime::code_jit::HOST_EXEC_REAL_ARG) {
        if let Err(err) = pdd_runtime::code_jit::run_host_exec_real_cli() {
            eprintln!("{err}");
            process::exit(1);
        }
        return;
    }
    if args.first().map(String::as_str) == Some(pdd_cli::JIT_SHELL_OBSERVE_ARG) {
        if let Err(err) = pdd_cli::run_jit_shell_observe_cli(&cwd, &env_map, current_bin.as_deref())
        {
            eprintln!("{err}");
            process::exit(1);
        }
        return;
    }
    let stdin_is_tty = std::io::stdin().is_terminal();
    let stdout_is_tty = std::io::stdout().is_terminal();
    let stderr_is_tty = std::io::stderr().is_terminal();

    let opts = RunCliOptions {
        cwd: &cwd,
        env: &env_map,
        package_root: package_root.as_deref(),
        current_bin: current_bin.as_deref(),
        stdin_is_tty,
        stdout_is_tty,
        stderr_is_tty,
    };

    let code = run_cli(&args, &opts);
    process::exit(code);
}
