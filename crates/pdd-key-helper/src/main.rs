// Prompt: prompts/cli/key-helper.prompt.md

use pdd_key_helper::cli::run_cli;
use std::collections::BTreeMap;
use std::io::{self, IsTerminal, Read, Write};

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let env: BTreeMap<String, String> = std::env::vars().collect();

    let stdin_payload = if !io::stdin().is_terminal() {
        let mut buf = String::new();
        let _ = io::stdin().read_to_string(&mut buf);
        if buf.is_empty() {
            None
        } else {
            Some(buf)
        }
    } else {
        None
    };

    let out = run_cli(&argv, stdin_payload.as_deref(), &env, None, None);
    if !out.stdout.is_empty() {
        let _ = io::stdout().write_all(out.stdout.as_bytes());
    }
    if !out.stderr.is_empty() {
        let _ = io::stderr().write_all(out.stderr.as_bytes());
    }
    std::process::exit(out.exit_code);
}
