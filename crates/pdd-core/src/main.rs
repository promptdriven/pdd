// Prompt: prompts/pdd-core/os-shell.prompt.md

use std::env;
use std::io::{self, Write};
use std::process::ExitCode;

use pdd_core::run_argv_native;

fn write_stdout_epipe_safe(text: &str) -> Result<(), io::Error> {
    if text.is_empty() {
        return Ok(());
    }
    let stdout = io::stdout();
    let mut handle = stdout.lock();
    match handle
        .write_all(text.as_bytes())
        .and_then(|()| handle.flush())
    {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
        Err(e) => Err(e),
    }
}

fn write_stderr_safe(text: &str) {
    if text.is_empty() {
        return;
    }
    let stderr = io::stderr();
    let mut handle = stderr.lock();
    let _ = handle.write_all(text.as_bytes());
    let _ = handle.flush();
}

fn main() -> ExitCode {
    let argv: Vec<String> = env::args().skip(1).collect();
    let cwd = match env::current_dir() {
        Ok(dir) => dir,
        Err(e) => {
            write_stderr_safe(&format!("Failed to determine current directory: {e}\n"));
            return ExitCode::from(2);
        }
    };

    let result = run_argv_native(&cwd, &argv);

    if let Err(e) = write_stdout_epipe_safe(&result.stdout) {
        write_stderr_safe(&format!("Stdout write error: {e}\n"));
        return ExitCode::from(1);
    }
    write_stderr_safe(&result.stderr);

    ExitCode::from((result.exit_code & 0xff) as u8)
}
