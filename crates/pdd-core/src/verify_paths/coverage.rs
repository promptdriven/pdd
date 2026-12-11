// Prompt: prompts/cli/prove.prompt.md

//! Shared test-command coverage analyzer for `verify.checks[]` / `verify.paths[]`.
//!
//! Used by both `pdd-prove` and `pdd-autopilot` so a `when` glob match on a no-op
//! (`true`, `echo`), lint/check-only (`cargo clippy`, `cargo check`, `cargo fmt`), or
//! target-filtered command (`cargo test --lib`, `cargo test --doc`, `cargo test --no-run`,
//! mismatched `--test <target>`) cannot falsely count as verifying changed test files.

fn normalize_repo_path(raw: &str) -> String {
    let trimmed = raw.trim().replace('\\', "/");
    trimmed.strip_prefix("./").unwrap_or(&trimmed).to_string()
}

/// Returns true when `path` is a Rust integration test file under `tests/` or `*/tests/`.
pub fn is_rust_integration_test_path(path: &str) -> bool {
    let norm = normalize_repo_path(path);
    let lower = norm.to_ascii_lowercase();
    if !lower.ends_with(".rs") {
        return false;
    }
    lower.starts_with("tests/") || lower.contains("/tests/")
}

/// Extracts the Cargo integration test target name (`--test <name>`) for a Rust integration
/// test file such as `tests/foo.rs`, `crates/x/tests/prove_v2.rs`, or `crates/x/tests/foo/main.rs`.
pub fn rust_integration_test_target_name(path: &str) -> Option<String> {
    if !is_rust_integration_test_path(path) {
        return None;
    }
    let norm = normalize_repo_path(path);
    let after_tests = if let Some(rest) = norm.strip_prefix("tests/") {
        rest
    } else if let Some((_, rest)) = norm.rsplit_once("/tests/") {
        rest
    } else {
        return None;
    };
    let mut segs = after_tests.split('/');
    let first = segs.next()?.trim();
    if first.is_empty() {
        return None;
    }
    if segs.next().is_none() {
        first
            .strip_suffix(".rs")
            .filter(|s| !s.is_empty())
            .map(String::from)
    } else {
        Some(first.to_string())
    }
}

/// Split a shell command string into top-level command segments (`&&`, `||`, `;`, `|`, newlines,
/// and subshell boundaries), preserving quoted strings and dropping redirections.
fn split_shell_segments(cmd: &str) -> Vec<Vec<String>> {
    let mut segments: Vec<Vec<String>> = Vec::new();
    let mut current: Vec<String> = Vec::new();
    let mut tok = String::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let chars: Vec<char> = cmd.chars().collect();
    let mut i = 0usize;

    let flush_tok = |tok: &mut String, current: &mut Vec<String>| {
        if !tok.is_empty() {
            current.push(std::mem::take(tok));
        }
    };
    let flush_seg =
        |tok: &mut String, current: &mut Vec<String>, segments: &mut Vec<Vec<String>>| {
            flush_tok(tok, current);
            if !current.is_empty() {
                segments.push(std::mem::take(current));
            }
        };

    while i < chars.len() {
        let ch = chars[i];
        if escaped {
            tok.push(ch);
            escaped = false;
            i += 1;
            continue;
        }
        if in_single {
            if ch == '\'' {
                in_single = false;
            } else {
                tok.push(ch);
            }
            i += 1;
            continue;
        }
        if in_double {
            if ch == '\\' && i + 1 < chars.len() {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            } else {
                tok.push(ch);
            }
            i += 1;
            continue;
        }

        match ch {
            '\\' => escaped = true,
            '\'' => in_single = true,
            '"' => in_double = true,
            '#' if tok.is_empty() => {
                while i < chars.len() && chars[i] != '\n' {
                    i += 1;
                }
                continue;
            }
            c if c == '\n' || c == ';' || c == '(' || c == ')' => {
                flush_seg(&mut tok, &mut current, &mut segments);
            }
            '&' if chars.get(i + 1) == Some(&'&') => {
                flush_seg(&mut tok, &mut current, &mut segments);
                i += 1;
            }
            '|' if chars.get(i + 1) == Some(&'|') => {
                flush_seg(&mut tok, &mut current, &mut segments);
                i += 1;
            }
            '|' => {
                flush_seg(&mut tok, &mut current, &mut segments);
            }
            c if c.is_whitespace() => {
                flush_tok(&mut tok, &mut current);
            }
            _ => tok.push(ch),
        }
        i += 1;
    }
    flush_seg(&mut tok, &mut current, &mut segments);

    // Strip shell redirections (`>/dev/null`, `2>&1`, `> file`, `< file`).
    segments
        .into_iter()
        .map(strip_redirections)
        .filter(|seg| !seg.is_empty())
        .collect()
}

fn strip_redirections(seg: Vec<String>) -> Vec<String> {
    let mut out = Vec::with_capacity(seg.len());
    let mut skip_next = false;
    for tok in seg {
        if skip_next {
            skip_next = false;
            continue;
        }
        if matches!(
            tok.as_str(),
            ">" | ">>" | "<" | "1>" | "1>>" | "2>" | "2>>" | "&>" | "&>>"
        ) {
            skip_next = true;
            continue;
        }
        if tok.starts_with('>')
            || tok.starts_with('<')
            || tok.starts_with("1>")
            || tok.starts_with("2>")
            || tok.starts_with("&>")
        {
            continue;
        }
        out.push(tok);
    }
    out
}

fn is_env_assignment(tok: &str) -> bool {
    let Some((key, _)) = tok.split_once('=') else {
        return false;
    };
    let mut chars = key.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn base_command_name(raw: &str) -> String {
    let norm = raw.replace('\\', "/");
    let leaf = norm.rsplit('/').next().unwrap_or(&norm);
    let lower = leaf.to_ascii_lowercase();
    lower
        .strip_suffix(".exe")
        .or_else(|| lower.strip_suffix(".cmd"))
        .or_else(|| lower.strip_suffix(".bat"))
        .unwrap_or(&lower)
        .to_string()
}

/// Strip leading `VAR=val` assignments and transparent runner wrappers (`env`, `npx`,
/// `uv run`, `poetry run`, `bundle exec`, `pnpm exec`, `yarn exec`, `time`, `timeout`, etc.).
fn unwrap_command(mut tokens: &[String]) -> Option<(String, &[String])> {
    for _ in 0..8 {
        while let Some(first) = tokens.first() {
            if is_env_assignment(first) {
                tokens = &tokens[1..];
            } else {
                break;
            }
        }
        let first = tokens.first()?;
        let bin = base_command_name(first);
        let rest = &tokens[1..];
        match bin.as_str() {
            "env" => {
                let mut i = 0;
                while i < rest.len() {
                    let t = &rest[i];
                    if t == "-u" || t == "--unset" || t == "-C" || t == "--chdir" {
                        i += 2;
                    } else if t.starts_with('-') || is_env_assignment(t) {
                        i += 1;
                    } else {
                        break;
                    }
                }
                tokens = &rest[i.min(rest.len())..];
            }
            "time" | "nice" | "nohup" | "exec" | "command" => {
                let mut i = 0;
                while i < rest.len() && rest[i].starts_with('-') {
                    if matches!(rest[i].as_str(), "-n") {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                tokens = &rest[i.min(rest.len())..];
            }
            "timeout" => {
                let mut i = 0;
                while i < rest.len() && rest[i].starts_with('-') {
                    if matches!(rest[i].as_str(), "-k" | "-s" | "--signal" | "--kill-after") {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                // Skip duration argument.
                if i < rest.len() {
                    i += 1;
                }
                tokens = &rest[i.min(rest.len())..];
            }
            "npx" | "bunx" => {
                let mut i = 0;
                while i < rest.len() && rest[i].starts_with('-') {
                    if matches!(rest[i].as_str(), "-p" | "--package" | "-c" | "--call") {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                tokens = &rest[i.min(rest.len())..];
            }
            "uv" | "poetry" | "pipenv" | "pdm" | "hatch" | "rye"
                if rest.first().map(String::as_str) == Some("run") =>
            {
                let mut i = 1;
                while i < rest.len() && rest[i].starts_with('-') {
                    if matches!(
                        rest[i].as_str(),
                        "--with" | "--python" | "-p" | "--directory" | "--project"
                    ) {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                tokens = &rest[i.min(rest.len())..];
            }
            "bundle" | "pnpm" | "yarn" if rest.first().map(String::as_str) == Some("exec") => {
                tokens = &rest[1..];
            }
            _ => return Some((bin, rest)),
        }
    }
    tokens.first().map(|f| (base_command_name(f), &tokens[1..]))
}

fn is_obviously_non_test_command(bin: &str) -> bool {
    matches!(
        bin,
        "true"
            | "false"
            | ":"
            | "echo"
            | "printf"
            | "pwd"
            | "ls"
            | "cat"
            | "head"
            | "tail"
            | "exit"
            | "test"
            | "["
            | "[["
            | "cd"
            | "export"
            | "set"
            | "unset"
            | "touch"
            | "mkdir"
            | "rm"
            | "cp"
            | "mv"
            | "sleep"
            | "date"
            | "uname"
            | "whoami"
            | "which"
            | "type"
            | "grep"
            | "rg"
            | "sed"
            | "awk"
            | "find"
            | "git"
            | "wc"
            | "sort"
            | "uniq"
            | "diff"
            | "cmp"
            | "stat"
            | "eslint"
            | "prettier"
            | "tsc"
            | "biome"
            | "oxlint"
            | "stylelint"
            | "ruff"
            | "flake8"
            | "black"
            | "isort"
            | "mypy"
            | "pyright"
            | "pylint"
            | "bandit"
            | "rustfmt"
            | "rustc"
            | "gofmt"
            | "golangci-lint"
            | "staticcheck"
            | "shellcheck"
            | "hadolint"
            | "clippy-driver"
            | "deslop-please"
            | "actionlint"
    )
}

fn cargo_command_covers(args: &[String], test_file: Option<&str>) -> bool {
    let mut idx = 0;
    if args.get(idx).is_some_and(|a| a.starts_with('+')) {
        idx += 1;
    }
    let Some(sub) = args.get(idx).map(String::as_str) else {
        return false;
    };
    let flag_start = if sub == "test" {
        idx + 1
    } else if sub == "nextest" && args.get(idx + 1).map(String::as_str) == Some("run") {
        idx + 2
    } else {
        return false;
    };

    let mut has_no_run = false;
    let mut has_lib = false;
    let mut has_doc = false;
    let mut has_bins = false;
    let mut has_examples = false;
    let mut has_benches = false;
    let mut has_all_tests = false;
    let mut specific_tests: Vec<&str> = Vec::new();

    let mut i = flag_start;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--" {
            break;
        }
        match a {
            "--no-run" => has_no_run = true,
            "--lib" => has_lib = true,
            "--doc" => has_doc = true,
            "--bins" => has_bins = true,
            "--bin" => {
                has_bins = true;
                i += 1;
            }
            "--examples" => has_examples = true,
            "--example" => {
                has_examples = true;
                i += 1;
            }
            "--benches" => has_benches = true,
            "--bench" => {
                has_benches = true;
                i += 1;
            }
            "--tests" | "--all-targets" => has_all_tests = true,
            "--test" => {
                if let Some(name) = args.get(i + 1) {
                    specific_tests.push(name.as_str());
                }
                i += 1;
            }
            other if other.starts_with("--test=") => {
                specific_tests.push(&other["--test=".len()..]);
            }
            other if other.starts_with("--bin=") => has_bins = true,
            other if other.starts_with("--example=") => has_examples = true,
            other if other.starts_with("--bench=") => has_benches = true,
            _ => {}
        }
        i += 1;
    }

    if has_no_run {
        return false;
    }

    let Some(tf) = test_file else {
        return true;
    };
    let tf_norm = normalize_repo_path(tf);
    if !tf_norm.to_ascii_lowercase().ends_with(".rs") {
        return false;
    }

    let target_filtered =
        has_lib || has_doc || has_bins || has_examples || has_benches || !specific_tests.is_empty();

    if is_rust_integration_test_path(&tf_norm) {
        if has_all_tests {
            return true;
        }
        if !specific_tests.is_empty() {
            return rust_integration_test_target_name(&tf_norm)
                .is_some_and(|stem| specific_tests.iter().any(|t| *t == stem));
        }
        !target_filtered
    } else {
        // Non-integration `.rs` test file (e.g. colocated `src/foo_test.rs`).
        if has_all_tests || has_lib {
            return true;
        }
        if has_doc || !specific_tests.is_empty() || has_examples || has_benches {
            return false;
        }
        true
    }
}

fn path_matches_target(test_file: &str, target_raw: &str) -> bool {
    let tf = normalize_repo_path(test_file);
    let target_base = target_raw.split("::").next().unwrap_or(target_raw);
    let target = normalize_repo_path(target_base);
    if target.is_empty() {
        return false;
    }
    if tf == target || tf.ends_with(&format!("/{target}")) {
        return true;
    }
    if target.ends_with('/') {
        return tf.starts_with(&target);
    }
    // Directory prefix check (e.g. `tests` covering `tests/test_app.py`).
    if !target.contains('.') && tf.starts_with(&format!("{target}/")) {
        return true;
    }
    false
}

fn looks_like_specific_file_arg(arg: &str) -> bool {
    let base = arg.split("::").next().unwrap_or(arg);
    if base.contains('*') || base.contains('?') || base.contains('[') || base.ends_with('/') {
        return false;
    }
    let leaf = base.rsplit('/').next().unwrap_or(base);
    let lower = leaf.to_ascii_lowercase();
    [
        ".py", ".js", ".mjs", ".cjs", ".ts", ".tsx", ".jsx", ".sh", ".rb", ".go", ".rs", ".java",
        ".kt", ".swift",
    ]
    .iter()
    .any(|ext| lower.ends_with(ext))
}

fn script_name_is_test_runner(path: &str) -> bool {
    let lower = normalize_repo_path(path).to_ascii_lowercase();
    let leaf = lower.rsplit('/').next().unwrap_or(&lower);
    if leaf.contains("lint")
        || leaf.contains("fmt")
        || leaf.contains("format")
        || leaf.contains("noop")
        || leaf.contains("no-op")
    {
        return false;
    }
    [
        "test", "spec", "prove", "verify", "e2e", "smoke", "check", "suite",
    ]
    .iter()
    .any(|kw| leaf.contains(kw))
}

fn looks_like_individual_test_file(path: &str) -> bool {
    let lower = normalize_repo_path(path).to_ascii_lowercase();
    let leaf = lower.rsplit('/').next().unwrap_or(&lower);
    let in_tests_dir = lower.starts_with("tests/")
        || lower.starts_with("test/")
        || lower.contains("/tests/")
        || lower.contains("/test/");
    if !in_tests_dir {
        return false;
    }
    // Generic runner scripts inside tests/ (e.g. `tests/run.sh`, `tests/run_tests.sh`)
    // can run the whole test directory; individual `test_*` / `*_test.*` / `*.test.*`
    // files only execute themselves.
    leaf.starts_with("test_")
        || leaf.starts_with("test-")
        || leaf.contains("_test.")
        || leaf.contains("-test.")
        || leaf.contains(".test.")
        || leaf.contains(".spec.")
}

fn script_invocation_covers(script_path: &str, test_file: Option<&str>) -> bool {
    let norm = normalize_repo_path(script_path);
    if norm.is_empty() || norm == "/dev/null" {
        return false;
    }
    if let Some(tf) = test_file {
        if path_matches_target(tf, &norm) {
            return true;
        }
        if looks_like_individual_test_file(&norm) {
            return false;
        }
    }
    script_name_is_test_runner(&norm)
}

fn package_script_is_test(script_name: &str) -> bool {
    let lower = script_name.trim().to_ascii_lowercase();
    if lower.is_empty() {
        return false;
    }
    if matches!(
        lower.as_str(),
        "lint"
            | "fmt"
            | "format"
            | "build"
            | "compile"
            | "typecheck"
            | "type-check"
            | "check"
            | "clean"
            | "dev"
            | "start"
            | "docs"
            | "draw"
    ) {
        return false;
    }
    [
        "test",
        "spec",
        "e2e",
        "vitest",
        "jest",
        "mocha",
        "pytest",
        "prove",
        "playwright",
        "cypress",
        "smoke",
        "integration",
        "unit",
    ]
    .iter()
    .any(|kw| lower.contains(kw))
}

fn pytest_command_covers(args: &[String], test_file: Option<&str>) -> bool {
    let mut targets: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if matches!(a, "--collect-only" | "--co") {
            return false;
        }
        if matches!(
            a,
            "-k" | "-m"
                | "-c"
                | "-o"
                | "-p"
                | "-n"
                | "--rootdir"
                | "--junitxml"
                | "--ignore"
                | "--deselect"
                | "--maxfail"
                | "--confcutdir"
                | "--basetemp"
        ) {
            i += 2;
            continue;
        }
        if !a.starts_with('-') {
            targets.push(a);
        }
        i += 1;
    }

    let Some(tf) = test_file else {
        return true;
    };
    let lower_tf = tf.to_ascii_lowercase();
    if lower_tf.ends_with(".rs")
        || lower_tf.ends_with(".go")
        || lower_tf.ends_with(".js")
        || lower_tf.ends_with(".mjs")
        || lower_tf.ends_with(".cjs")
        || lower_tf.ends_with(".ts")
        || lower_tf.ends_with(".tsx")
    {
        return false;
    }
    if targets.is_empty() {
        return true;
    }
    let all_specific_files = targets.iter().all(|t| looks_like_specific_file_arg(t));
    if all_specific_files {
        targets.iter().any(|t| path_matches_target(tf, t))
    } else {
        true
    }
}

fn node_test_command_covers(args: &[String], test_file: Option<&str>) -> bool {
    let mut targets: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if matches!(
            a,
            "--test-name-pattern"
                | "--test-reporter"
                | "--test-reporter-destination"
                | "--test-shard"
                | "--import"
                | "-r"
                | "--require"
                | "--loader"
                | "--conditions"
                | "-C"
        ) {
            i += 2;
            continue;
        }
        if !a.starts_with('-') {
            targets.push(a);
        }
        i += 1;
    }

    let Some(tf) = test_file else {
        return true;
    };
    let lower_tf = tf.to_ascii_lowercase();
    if lower_tf.ends_with(".rs") || lower_tf.ends_with(".py") || lower_tf.ends_with(".go") {
        return false;
    }
    if targets.is_empty() {
        return true;
    }
    let all_specific_files = targets.iter().all(|t| looks_like_specific_file_arg(t));
    if all_specific_files {
        targets.iter().any(|t| path_matches_target(tf, t))
    } else {
        true
    }
}

fn segment_covers(seg: &[String], test_file: Option<&str>, depth: usize) -> bool {
    if depth > 4 {
        return false;
    }
    let Some((bin, args)) = unwrap_command(seg) else {
        return false;
    };
    if is_obviously_non_test_command(&bin) {
        return false;
    }

    match bin.as_str() {
        "cargo" => cargo_command_covers(args, test_file),
        "pytest" | "py.test" => pytest_command_covers(args, test_file),
        "unittest" | "tox" | "nox" => test_file.is_none_or(|tf| {
            let l = tf.to_ascii_lowercase();
            !(l.ends_with(".rs") || l.ends_with(".go") || l.ends_with(".mjs") || l.ends_with(".ts"))
        }),
        "python" | "python3" | "py" => {
            let mut i = 0;
            while i < args.len() {
                match args[i].as_str() {
                    "-m" => {
                        let Some(module) = args.get(i + 1).map(String::as_str) else {
                            return false;
                        };
                        let mod_rest = &args[(i + 2).min(args.len())..];
                        return match module {
                            "pytest" => pytest_command_covers(mod_rest, test_file),
                            "unittest" | "nose" | "nose2" | "behave" | "ward" | "green" => {
                                test_file.is_none_or(|tf| {
                                    let l = tf.to_ascii_lowercase();
                                    !(l.ends_with(".rs")
                                        || l.ends_with(".go")
                                        || l.ends_with(".mjs")
                                        || l.ends_with(".ts"))
                                })
                            }
                            _ => false,
                        };
                    }
                    "-c" => return false,
                    a if a.starts_with('-') => {
                        if matches!(a, "-W" | "-X") {
                            i += 2;
                        } else {
                            i += 1;
                        }
                    }
                    script => return script_invocation_covers(script, test_file),
                }
            }
            false
        }
        "node" | "nodejs" | "tsx" | "ts-node" => {
            if args.iter().any(|a| a == "--test") {
                return node_test_command_covers(args, test_file);
            }
            let mut i = 0;
            while i < args.len() {
                match args[i].as_str() {
                    "-e" | "--eval" | "-p" | "--print" => return false,
                    a if a.starts_with('-') => {
                        if matches!(a, "-r" | "--require" | "--import" | "--loader") {
                            i += 2;
                        } else {
                            i += 1;
                        }
                    }
                    script => return script_invocation_covers(script, test_file),
                }
            }
            false
        }
        "npm" | "pnpm" | "yarn" | "bun" => {
            let Some(sub) = args.first().map(String::as_str) else {
                return false;
            };
            match sub {
                "test" | "t" => true,
                "run" | "run-script" => args
                    .get(1)
                    .is_some_and(|script| package_script_is_test(script)),
                other if matches!(bin.as_str(), "pnpm" | "yarn") => package_script_is_test(other),
                _ => false,
            }
        }
        "vitest" | "jest" | "mocha" | "ava" | "tap" | "uvu" | "karma" | "jasmine" => test_file
            .is_none_or(|tf| {
                let l = tf.to_ascii_lowercase();
                !(l.ends_with(".rs") || l.ends_with(".py") || l.ends_with(".go"))
            }),
        "playwright" => {
            args.first().map(String::as_str) == Some("test")
                && test_file.is_none_or(|tf| !tf.to_ascii_lowercase().ends_with(".rs"))
        }
        "cypress" => {
            args.first().map(String::as_str) == Some("run")
                && test_file.is_none_or(|tf| !tf.to_ascii_lowercase().ends_with(".rs"))
        }
        "go" => {
            if args.first().map(String::as_str) != Some("test") {
                return false;
            }
            if args[1..].iter().any(|a| a == "-c") {
                return false;
            }
            test_file.is_none_or(|tf| {
                let l = tf.to_ascii_lowercase();
                !(l.ends_with(".rs") || l.ends_with(".py") || l.ends_with(".mjs"))
            })
        }
        "swift" => {
            args.first().map(String::as_str) == Some("test")
                && test_file.is_none_or(|tf| !tf.to_ascii_lowercase().ends_with(".rs"))
        }
        "rspec" | "minitest" | "phpunit" | "pest" | "ctest" | "bats" => true,
        "rake" | "rails" => args
            .iter()
            .any(|a| !a.starts_with('-') && package_script_is_test(a)),
        "ruby" => {
            let mut i = 0;
            while i < args.len() {
                match args[i].as_str() {
                    "-e" => return false,
                    a if a.starts_with('-') => {
                        if matches!(a, "-I" | "-r") {
                            i += 2;
                        } else {
                            i += 1;
                        }
                    }
                    script => return script_invocation_covers(script, test_file),
                }
            }
            false
        }
        "mvn" | "mvnw" | "gradle" | "gradlew" | "sbt" => args.iter().any(|a| {
            let l = a.to_ascii_lowercase();
            !l.starts_with('-')
                && (l.contains("test")
                    || l.contains("verify")
                    || l == "check"
                    || l.ends_with(":check"))
        }),
        "dotnet" | "mix" | "dart" | "flutter" => args.first().map(String::as_str) == Some("test"),
        "zig" => {
            args.first().map(String::as_str) == Some("test")
                || (args.first().map(String::as_str) == Some("build")
                    && args.get(1).map(String::as_str) == Some("test"))
        }
        "make" | "gmake" | "just" => args.iter().any(|a| {
            !a.starts_with('-')
                && !is_env_assignment(a)
                && (package_script_is_test(a) || a.eq_ignore_ascii_case("check"))
        }),
        "pdd" => matches!(args.first().map(String::as_str), Some("test" | "prove")),
        "sh" | "bash" | "zsh" | "dash" | "ash" | "ksh" => {
            let mut i = 0;
            while i < args.len() {
                let a = args[i].as_str();
                if a == "-c" || a == "-lc" || a == "-ec" {
                    let Some(inner) = args.get(i + 1) else {
                        return false;
                    };
                    return command_covers_impl(inner, test_file, depth + 1);
                }
                if a.starts_with('-') {
                    i += 1;
                    continue;
                }
                return script_invocation_covers(a, test_file);
            }
            false
        }
        "cmd" => {
            let mut i = 0;
            while i < args.len() {
                if args[i].eq_ignore_ascii_case("/c") {
                    let inner = args[(i + 1).min(args.len())..].join(" ");
                    return command_covers_impl(&inner, test_file, depth + 1);
                }
                i += 1;
            }
            false
        }
        _ => {
            // Direct script path invocation such as `./scripts/test.sh` or `tests/check.sh`.
            if let Some(raw_bin) = seg.iter().find(|t| !is_env_assignment(t)) {
                if raw_bin.contains('/') || raw_bin.contains('\\') {
                    return script_invocation_covers(raw_bin, test_file);
                }
            }
            false
        }
    }
}

fn command_covers_impl(run_cmd: &str, test_file: Option<&str>, depth: usize) -> bool {
    let trimmed = run_cmd.trim();
    if trimmed.is_empty() {
        return false;
    }
    split_shell_segments(trimmed)
        .iter()
        .any(|seg| segment_covers(seg, test_file, depth))
}

/// Returns true when `run_cmd` executes at least one substantive test runner command
/// (not a no-op like `true`/`echo` and not a lint/format/check-only command).
pub fn is_substantive_test_check_command(run_cmd: &str) -> bool {
    command_covers_impl(run_cmd, None, 0)
}

/// Returns true when `run_cmd` executes a substantive test runner capable of running `test_file`.
///
/// Rejects no-op commands (`true`, `echo`), lint/format/build commands (`cargo clippy`,
/// `cargo check`, `cargo fmt`), compile-only/collect-only flags (`cargo test --no-run`,
/// `pytest --collect-only`), `--lib`-only or `--doc`-only Cargo runs for Rust integration
/// tests (`tests/*.rs`, `crates/*/tests/*.rs`), and mismatched explicit `--test <target>`
/// or explicit single-file test filters.
pub fn check_command_covers_test_file(run_cmd: &str, test_file: &str) -> bool {
    command_covers_impl(run_cmd, Some(test_file), 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_noop_and_non_test_commands() {
        for cmd in [
            "",
            "true",
            ":",
            "echo ok",
            "echo ok && true",
            "sh -c 'true'",
            "cargo fmt --check",
            "cargo check --workspace --tests",
            "cargo clippy --workspace --all-targets -- -D warnings",
            "cargo build --tests",
            "cargo test --no-run",
            "cargo test --workspace --no-run",
            "eslint src/",
            "ruff check .",
            "mypy src/",
            "tsc --noEmit",
            "npm run lint",
            "npm run build",
            "pytest --collect-only",
            "go vet ./...",
            "go test -c ./...",
            "pdd lint --diff main",
        ] {
            assert!(
                !is_substantive_test_check_command(cmd),
                "expected non-test command to be rejected: {cmd}"
            );
            assert!(
                !check_command_covers_test_file(cmd, "tests/test_app.py"),
                "expected non-test command not to cover tests/test_app.py: {cmd}"
            );
            assert!(
                !check_command_covers_test_file(cmd, "crates/demo/tests/integration.rs"),
                "expected non-test command not to cover integration.rs: {cmd}"
            );
        }
    }

    #[test]
    fn cargo_test_target_filters_respect_rust_integration_tests() {
        let integ = "crates/pdd-prove/tests/prove_v2.rs";
        let unit = "crates/pdd-prove/src/runner_test.rs";

        // `--lib` and `--doc` do NOT cover integration tests under `tests/`.
        assert!(!check_command_covers_test_file(
            "cargo test --locked --workspace --lib",
            integ
        ));
        assert!(!check_command_covers_test_file("cargo test --doc", integ));
        assert!(!check_command_covers_test_file("cargo test --bins", integ));
        assert!(!check_command_covers_test_file(
            "cargo test --locked -p pdd-prove --test other_suite",
            integ
        ));
        assert!(!check_command_covers_test_file("cargo test --doc", unit));
        assert!(!check_command_covers_test_file(
            "cargo test --locked --workspace",
            "tests/test_app.py"
        ));

        // Full workspace, crate test, `--tests`, `--all-targets`, and matching `--test` DO cover.
        assert!(check_command_covers_test_file(
            "cargo test --locked --workspace",
            integ
        ));
        assert!(check_command_covers_test_file(
            "cargo test --locked -p pdd-prove",
            integ
        ));
        assert!(check_command_covers_test_file(
            "cargo test --locked -p pdd-prove --test prove_v2",
            integ
        ));
        assert!(check_command_covers_test_file(
            "cargo test --locked --workspace --lib --tests",
            integ
        ));
        assert!(check_command_covers_test_file(
            "cargo test --locked --workspace --all-targets",
            integ
        ));
        assert!(check_command_covers_test_file(
            "cargo test --locked --workspace --lib",
            unit
        ));
    }

    #[test]
    fn accepts_real_polyglot_test_runners_and_checks_explicit_file_targets() {
        assert!(check_command_covers_test_file(
            "pytest",
            "tests/test_app.py"
        ));
        assert!(check_command_covers_test_file(
            "PYTHONPATH=src .venv/bin/pytest -q tests/test_app.py",
            "tests/test_app.py"
        ));
        assert!(!check_command_covers_test_file(
            "pytest -q tests/test_other.py",
            "tests/test_app.py"
        ));
        assert!(check_command_covers_test_file(
            "python3 -m unittest discover -s tests",
            "tests/test_app.py"
        ));
        assert!(check_command_covers_test_file(
            "node --test test/client-jit-host.test.mjs test/client-jit-host.formal.test.mjs",
            "test/client-jit-host.test.mjs"
        ));
        assert!(!check_command_covers_test_file(
            "node --test test/client-jit-host.test.mjs",
            "test/other.test.mjs"
        ));
        assert!(check_command_covers_test_file(
            "npm run test:tooling",
            "test/skills.test.mjs"
        ));
        assert!(check_command_covers_test_file(
            "npm test",
            "crates/pdd-prove/tests/prove_v2.rs"
        ));
        assert!(check_command_covers_test_file(
            "sh scripts/test.sh",
            "tests/test_app.py"
        ));
        assert!(check_command_covers_test_file(
            "sh tests/test_app.sh",
            "tests/test_app.sh"
        ));
        assert!(!check_command_covers_test_file(
            "sh tests/test_other.sh",
            "tests/test_app.sh"
        ));
        assert!(check_command_covers_test_file(
            "go test ./...",
            "pkg/calc/calc_test.go"
        ));
    }
}
