use super::subprocess::shell_words;
use super::*;

#[test]
fn python_string_scanning_preserves_utf8_and_following_import() {
    let repo_set = HashSet::from(["target.py".to_string(), "ignored.py".to_string()]);
    for delimiter in ["\"\"\"", "'''", "\"", "'"] {
        for value in ["— → ✓ ≤", r"\— → ✓ ≤", "é 🐍"] {
            let value = if delimiter.len() == 3 {
                format!("{value}\nimport ignored\n")
            } else {
                value.to_string()
            };
            let source = format!("{delimiter}{value}{delimiter}\nimport target\n");
            let lexed = lex_python_source(&source);

            assert_eq!(lexed.strings, [value], "{source}");
            assert_eq!(
                resolve_python_production_imports(
                    Path::new("."),
                    "tests/test_formal_example.py",
                    &lexed,
                    &repo_set,
                ),
                ["target.py"],
                "{source}"
            );
        }
    }
}

fn subprocess_targets(file_path: &str, source: &str) -> Vec<String> {
    let repo_set = HashSet::from([
        "src/calc/core.py".to_string(),
        "tests/test_formal_cli.py".to_string(),
    ]);
    let lexed = match detect_language(file_path) {
        "python" => lex_python_source(source),
        lang => lex_c_style_source(source, lang == "rust", lang == "go"),
    };
    resolve_subprocess_production_targets(file_path, &lexed, &repo_set)
}

fn assert_binds(file_path: &str, source: &str) {
    assert_eq!(
        subprocess_targets(file_path, source),
        ["src/calc/core.py"],
        "{file_path}:\n{source}"
    );
}

fn assert_unbound(file_path: &str, source: &str) {
    assert!(
        subprocess_targets(file_path, source).is_empty(),
        "{file_path}:\n{source}"
    );
}

#[test]
fn rust_raw_strings_and_go_backtick_strings_bind_subprocess_paths() {
    assert_binds(
        "tests/core_formal.rs",
        "fn t() { Command::new(\"python3\").arg(r\"src/calc/core.py\").status(); }\n",
    );
    assert_binds(
        "tests/core_formal.rs",
        "fn t() { Command::new(\"python3\").args([r#\"src/calc/core.py\"#]).status(); }\n",
    );
    assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let script = r##\"src/calc/core.py\"##;\n    Command::new(\"python3\").arg(script).status();\n}\n",
        );
    assert_binds(
        "core_formal_test.go",
        "func TestCore(t *testing.T) {\n\texec.Command(\"python3\", `src/calc/core.py`).Run()\n}\n",
    );
    assert_binds(
            "core_formal_test.go",
            "func TestCore(t *testing.T) {\n\targs := []string{`src/calc/core.py`}\n\texec.CommandContext(ctx, \"python3\", args...).Run()\n}\n",
        );
    // A raw string that spans lines is still one literal, not code.
    let lexed = lex_c_style_source("let s = r#\"a\n\"b\"#; x", true, false);
    assert_eq!(lexed.strings, ["a\n\"b"]);
}

#[test]
fn subprocess_options_and_unrelated_literals_never_bind() {
    assert_unbound(
            "tests/test_formal_opts.py",
            "import subprocess\nsubprocess.run(['echo', 'ok'], cwd='src/calc/core.py', env={'P': 'src/calc/core.py'}, stdin=open('src/calc/core.py'))\n",
        );
    assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    Command::new(\"echo\").env(\"P\", \"src/calc/core.py\").current_dir(\"src/calc/core.py\").arg(\"ok\").status().expect(\"src/calc/core.py\");\n}\n",
        );
    assert_unbound(
            "tests/core.formal.test.mjs",
            "import { spawnSync, execSync } from 'node:child_process';\nspawnSync('echo', ['ok'], { cwd: 'src/calc/core.py', env: { P: 'src/calc/core.py' } });\nexecSync('echo ok', { cwd: 'src/calc/core.py' });\n",
        );
    assert_unbound(
            "core_formal_test.go",
            "func TestCore(t *testing.T) {\n\tcmd := exec.Command(\"echo\", \"ok\")\n\tcmd.Dir = \"src/calc/core.py\"\n\tcmd.Run()\n}\n",
        );
    // The same literals as the command do bind.
    assert_binds(
        "tests/test_formal_opts.py",
        "import subprocess\nsubprocess.run(args=['python3', 'src/calc/core.py'], cwd='.')\n",
    );
    assert_binds(
            "tests/core.formal.test.mjs",
            "const { spawnSync } = require('child_process');\nspawnSync('python3', ['src/calc/core.py'], { cwd: '.' });\n",
        );
}

#[test]
fn subprocess_variables_use_only_the_definition_in_scope_before_the_call() {
    // A later assignment does not change what the call ran.
    assert_unbound(
            "tests/test_formal_later.py",
            "import subprocess\nCMD = ['echo', 'ok']\nsubprocess.run(CMD)\nCMD = ['python3', 'src/calc/core.py']\n",
        );
    // A definition in another function is not visible.
    assert_unbound(
            "tests/test_formal_scope.py",
            "import subprocess\ndef helper():\n    cmd = ['python3', 'src/calc/core.py']\n    return cmd\n\ndef test_x():\n    subprocess.run(cmd)\n",
        );
    // Module-level and same-function definitions are visible, also past an `if` block.
    assert_binds(
            "tests/test_formal_scope.py",
            "import subprocess\ndef test_x():\n    if True:\n        cmd = ['python3', 'src/calc/core.py']\n    subprocess.run(cmd)\n",
        );
    // Rust shadowing: the nearest earlier `let` wins, and it may use the shadowed value.
    assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"src/calc/core.py\";\n    let script = \"README.md\";\n    Command::new(\"python3\").arg(script).status();\n}\n",
        );
    assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"src/calc\";\n    let script = Path::new(script).join(\"core.py\");\n    Command::new(\"python3\").arg(&script).status();\n}\n",
        );
    // A `let` inside a closed block is out of scope at the call.
    assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"README.md\";\n    {\n        let script = \"src/calc/core.py\";\n    }\n    Command::new(\"python3\").arg(script).status();\n}\n",
        );
    // A keyword argument is not an assignment.
    assert_unbound(
        "tests/test_formal_kw.py",
        "import subprocess\nrun(cmd='src/calc/core.py')\nsubprocess.run(cmd)\n",
    );
}

#[test]
fn subprocess_paths_join_only_inside_one_path_expression() {
    assert_unbound(
        "tests/core_formal.rs",
        "fn t() { Command::new(\"python3\").arg(\"src\").arg(\"calc/core.py\").status(); }\n",
    );
    assert_unbound(
        "tests/test_formal_split.py",
        "import subprocess\nsubprocess.run(['python3', 'src', 'calc', 'core.py'])\n",
    );
    assert_unbound(
        "tests/core.formal.test.mjs",
        "import { execFileSync } from 'child_process';\nexecFileSync('src', ['calc/core.py']);\n",
    );
    assert_unbound(
        "core_formal_test.go",
        "func TestCore(t *testing.T) {\n\texec.Command(\"src/calc\", \"core.py\").Run()\n}\n",
    );
    for (file, source) in [
            (
                "tests/test_formal_join.py",
                "import os, subprocess\nsubprocess.run(['python3', os.path.join(os.path.dirname(__file__), '..', 'src', 'calc', 'core.py')])\n",
            ),
            (
                "tests/test_formal_join.py",
                "import subprocess, sys\nfrom pathlib import Path\nROOT = Path(__file__).resolve().parent.parent\nsubprocess.run([sys.executable, str(ROOT / 'src' / 'calc' / 'core.py')])\n",
            ),
            (
                "tests/test_formal_join.py",
                "import subprocess\nsubprocess.run('python3 ' 'src/calc/core.py', shell=True)\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst script = path.join(__dirname, '..', 'src', 'calc', 'core.py');\nexecFileSync('python3', [script]);\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import * as cp from 'child_process';\ncp.execFileSync('python3', ['src/calc/' + 'core.py']);\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() { Command::new(\"python3\").arg(PathBuf::from(\"src\").join(\"calc\").join(\"core.py\")).status(); }\n",
            ),
            (
                "core_formal_test.go",
                "func TestCore(t *testing.T) {\n\texec.Command(\"python3\", filepath.Join(\"src\", \"calc\", \"core.py\")).Run()\n}\n",
            ),
        ] {
            assert_binds(file, source);
        }
    // An unknown segment after a known one is not skipped over.
    assert_unbound(
            "tests/test_formal_join.py",
            "import os, subprocess\nsubprocess.run(['python3', os.path.join('src', name, 'calc', 'core.py')])\n",
        );
}

#[test]
fn non_ascii_identifiers_never_split_a_utf8_character() {
    // #1: stepping one byte past `é` used to panic in the middle of the character.
    assert_unbound(
        "tests/core_formal.rs",
        "fn t() { Command::new(\"python3\").arg(café()).status(); }\n",
    );
    assert_unbound(
        "tests/core_formal.rs",
        "fn t() { Command::new(\"python3\").arg(naïve.to_string()).arg(ü).status(); }\n",
    );
    assert_unbound(
        "tests/test_formal_utf8.py",
        "import subprocess\nsubprocess.run(['python3', café(), données])\n",
    );
    // A known argv item next to a non-ASCII call still binds.
    assert_binds(
        "tests/test_formal_utf8.py",
        "import subprocess\nsubprocess.run([café(), 'src/calc/core.py'])\n",
    );
    assert_binds(
            "tests/core.formal.test.mjs",
            "import { spawnSync } from 'child_process';\nspawnSync('python3', ['src/calc/core.py', ñandú()]);\n",
        );
}

#[test]
fn parameters_and_loop_variables_shadow_outer_definitions() {
    // #2: a parameter, loop variable or pattern binding hides the outer `cmd`.
    for (file, source) in [
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\n\ndef test_x(cmd):\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\n\ndef test_x(\n    tmp_path,\n    cmd=None,\n):\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nrun = lambda cmd: subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nfor cmd in [['echo', 'ok']]:\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nout = [subprocess.run(cmd) for cmd in [['echo', 'ok']]]\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nwith open('x') as cmd:\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/core_formal.rs",
                "const CMD: &str = \"src/calc/core.py\";\nfn run(CMD: &str) {\n    Command::new(\"python3\").arg(CMD).status();\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    let run = |cmd: &str| Command::new(\"python3\").arg(cmd).status();\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    for cmd in [\"README.md\"] {\n        Command::new(\"python3\").arg(cmd).status();\n    }\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    if let Some(cmd) = other() {\n        Command::new(\"python3\").arg(cmd).status();\n    }\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    let (a, cmd) = pair();\n    Command::new(\"python3\").arg(cmd).status();\n}\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst cmd = 'src/calc/core.py';\nfunction run(cmd) {\n  execFileSync('python3', [cmd]);\n}\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst cmd = 'src/calc/core.py';\nconst run = (cmd) => execFileSync('python3', [cmd]);\nconst run2 = cmd => execFileSync('python3', [cmd]);\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst cmd = 'src/calc/core.py';\nfor (const cmd of ['README.md']) {\n  execFileSync('python3', [cmd]);\n}\n",
            ),
            (
                "core_formal_test.go",
                "var cmd = \"src/calc/core.py\"\nfunc run(cmd string) {\n\texec.Command(\"python3\", cmd).Run()\n}\n",
            ),
        ] {
            assert_unbound(file, source);
        }
    // An assignment inside the function after the parameter still binds, and the outer
    // value is visible again once the loop or closure has ended.
    assert_binds(
            "tests/test_formal_param.py",
            "import subprocess\n\ndef test_x(cmd):\n    cmd = ['python3', 'src/calc/core.py']\n    subprocess.run(cmd)\n",
        );
    assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let cmd = \"src/calc/core.py\";\n    for cmd in [\"README.md\"] {\n        drop(cmd);\n    }\n    Command::new(\"python3\").arg(cmd).status();\n}\n",
        );
    assert_binds(
            "tests/test_formal_param.py",
            "import subprocess\ncmd = ['python3', 'src/calc/core.py']\n\ndef helper(cmd):\n    return cmd\n\ndef test_x():\n    subprocess.run(cmd)\n",
        );
}

#[test]
fn js_calls_count_only_when_bound_to_child_process() {
    // #3a: a local function or method named like a `child_process` call never binds.
    for source in [
        "function spawn(cmd, args) {}\nspawn('python3', ['src/calc/core.py']);\n",
        "const execFileSync = (c, a) => a;\nexecFileSync('python3', ['src/calc/core.py']);\n",
        "import { spawn } from './stubs.mjs';\nspawn('python3', ['src/calc/core.py']);\n",
        "import { spawn } from 'child_process';\nrunner.spawn('python3', ['src/calc/core.py']);\n",
        "const cp = require('./fake_cp');\ncp.spawnSync('python3', ['src/calc/core.py']);\n",
        "import type { spawn } from 'child_process';\nspawn('python3', ['src/calc/core.py']);\n",
    ] {
        assert_unbound("tests/core.formal.test.mjs", source);
    }
    for source in [
            "import { spawn } from 'child_process';\nspawn('python3', ['src/calc/core.py']);\n",
            "import { spawnSync as run } from 'node:child_process';\nrun('python3', ['src/calc/core.py']);\n",
            "const { execFileSync: efs } = require('child_process');\nefs('python3', ['src/calc/core.py']);\n",
            "import * as cp from 'node:child_process';\ncp.spawn('python3', ['src/calc/core.py']);\n",
            "import child_process from 'child_process';\nchild_process.execFile('python3', ['src/calc/core.py']);\n",
            "const cp = require('child_process');\ncp.execSync('python3 src/calc/core.py');\n",
            "require('child_process').spawnSync('python3', ['src/calc/core.py']);\n",
        ] {
            assert_binds("tests/core.formal.test.mjs", source);
        }
}

#[test]
fn rust_command_variables_collect_later_arg_calls() {
    // #3b: arguments added to a `Command` held in a variable count.
    assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    cmd.arg(\"src/calc/core.py\");\n    cmd.status();\n}\n",
        );
    assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = std::process::Command::new(\"python3\");\n    cmd.arg(\"-u\").args([\"src/calc/core.py\"]);\n    cmd.status();\n}\n",
        );
    assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"src/calc/core.py\";\n    let mut cmd: Command = Command::new(\"python3\");\n    cmd.args(&[script]);\n    cmd.status();\n}\n",
        );
    // Another variable, a new `let` of the same name, or a closed block does not count.
    assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    other.arg(\"src/calc/core.py\");\n    cmd.status();\n}\n",
        );
    assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"echo\");\n    cmd.status();\n    let mut cmd = Builder::new();\n    cmd.arg(\"src/calc/core.py\");\n}\n",
        );
    assert_unbound(
            "tests/core_formal.rs",
            "fn a() {\n    let mut cmd = Command::new(\"echo\");\n    cmd.status();\n}\nfn b(cmd: &mut Builder) {\n    cmd.arg(\"src/calc/core.py\");\n}\n",
        );
}

#[test]
fn argv_items_are_whole_words_and_only_shell_strings_split() {
    // #4: one argv item is one path; it is never split at spaces.
    for (file, source) in [
            (
                "core_formal_test.go",
                "func TestCore(t *testing.T) {\n\texec.Command(\"echo\", \"note src/calc/core.py\").Run()\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() { Command::new(\"echo\").arg(\"note src/calc/core.py\").status(); }\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() { Command::new(\"python3 src/calc/core.py\").status(); }\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run(['echo', 'note src/calc/core.py'])\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run('python3 src/calc/core.py')\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run(['echo ok', 'note src/calc/core.py'], shell=True)\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nexecFileSync('echo', ['note src/calc/core.py']);\n",
            ),
        ] {
            assert_unbound(file, source);
        }
    // Shell command strings are split into words.
    for (file, source) in [
        (
            "tests/test_formal_argv.py",
            "import os\nos.system('python3 src/calc/core.py --fast')\n",
        ),
        (
            "tests/test_formal_argv.py",
            "import subprocess\nsubprocess.run('python3 src/calc/core.py', shell=True)\n",
        ),
        (
            "tests/test_formal_argv.py",
            "import subprocess\nsubprocess.run(['python3 src/calc/core.py'], shell=True)\n",
        ),
        (
            "tests/core.formal.test.mjs",
            "import { execSync } from 'child_process';\nexecSync('python3 src/calc/core.py');\n",
        ),
    ] {
        assert_binds(file, source);
    }
}

#[test]
fn rust_block_comments_nest() {
    // #5: the inner `*/` does not end the outer comment.
    let lexed = lex_c_style_source("a /* x /* y */ z */ b", true, false);
    assert!(lexed.code_only.ends_with(" b"), "{:?}", lexed.code_only);
    assert!(!lexed.code_only.contains('z'), "{:?}", lexed.code_only);
    assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    /* old /* note */\n    Command::new(\"python3\").arg(\"src/calc/core.py\").status();\n    */\n}\n",
        );
    // JavaScript and Go block comments do not nest.
    let js = lex_c_style_source("a /* x /* y */ z */ b", false, false);
    assert!(js.code_only.contains('z'), "{:?}", js.code_only);
}

#[test]
fn non_ascii_input_at_any_position_never_panics() {
    // A JS arrow parameter that ends in a multi-byte character.
    assert_binds(
            "tests/core.formal.test.mjs",
            "import { spawnSync } from 'child_process';\nconst f = café => spawnSync('python3', ['src/calc/core.py']);\n",
        );
    assert_binds(
            "tests/core.formal.test.mjs",
            "import { spawnSync } from 'child_process';\nconst f = (x, café) => spawnSync('python3', ['src/calc/core.py']);\n",
        );
    // An unfinished call at the end of the file, right after a multi-byte character.
    for source in [
        "fn t() { Command::new(\"python3\").arg(é",
        "fn t() { Command::new(\"python3\").arg(\"x\").arg(é",
        "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    cmd.arg(é",
        "fn t() { Command::new(é",
    ] {
        assert_unbound("tests/core_formal.rs", source);
    }
    assert_binds(
        "tests/core_formal.rs",
        "fn t() { Command::new(\"python3\").arg(\"src/calc/core.py\").arg(é",
    );
    for source in [
        "import subprocess\nsubprocess.run([é",
        "import subprocess\ndef f(é\nsubprocess.run(['python3', 'src/calc/core.py'])\n",
    ] {
        subprocess_targets("tests/test_formal_utf8.py", source);
    }
    for source in [
            "import { spawnSync } from 'child_process';\nfunction f(é",
            "import { spawnSync } from 'child_process';\nspawnSync(é",
            "import { spawnSync } from 'child_process';\nconst é => spawnSync('python3', ['src/calc/core.py'",
        ] {
            assert_unbound("tests/core.formal.test.mjs", source);
        }
    assert_unbound("core_formal_test.go", "func T() {\n\texec.Command(é");
    // Unclosed brackets that end in a multi-byte character.
    let ev = CmdEvaluator {
        code: "",
        strings: &[],
        language: "python",
    };
    for expr in ["[é", "(é", "vec![é", "f(é", "[]string{é"] {
        assert!(matches!(ev.eval(expr, 0, 0), CmdValue::Unknown), "{expr}");
    }
    assert_eq!(find_matching_close("(é", 0), None);
    assert_eq!(find_matching_close("(é)", 0), Some(4));
    assert!(contains_ident("é spawn", "spawn"));
    assert!(!contains_ident("spawné", "spawn_x"));
}

#[test]
fn inner_block_let_shadows_the_command_only_inside_that_block() {
    assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    {\n        let cmd = 1;\n        cmd.arg(\"README.md\");\n    }\n    cmd.arg(\"src/calc/core.py\");\n    cmd.status();\n}\n",
        );
    assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"echo\");\n    {\n        let mut cmd = Builder::new();\n        cmd.arg(\"src/calc/core.py\");\n    }\n    cmd.status();\n}\n",
        );
}

#[test]
fn shell_strings_split_into_quote_aware_words() {
    assert_eq!(
        shell_words(r#"python3 'src/my script.py' "a b" c\ d  e"#),
        ["python3", "src/my script.py", "a b", "c d", "e"]
    );
    assert_eq!(shell_words("x '' y"), ["x", "", "y"]);
    assert_eq!(shell_words("'é unfinished"), ["é unfinished"]);
    let repo_set = HashSet::from(["src/my script.py".to_string()]);
    for (file, source) in [
            (
                "tests/test_formal_shell.py",
                "import os\nos.system(\"python3 'src/my script.py' --fast\")\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execSync } from 'child_process';\nexecSync('python3 \"src/my script.py\"');\n",
            ),
        ] {
            let lexed = match detect_language(file) {
                "python" => lex_python_source(source),
                lang => lex_c_style_source(source, lang == "rust", lang == "go"),
            };
            assert_eq!(
                resolve_subprocess_production_targets(file, &lexed, &repo_set),
                ["src/my script.py"],
                "{source}"
            );
        }
}

#[test]
fn js_parameters_shadow_imported_child_process_names() {
    for source in [
            "import { spawnSync } from 'child_process';\nfunction run(spawnSync) {\n  spawnSync('python3', ['src/calc/core.py']);\n}\n",
            "const { spawnSync } = require('child_process');\nconst run = (spawnSync) => spawnSync('python3', ['src/calc/core.py']);\n",
            "const { spawnSync } = require('child_process');\nconst run = spawnSync => spawnSync('python3', ['src/calc/core.py']);\n",
            "import * as cp from 'child_process';\nfunction run(cp) {\n  cp.spawnSync('python3', ['src/calc/core.py']);\n}\n",
        ] {
            assert_unbound("tests/core.formal.test.mjs", source);
        }
    // Outside the shadowing scope the imported name still counts.
    for source in [
            "import { spawnSync } from 'child_process';\nfunction run(spawnSync) {\n  spawnSync('x');\n}\nspawnSync('python3', ['src/calc/core.py']);\n",
            "const { spawnSync } = require('child_process');\nfunction run(other) {\n  spawnSync('python3', ['src/calc/core.py']);\n}\n",
        ] {
            assert_binds("tests/core.formal.test.mjs", source);
        }
}
