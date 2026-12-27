// Prompt: prompts/cli/code-space-jit-router.prompt.md
#![cfg(unix)]

use super::mock_lint;

use serde_json::json;
use std::{
    fs,
    process::{Command, Output},
};

const BIN: &str = env!("CARGO_BIN_EXE_pdd");
const OWNER: &str = "prompts/hanoi.prompt.md";
const HANOI: &str = r#"// Prompt: prompts/hanoi.prompt.md
use std::io::{self,BufRead};
fn main(){
 assert!(!std::path::Path::new(".env").exists());
 println!("secret-visible={}",std::env::var_os("SECRET_TEST_KEY").is_some());
 let mut pegs=[vec![3,2,1],vec![],vec![]];
 for (i,line) in io::stdin().lock().lines().enumerate(){
  let line=line.unwrap();
  if line=="quit"{return}
  let mut moves=line.bytes().map(|b|(b-b'A') as usize);
  let (a,b)=(moves.next().unwrap(),moves.next().unwrap());
  let disk=pegs[a].pop().unwrap();
  assert!(pegs[b].last().is_none_or(|n| *n>disk));
  pegs[b].push(disk);
  println!("turn {} {:?}",i+1,pegs);
 }
}"#;

fn test_path() -> String {
    std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into())
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}
fn passed(o: &Output) {
    assert!(
        o.status.success(),
        "{} {}",
        stderr(o),
        String::from_utf8_lossy(&o.stdout)
    )
}

#[test]
fn hanoi_ten_live_terminal_moves_and_freshness() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("checkout");
    fs::create_dir(&repo).unwrap();
    let write = |path: &str, text: &str| {
        let path = repo.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap()
    };
    let git = |args: &[&str]| {
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(args)
                .output()
                .unwrap(),
        )
    };
    git(&["init", "-q"]);
    write(OWNER, "# Hanoi\n\nMove disks between three pegs.\n");
    write(
        "user_stories/hanoi.md",
        "# Hanoi\n\n## Acceptance criteria\n\n1. **move** Move the top disk.\n",
    );
    write("tests/hanoi.json",&json!({"entry_path":OWNER,"steps":[{"id":"play","op":"main","input":{"argv":[],"stdin":"AC\n"},"checks":{"move":[["result","/stdout","contains","turn 1 [[3, 2], [], [1]]"],["result","/exit_code","=",0]]}}]}).to_string());
    write("hanoi.rs", HANOI);
    let rustc = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    passed(&rustc);
    write(
        "build.sh",
        &format!(
            "set -e\necho build >> builds\n'{}/bin/rustc' hanoi.rs -o hanoi\n",
            String::from_utf8(rustc.stdout).unwrap().trim()
        ),
    );
    let config = |env: Vec<&str>| {
        write("pdd.json",&json!({"entry":OWNER,"code":{"targets":{(OWNER):{"kind":"cli","build":["sh","build.sh"],"start":["./hanoi"],"inputs":["build.sh"],"env":env}}}}).to_string())
    };
    config(vec![]);
    write(".pdd/records/team.json", r#"{"passed":true}"#);
    write(".gitignore", ".env\nhanoi\nbuilds\n");
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "-qm",
        "hanoi",
    ]);
    write(".env", "SECRET_TEST_KEY=do-not-leak\n");
    let process = |program: &str| {
        let mut cmd = Command::new(program);
        cmd.current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_URL", "http://127.0.0.1:1")
            .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent")
            .env("SECRET_TEST_KEY", "do-not-leak")
            .env("PDD_TELEMETRY", "0");
        cmd
    };
    let run = |args: &[&str]| process(BIN).args(args).output().unwrap();
    let runner = home.path().join("mcp.mjs");
    fs::write(
        &runner,
        r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] !== 'mcp' || !payload.interpreter_only) process.exit(1);
console.log('Interpreter MCP');
"#,
    )
    .unwrap();
    let check_mcp = || {
        let out = process(BIN)
            .arg("mcp")
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        passed(&out);
        assert_eq!(out.stdout, b"Interpreter MCP\n");
        assert!(!stderr(&out).contains("local code"));
    };
    check_mcp();
    let cold = run(&["."]);
    assert!(
        stderr(&cold).contains("approval-required"),
        "{}",
        stderr(&cold)
    );
    assert!(!repo.join("builds").exists());
    let approve = run(&["test", "--approve-workspace"]);
    passed(&approve);
    check_mcp();
    assert!(stderr(&approve).contains("local code"));
    let shell = process("python3")
        .args([
            "-c",
            r#"
import os,pty,sys,select
pid,fd=pty.fork()
if not pid: os.execv(sys.argv[1],[sys.argv[1],'.','--cli','--shell'])
def expect(needle):
    buf=b''
    while needle not in buf:
        assert select.select([fd],[],[],10)[0],buf
        try: chunk=os.read(fd,4096)
        except OSError: raise AssertionError(buf)
        assert chunk,buf
        buf+=chunk
    print(buf)
expect(b'secret-visible=false')
pegs=[[3,2,1],[],[]]
for i,move in enumerate(['AC','AB','CB','AC','BA','BC','AC','CA','CB','AB'],1):
    a,b=[ord(c)-65 for c in move]
    pegs[b].append(pegs[a].pop())
    os.write(fd,(move+'\n').encode())
    expect(f'turn {i} {pegs}'.encode())
os.write(fd,b'quit\n')
assert os.waitpid(pid,0)[1]==0
"#,
            BIN,
        ])
        .output()
        .unwrap();
    passed(&shell);
    let output = String::from_utf8(shell.stdout).unwrap();
    assert!(
        output.contains("0 AI calls") && output.contains("local code"),
        "{output}"
    );
    for args in [
        &["hanoi"][..],
        &[OWNER],
        &["test", "hanoi", "--json"],
        &["test", "--target", "code", "--json"],
        &["test", "--jit", "--offline", "--json"],
    ] {
        let o = run(args);
        passed(&o);
        assert!(stderr(&o).contains("local code"));
        if args[0] == "test" {
            assert!(String::from_utf8_lossy(&o.stdout).contains("\"prompt_proven\":false"))
        }
    }
    assert_eq!(fs::read_to_string(repo.join("builds")).unwrap(), "build\n");
    for flag in ["--no-jit", "--interpreter-only"] {
        for args in [["test", flag], [OWNER, flag], [".", flag]] {
            let o = run(&args);
            assert!(
                !o.status.success()
                    && stderr(&o).contains("Interpreter")
                    && !stderr(&o).contains("local code"),
                "{args:?} {}",
                stderr(&o)
            );
        }
    }
    config(vec!["SECRET_TEST_KEY"]);
    assert!(stderr(&run(&["."])).contains("approval-required"));
    passed(&run(&["test", "--approve-workspace"]));
    let visible = run(&["."]);
    passed(&visible);
    assert!(String::from_utf8_lossy(&visible.stdout).contains("secret-visible=true"));
    let prompt = fs::read_to_string(repo.join(OWNER)).unwrap();
    write(OWNER, "# Changed\n");
    for ci in ["true", "1", "false"] {
        let mut cmd = process(BIN);
        cmd.env("CI", ci).args(["test", "--no-jit"]);
        if ci == "false" {
            cmd.arg("--ci");
        }
        let o = cmd.output().unwrap();
        assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
        assert!(stderr(&o).contains("ci-stale"), "{}", stderr(&o));
    }
    write(OWNER, &prompt);
    let edited = format!("{HANOI}\n// manual\n");
    write("hanoi.rs", &edited);
    assert!(stderr(&run(&["test"])).contains("blocked"));
    let dev = run(&[".", "--dev"]);
    passed(&dev);
    assert!(stderr(&dev).contains("unverified"));
    write(OWNER, "# Concurrent change\n");
    let conflict = run(&[".", "--dev"]);
    assert!(
        !conflict.status.success() && stderr(&conflict).contains("conflict"),
        "{}",
        stderr(&conflict)
    );
    assert_eq!(fs::read_to_string(repo.join("hanoi.rs")).unwrap(), edited);
}

#[test]
fn approved_door_and_mcp_use_real_processes() {
    use std::io::Write;
    use std::process::Stdio;
    for kind in ["door", "mcp", "http"] {
        let home = tempfile::tempdir().unwrap();
        let repo = home.path().join("project");
        for dir in ["prompts", "tests", "user_stories"] {
            fs::create_dir_all(repo.join(dir)).unwrap();
        }
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(["init", "-q"])
                .output()
                .unwrap(),
        );
        let owner = "prompts/add.prompt.md";
        fs::write(repo.join(owner), "# Add\n\nAdd one to the input.\n").unwrap();
        fs::write(
            repo.join("user_stories/add.md"),
            "# Add\n\n## Acceptance criteria\n\n1. **increment** Add one.\n",
        )
        .unwrap();
        let scenario = json!({"entry_path":owner,"steps":[{"id":"one","op":"add","input":{"n":2},"checks":{"increment":[["result","/n","=",3]]}}]});
        fs::write(repo.join("tests/add.json"), scenario.to_string()).unwrap();
        let mut project = json!({"entry":owner,"code":{"targets":{(owner):{"kind":kind,"start":["python3","add.py",kind]}}}});
        if kind == "mcp" {
            // The approval covers the entire binding map, even for an MCP-only turn.
            project["code"]["targets"][OWNER] = json!({"kind":"cli","start":["echo"]});
            fs::write(repo.join(OWNER), "# Hanoi\n").unwrap();
        }
        fs::write(repo.join("pdd.json"), project.to_string()).unwrap();
        fs::write(repo.join("add.py"),r#"# Prompt: prompts/add.prompt.md
import sys,json,os
from http.server import BaseHTTPRequestHandler,HTTPServer
print('diagnostic',file=sys.stderr)
def add(data): return {'n':data['n']+1}
class Handler(BaseHTTPRequestHandler):
 def do_GET(self):
  self.send_response(200); self.end_headers(); self.wfile.write(b'{}')
 def do_POST(self):
  data=json.loads(self.rfile.read(int(self.headers['content-length'])))
  self.send_response(200); self.end_headers(); self.wfile.write(json.dumps(add(data)).encode())
if sys.argv[1]=='http':
 HTTPServer(('127.0.0.1',int(os.environ['PORT'])),Handler).serve_forever()
for line in sys.stdin:
 req=json.loads(line)
 if 'setup' in req:
  print(json.dumps({'v':'pdd.door.v2','setup_ok':True}),flush=True)
  continue
 if 'id' not in req: continue
 reply={'id':req['id']}
 if 'call' in req:
  reply['result']=add(req['call']['input'])
 else:
  reply['jsonrpc']='2.0'
  reply['result']={'structuredContent':add(req['params']['arguments'])} if req['method']=='tools/call' else {}
  if req['method']=='tools/call' and req['params']['arguments']['n']==-1: reply['result']={'isError':True}
 print(json.dumps(reply),flush=True)
"#).unwrap();
        let run = |args: &[&str]| {
            let mut cmd = Command::new(BIN);
            cmd.current_dir(&repo)
                .args(args)
                .env_clear()
                .env("HOME", home.path())
                .env("PATH", test_path())
                .env("PDD_RUNTIME_RUNNER_PATH", "/missing");
            cmd
        };
        if kind == "mcp" {
            let cold = run(&["mcp"]).output().unwrap();
            assert!(
                stderr(&cold).contains("approval-required")
                    && !stderr(&cold).contains("local code"),
                "{}",
                stderr(&cold)
            );
        }
        passed(&run(&["test", "--approve-workspace"]).output().unwrap());
        passed(&run(&["test", "add"]).output().unwrap());
        match kind {
            "door" => {
                for args in [
                    vec![
                        "door",
                        "check",
                        owner,
                        "--call",
                        "add",
                        "--input",
                        r#"{"n":8}"#,
                        "--json",
                    ],
                    vec![owner, "--call", "add", "--input", r#"{"n":8}"#, "--json"],
                ] {
                    let o = run(&args).output().unwrap();
                    passed(&o);
                    let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
                    assert_eq!(v["result"]["n"], 9);
                    assert_eq!(
                        v["transaction"],
                        if args[0] == "door" {
                            "rollback"
                        } else {
                            "retain"
                        }
                    );
                }
            }
            "mcp" => {
                let mut p = run(&["mcp"])
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .spawn()
                    .unwrap();
                writeln!(p.stdin.take().unwrap(),"{}",json!({"jsonrpc":"2.0","id":"caller-9","method":"tools/call","params":{"name":"add","arguments":{"n":4}}})).unwrap();
                let o = p.wait_with_output().unwrap();
                passed(&o);
                let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
                assert_eq!(v["id"], "caller-9");
                assert_eq!(v["result"]["structuredContent"]["n"], 5);
                passed(&run(&["test", "add"]).output().unwrap());

                let mut tool_error = scenario.clone();
                tool_error["steps"][0]["input"]["n"] = json!(-1);
                fs::write(repo.join("tests/add.json"), tool_error.to_string()).unwrap();
                project["code"]["targets"][owner]["env"] = json!(["LANG"]);
                fs::write(repo.join("pdd.json"), project.to_string()).unwrap();
                let failed = run(&["test", "--approve-workspace"]).output().unwrap();
                let log = stderr(&failed);
                assert!(
                    !failed.status.success() && log.contains("tool-error"),
                    "{log}"
                );
                assert!(
                    log.contains("local code") && !log.contains("blocked"),
                    "{log}"
                );
            }
            _ => {
                use std::io::{BufRead, BufReader, Read};
                for args in [
                    vec![owner, "--serve", "0"],
                    vec![owner, "--page", "--no-open"],
                ] {
                    let mut p = run(&args).stdout(Stdio::piped()).spawn().unwrap();
                    let mut line = String::new();
                    BufReader::new(p.stdout.take().unwrap())
                        .read_line(&mut line)
                        .unwrap();
                    let address = line.trim().strip_prefix("http://").unwrap();
                    let mut stream = std::net::TcpStream::connect(address).unwrap();
                    stream
                        .write_all(b"POST /add HTTP/1.0\r\nContent-Length: 7\r\n\r\n{\"n\":4}")
                        .unwrap();
                    let mut response = String::new();
                    stream.read_to_string(&mut response).unwrap();
                    assert!(response.ends_with(r#"{"n": 5}"#));
                    // Revoking a live binding stops the supervised server and its child.
                    let path = repo.join("add.py");
                    let source = fs::read_to_string(&path).unwrap();
                    fs::write(&path, format!("{source}\n# changed")).unwrap();
                    assert!(!p.wait().unwrap().success());
                    fs::write(path, source).unwrap();
                }
            }
        }
        let mut bad = scenario.clone();
        bad["steps"][0]["checks"]["increment"][0][3] = json!(99);
        fs::write(repo.join("tests/add.json"), bad.to_string()).unwrap();
        // Reapprove a changed command set to exercise a cold failing contract.
        let file = repo.join("pdd.json");
        let mut config: serde_json::Value =
            serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
        config["code"]["targets"][owner]["env"] = json!([]);
        fs::write(file, config.to_string()).unwrap();
        let failed = run(&["test", "--approve-workspace"]).output().unwrap();
        assert!(
            !failed.status.success()
                && stderr(&failed).contains("failed-contract")
                && stderr(&failed).contains("local code")
                && !stderr(&failed).contains("blocked"),
            "{}",
            stderr(&failed)
        );
        let blocked = run(&["test", "--no-jit"]).output().unwrap();
        assert!(
            stderr(&blocked).contains("blocked:")
                && stderr(&blocked).contains("failed-contract")
                && !stderr(&blocked).contains("local code")
                && !stderr(&blocked).contains("Interpreter"),
            "{}",
            stderr(&blocked)
        );
    }
}

#[test]
fn two_local_doors_share_one_sqlite_story() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let save = "prompts/save.prompt.md";
    let read = "prompts/read.prompt.md";
    for owner in [save, read] {
        fs::write(
            repo.join(owner),
            format!("# {owner}\n\nStore and read a move.\n"),
        )
        .unwrap();
    }
    fs::write(
        repo.join("save.mjs"),
        r#"// Prompt: prompts/save.prompt.md
export async function save({disk},ports) {
  console.error('saving');
  return ports.call('sql.execute',{statement:'insert',params:[disk]});
}
"#,
    )
    .unwrap();
    fs::write(repo.join("read.py"),r#"# Prompt: prompts/read.prompt.md
import sys,json
setup=json.loads(next(sys.stdin))
assert setup["v"]=="pdd.door.v2" and "setup" in setup
print(json.dumps(dict(v="pdd.door.v2",setup_ok=True)),flush=True)
for line in sys.stdin:
    i=json.loads(line)["id"]
    print(json.dumps(dict(id=i,port=dict(op="sql.execute",args=dict(statement="all",params=[])))),flush=True)
    print(json.dumps(dict(id=i,result=json.loads(input())["reply"])),flush=True)
"#).unwrap();
    let runner = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-js.mjs")
        .canonicalize()
        .unwrap();
    fs::write(repo.join("pdd.json"),json!({"code":{"targets":{
        (save):{"kind":"door","start":["node",runner,repo.join("save.mjs")],"seed":"create table moves(disk integer)","actions":["sql.execute"],"statements":{"insert":"insert into moves values (?)"}},
        (read):{"kind":"door","start":["python3","read.py"],"actions":["sql.execute"],"statements":{"all":"select disk from moves"}}
    }}}).to_string()).unwrap();
    fs::write(
        repo.join("user_stories/moves.md"),
        "# Moves\n\n## Acceptance criteria\n\n1. **moves** Read the stored move.\n",
    )
    .unwrap();
    fs::write(repo.join("tests/moves.json"),json!({"entry_path":save,"steps":[
        {"id":"write","entry_path":save,"op":"save","input":{"disk":2},"checks":{"moves":[["result","/affectedRows","=",1]]}},
        {"id":"read","entry_path":read,"op":"read","input":{},"checks":{"moves":[["result","","=",[{"disk":2}]]]}}
    ]}).to_string()).unwrap();
    let run = |args: &[&str]| {
        Command::new(BIN)
            .args(args)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .output()
            .unwrap()
    };
    passed(&run(&["test", "--approve-workspace"]));
    let warm = run(&["test", "moves", "--json"]);
    passed(&warm);
    assert_eq!(stderr(&warm).matches("local code").count(), 2);
    let v: serde_json::Value = serde_json::from_slice(&warm.stdout).unwrap();
    assert_eq!(v["accounting"]["total_turns"], 2);
    assert_eq!(v["accounting"]["ai_calls"], 0);
    fs::write(repo.join(read), "# Changed\n").unwrap();
    let stale = run(&["test", "--ci"]);
    assert!(stderr(&stale).contains("ci-stale"), "{}", stderr(&stale));

    // A fresh workspace executes both owners before the second check fails.
    let scenario = repo.join("tests/moves.json");
    let mut bad: serde_json::Value = serde_json::from_slice(&fs::read(&scenario).unwrap()).unwrap();
    bad["steps"][1]["checks"]["moves"][0][3] = json!([{"disk": 99}]);
    fs::write(scenario, bad.to_string()).unwrap();
    let fresh = tempfile::tempdir().unwrap();
    let failed = Command::new(BIN)
        .args(["test", "--approve-workspace"])
        .current_dir(&repo)
        .env_clear()
        .env("HOME", fresh.path())
        .env("PATH", test_path())
        .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
        .output()
        .unwrap();
    let log = stderr(&failed);
    assert!(
        !failed.status.success() && log.contains("failed-contract"),
        "{log}"
    );
    assert!(!log.contains("blocked"), "{log}");
    for owner in [save, read] {
        assert!(log.contains(&format!("{owner}: local code")), "{log}");
    }
}

#[test]
fn compiled_labels_follow_executed_cases() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("repo");
    for dir in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    let git = |args: &[&str]| {
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(args)
                .output()
                .unwrap(),
        )
    };
    git(&["init", "-q"]);
    fs::write(repo.join(OWNER), "# Hanoi\n").unwrap();
    fs::write(
        repo.join("user_stories/hanoi.md"),
        "# Hanoi\n\n## Acceptance criteria\n\n1. **move** Move a disk.\n",
    )
    .unwrap();
    fs::write(repo.join("tests/hanoi.json"),json!({"entry_path":OWNER,"steps":[{"id":"play","op":"main","input":{"argv":["AC"],"stdin":""},"checks":{"move":[["result","/stdout","=","AC\n"]]}}]}).to_string()).unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({"code":{"commands":{(OWNER):"echo"}}}).to_string(),
    )
    .unwrap();
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "-qm",
        "base",
    ]);
    let runner = home.path().join("check.mjs");
    fs::write(&runner,r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] !== 'check' || !payload.interpreter_only) process.exit(5);
console.log(JSON.stringify({rows:[{test:'tests/hanoi.json',state:'passed',checks:{passed:1,failed:0},passed_checks:[{step_id:'play',criterion_id:'move',target:'result',path:'/stdout',actual:'AC\n'}]}]}));
"#).unwrap();
    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(["test", "--target"])
            .args(args)
            .output()
            .unwrap()
    };
    for target in ["code", "both"] {
        let refused = run(&[target, "missing"]);
        assert!(
            !refused.status.success() && !stderr(&refused).contains("local code"),
            "{}",
            stderr(&refused)
        );
    }
    fs::write(repo.join(OWNER), "# Hanoi changed\n").unwrap();
    let skipped = run(&["code", "--affected", "--base", "HEAD"]);
    passed(&skipped);
    assert!(String::from_utf8_lossy(&skipped.stdout).contains("0 code scenarios run"));
    assert!(!stderr(&skipped).contains("local code"));
    let code = run(&["code"]);
    passed(&code);
    assert!(stderr(&code).lines().any(|l| l == "local code"));
    // --no-jit stays accepted alongside --target code and --target both on legacy command bindings.
    let code_no_jit = run(&["code", "--no-jit"]);
    passed(&code_no_jit);
    assert!(stderr(&code_no_jit).lines().any(|l| l == "local code"));
    let both = run(&["both"]);
    passed(&both);
    assert!(
        stderr(&both).contains("local code + Interpreter"),
        "{}",
        stderr(&both)
    );
    let both_no_jit = run(&["both", "--no-jit"]);
    passed(&both_no_jit);
    assert!(
        stderr(&both_no_jit).contains("local code + Interpreter"),
        "{}",
        stderr(&both_no_jit)
    );
    fs::remove_file(&runner).unwrap();
    let partial = run(&["both"]);
    assert!(!partial.status.success());
    assert!(
        stderr(&partial).lines().any(|l| l == "local code"),
        "{}",
        stderr(&partial)
    );
    assert!(!stderr(&partial).contains("local code + Interpreter"));
}

#[test]
fn target_code_flag_precedence_and_affected_with_start_bindings() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    let git = |args: &[&str]| {
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(args)
                .output()
                .unwrap(),
        )
    };
    git(&["init", "-q"]);
    let owner = "prompts/inc.prompt.md";
    fs::write(repo.join(owner), "# Inc\n\nReturn n + 1.\n").unwrap();
    fs::write(
        repo.join("user_stories/inc.md"),
        "# Inc\n\n## Acceptance criteria\n\n1. **inc** Return n + 1.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/inc.json"),
        json!({
            "entry_path": owner,
            "steps": [{"id": "s1", "op": "inc", "input": {"n": 2}, "checks": {"inc": [["result", "/n", "=", 3]]}}]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("inc.py"),
        r#"# Prompt: prompts/inc.prompt.md
import sys, json
setup = json.loads(next(sys.stdin))
assert setup["v"] == "pdd.door.v2" and "setup" in setup
print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
for line in sys.stdin:
    req = json.loads(line)
    print(json.dumps({"id": req["id"], "result": {"n": req["call"]["input"]["n"] + 1}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "entry": owner,
            "code": {"targets": {(owner): {"kind": "door", "start": ["python3", "inc.py"]}}}
        })
        .to_string(),
    )
    .unwrap();
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "-qm",
        "base",
    ]);

    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .args(["test"])
            .args(args)
            .output()
            .unwrap()
    };

    // --target code --approve-workspace works cleanly on start bindings.
    let approved = run(&["--target", "code", "--approve-workspace"]);
    passed(&approved);
    assert!(
        stderr(&approved).contains("local code"),
        "{}",
        stderr(&approved)
    );

    // --target code --no-jit / --interpreter-only reaches code_jit policy (exit 1, not exit 2 usage).
    for flag in ["--no-jit", "--interpreter-only"] {
        let blocked = run(&["--target", "code", flag]);
        assert_eq!(blocked.status.code(), Some(1), "{}", stderr(&blocked));
        assert!(
            stderr(&blocked).contains("blocked: forced"),
            "{}",
            stderr(&blocked)
        );
    }

    // --target both --no-jit reaches code_jit strict parity check (exit 1, not exit 2 usage).
    let both_blocked = run(&["--target", "both", "--no-jit"]);
    assert_eq!(
        both_blocked.status.code(),
        Some(1),
        "{}",
        stderr(&both_blocked)
    );
    assert!(
        stderr(&both_blocked).contains("strict parity unavailable"),
        "{}",
        stderr(&both_blocked)
    );

    // Prompt-only edit: --target code --affected skips cleanly (exit 0) and --target code --ci blocks with ci-stale.
    fs::write(repo.join(owner), "# Inc\n\nReturn n + 1 (updated).\n").unwrap();
    let prompt_only = run(&["--target", "code", "--affected", "--base", "HEAD"]);
    passed(&prompt_only);
    assert!(
        String::from_utf8_lossy(&prompt_only.stdout).contains("0 code scenarios run"),
        "{}",
        String::from_utf8_lossy(&prompt_only.stdout)
    );
    let ci_stale = run(&["--target", "code", "--ci"]);
    assert_eq!(ci_stale.status.code(), Some(1), "{}", stderr(&ci_stale));
    assert!(
        stderr(&ci_stale).contains("ci-stale"),
        "{}",
        stderr(&ci_stale)
    );

    // Revert prompt edit, touch owned code: --target code --affected routes through local code_jit (not unsupported local selection).
    git(&["checkout", "--", owner]);
    let orig = fs::read_to_string(repo.join("inc.py")).unwrap();
    fs::write(repo.join("inc.py"), format!("{orig}# comment\n")).unwrap();
    let code_affected = run(&["--target", "code", "--affected", "--base", "HEAD"]);
    assert!(
        !stderr(&code_affected).contains("unsupported local selection"),
        "{}",
        stderr(&code_affected)
    );
    // Code changed without re-verification -> blocked as unverified (not unsupported local selection!).
    assert_eq!(
        code_affected.status.code(),
        Some(1),
        "{}",
        stderr(&code_affected)
    );
    assert!(
        stderr(&code_affected).contains("unverified"),
        "{}",
        stderr(&code_affected)
    );

    // Code owned by a prompt with NO Stories -> CodeAffected with empty scenarios must skip (0 run),
    // never widen to all Stories.
    git(&["checkout", "--", "inc.py"]);
    fs::write(repo.join("prompts/helper.prompt.md"), "# Helper\n").unwrap();
    fs::write(
        repo.join("helper.py"),
        "# Prompt: prompts/helper.prompt.md\nx = 1\n",
    )
    .unwrap();
    git(&["add", "prompts/helper.prompt.md", "helper.py"]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "-qm",
        "add helper",
    ]);
    fs::write(
        repo.join("helper.py"),
        "# Prompt: prompts/helper.prompt.md\nx = 2\n",
    )
    .unwrap();
    let empty_affected = run(&["--target", "code", "--affected", "--base", "HEAD"]);
    passed(&empty_affected);
    assert!(
        String::from_utf8_lossy(&empty_affected.stdout).contains("0 code scenarios run"),
        "{}",
        String::from_utf8_lossy(&empty_affected.stdout)
    );

    // --no-jit and --interpreter-only stay accepted on --reconcile / --reconcile-stale / --request / --screen.
    for flag in ["--no-jit", "--interpreter-only"] {
        let reconcile_flag = run(&[flag, "--reconcile-stale"]);
        assert!(
            !stderr(&reconcile_flag).contains("without other options"),
            "{}",
            stderr(&reconcile_flag)
        );
        let request_flag = run(&[flag, "--request", "not-a-uuid"]);
        assert!(
            stderr(&request_flag).contains("UUID"),
            "{}",
            stderr(&request_flag)
        );
        let screen_flag = run(&[
            flag,
            "--screen",
            "http://127.0.0.1:1",
            "--drawing",
            "missing.ui.svg",
        ]);
        assert!(
            !stderr(&screen_flag).contains("This mix of options does not work together"),
            "{}",
            stderr(&screen_flag)
        );
    }

    // Hosted selection and batch-retry flags delegate to the hosted path even when start bindings exist.
    for hosted_args in [
        &["--retry", "batch-123"][..],
        &["--affected", "--base", "HEAD"][..],
        &["--lf"][..],
        &["--journeys"][..],
        &["inc", "--step", "s1"][..],
    ] {
        let out = run(hosted_args);
        assert!(
            !stderr(&out).contains("blocked:")
                && !stderr(&out).contains("unsupported local selection"),
            "{hosted_args:?}: {}",
            stderr(&out)
        );
    }
}

#[test]
fn legacy_code_commands_stay_hosted_and_target_both_scopes_start_bindings() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    let git = |args: &[&str]| {
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(args)
                .output()
                .unwrap(),
        )
    };
    git(&["init", "-q"]);
    let legacy = "prompts/legacy.prompt.md";
    let legacy_cmd = "prompts/legacy_cmd.prompt.md";
    let jit = "prompts/jit.prompt.md";
    fs::write(repo.join(legacy), "# Legacy\n\nEcho input.\n").unwrap();
    fs::write(repo.join(legacy_cmd), "# Legacy Cmd\n\nEcho input.\n").unwrap();
    fs::write(repo.join(jit), "# Jit\n\nIncrement n.\n").unwrap();
    fs::write(
        repo.join("user_stories/legacy.md"),
        "# Legacy\n\n## Acceptance criteria\n\n1. **echo** Echo arg.\n",
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/legacy_cmd.md"),
        "# Legacy Cmd\n\n## Acceptance criteria\n\n1. **echo** Echo arg.\n",
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/jit.md"),
        "# Jit\n\n## Acceptance criteria\n\n1. **inc** Increment n.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/legacy.json"),
        json!({"entry_path":legacy,"steps":[{"id":"s1","op":"main","input":{"argv":["HI"],"stdin":""},"checks":{"echo":[["result","/stdout","=","HI\n"]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("tests/legacy_cmd.json"),
        json!({"entry_path":legacy_cmd,"steps":[{"id":"s1","op":"main","input":{"argv":["YO"],"stdin":""},"checks":{"echo":[["result","/stdout","=","YO\n"]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("tests/jit.json"),
        json!({"entry_path":jit,"steps":[{"id":"s1","op":"inc","input":{"n":2},"checks":{"inc":[["result","/n","=",3]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("jit.py"),
        r#"# Prompt: prompts/jit.prompt.md
import sys, json
setup = json.loads(next(sys.stdin))
print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
for line in sys.stdin:
    req = json.loads(line)
    print(json.dumps({"id": req["id"], "result": {"n": req["call"]["input"]["n"] + 1}}), flush=True)
"#,
    )
    .unwrap();
    let legacy_ran_marker = home.path().join("legacy-command-ran");
    let legacy_script = repo.join("legacy.sh");
    fs::write(
        &legacy_script,
        format!(
            "#!/bin/sh\necho ran >> '{}'\nprintf '%s\\n' \"$1\"\n",
            legacy_ran_marker.display()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "commands": { (legacy): ["sh", "legacy.sh"] },
                "targets": {
                    (legacy_cmd): { "kind": "cli", "command": ["sh", "legacy.sh"] },
                    (jit): { "kind": "door", "start": ["python3", "jit.py"] }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "-qm",
        "base",
    ]);

    let runner_log = home.path().join("runner.log");
    let runner = home.path().join("runner.mjs");
    fs::write(
        &runner,
        format!(
            r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
fs.appendFileSync({log}, JSON.stringify({{cmd: process.argv[2], words: payload.words ?? []}}) + '\n');
if (process.argv[2] === 'check') {{
  const allRows = [
    {{test: 'tests/legacy.json', state: 'passed', checks: {{passed: 1, failed: 0}}, passed_checks: [{{step_id: 's1', criterion_id: 'echo', target: 'result', path: '/stdout', actual: 'HI\n'}}]}},
    {{test: 'tests/legacy_cmd.json', state: 'passed', checks: {{passed: 1, failed: 0}}, passed_checks: [{{step_id: 's1', criterion_id: 'echo', target: 'result', path: '/stdout', actual: 'YO\n'}}]}}
  ];
  const words = Array.isArray(payload.words) ? payload.words : [];
  const rows = words.length ? allRows.filter(r => words.some(w => r.test === `tests/${{w}}.json` || r.test === w)) : allRows;
  console.log(JSON.stringify({{rows}}));
}} else {{
  console.log('Interpreter direct');
}}
"#,
            log = serde_json::to_string(&runner_log.display().to_string()).unwrap()
        ),
    )
    .unwrap();

    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(args)
            .output()
            .unwrap()
    };

    // Approve workspace for the JIT target.
    let approved = run(&["test", "jit", "--approve-workspace"]);
    passed(&approved);
    assert!(stderr(&approved).contains("local code"));

    // Finding 1: ordinary `pdd test` and direct runs MUST NOT execute legacy `code.commands`
    // or legacy `"command"` targets locally even after workspace approval.
    for args in [
        &["test", "legacy"][..],
        &["test", "legacy_cmd"][..],
        &[legacy][..],
    ] {
        let out = run(args);
        passed(&out);
        assert!(
            !stderr(&out).contains("local code"),
            "{args:?} unexpectedly ran local code: {}",
            stderr(&out)
        );
    }
    assert!(
        !legacy_ran_marker.exists(),
        "legacy code.commands / command target must never execute on ordinary pdd test or direct runs"
    );

    // Finding 2: `--target both` on legacy Stories succeeds even though an unrelated
    // `start` binding (`jit`) exists in pdd.json.
    let both_legacy = run(&["test", "--target", "both", "legacy"]);
    passed(&both_legacy);
    assert!(
        stderr(&both_legacy).contains("local code + Interpreter"),
        "{}",
        stderr(&both_legacy)
    );
    assert!(legacy_ran_marker.exists());

    // `--target both` selecting the `start` binding (directly or via full repo) refuses cleanly.
    for args in [
        &["test", "--target", "both", "jit"][..],
        &["test", "--target", "both"][..],
    ] {
        let refused = run(args);
        assert_eq!(refused.status.code(), Some(1), "{}", stderr(&refused));
        assert!(
            stderr(&refused).contains("strict parity unavailable for build/start bindings"),
            "{args:?}: {}",
            stderr(&refused)
        );
    }
}

#[test]
fn ci_stale_freshness_enforced_across_all_selectors() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests/journeys", "user_stories/journeys"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    let git = |args: &[&str]| {
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(args)
                .output()
                .unwrap(),
        )
    };
    git(&["init", "-q"]);
    let owner = "prompts/inc.prompt.md";
    fs::write(repo.join(owner), "# Inc\n\nReturn n + 1.\n").unwrap();
    fs::write(
        repo.join("user_stories/inc.md"),
        "# Inc\n\n## Acceptance criteria\n\n1. **inc** Return n + 1.\n",
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/journeys/j1.md"),
        "# J1\n\n## Acceptance criteria\n\n1. **inc** Return n + 1.\n",
    )
    .unwrap();
    let scenario = json!({
        "entry_path": owner,
        "steps": [{"id": "s1", "op": "inc", "input": {"n": 2}, "checks": {"inc": [["result", "/n", "=", 3]]}}]
    });
    fs::write(repo.join("tests/inc.json"), scenario.to_string()).unwrap();
    fs::write(repo.join("tests/journeys/j1.json"), scenario.to_string()).unwrap();
    fs::write(
        repo.join("inc.py"),
        r#"# Prompt: prompts/inc.prompt.md
import sys, json
setup = json.loads(next(sys.stdin))
print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
for line in sys.stdin:
    req = json.loads(line)
    print(json.dumps({"id": req["id"], "result": {"n": req["call"]["input"]["n"] + 1}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({"code": {"targets": {(owner): {"kind": "door", "start": ["python3", "inc.py"]}}}})
            .to_string(),
    )
    .unwrap();
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "-qm",
        "base",
    ]);

    let reached_marker = home.path().join("hosted-reached");
    let runner = home.path().join("sentinel.mjs");
    fs::write(
        &runner,
        format!(
            "import fs from 'node:fs'; fs.writeFileSync({}, 'reached'); console.log('{{}}');\n",
            serde_json::to_string(&reached_marker.display().to_string()).unwrap()
        ),
    )
    .unwrap();

    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(["test"])
            .args(args)
            .output()
            .unwrap()
    };

    // Mint warm passing receipt first.
    passed(&run(&["--approve-workspace"]));

    // Edit prompt so the unit becomes stale, and also add an untested Story to exercise
    // partial-selection honesty alongside selector flags.
    fs::write(repo.join(owner), "# Inc\n\nReturn n + 2.\n").unwrap();
    fs::write(
        repo.join("user_stories/todo.md"),
        "# Todo\n\n## Acceptance criteria\n\n1. **todo** Not yet tested.\n",
    )
    .unwrap();

    for args in [
        &["--ci", "--affected", "--base", "HEAD", "--no-jit"][..],
        &["--ci", "--affected", "--base", "HEAD", "--interpreter-only"][..],
        &["--ci", "--lf", "--no-jit"][..],
        &["--ci", "inc", "--step", "s1", "--no-jit"][..],
        &["--ci", "--journeys", "--no-jit"][..],
        &["--ci", "inc", "--scenario-only", "--no-jit"][..],
        &["--ci", "--no-jit"][..],
        &["--target", "code", "--ci", "--affected", "--base", "HEAD"][..],
    ] {
        let out = run(args);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {}", stderr(&out));
        assert!(
            stderr(&out).contains("ci-stale"),
            "{args:?} did not refuse with ci-stale: {}",
            stderr(&out)
        );
    }
    assert!(
        !reached_marker.exists(),
        "stale CI runs must refuse before ever invoking the hosted Interpreter"
    );
}

#[test]
fn cold_co_owner_closure_and_affected_scoping() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    let git = |args: &[&str]| {
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(args)
                .output()
                .unwrap(),
        )
    };
    git(&["init", "-q"]);
    let alpha = "prompts/alpha.prompt.md";
    let zeta = "prompts/zeta.prompt.md";
    fs::write(repo.join(alpha), "# Alpha\n\nWrite row.\n").unwrap();
    fs::write(repo.join(zeta), "# Zeta\n\nRead rows.\n").unwrap();
    let beta_only_marker = home.path().join("alpha-only-ran");
    let zeta_only_marker = home.path().join("zeta-only-ran");
    let ab_marker = home.path().join("ab-ran");
    fs::write(
        repo.join("alpha.py"),
        format!(
            r#"# Prompt: prompts/alpha.prompt.md
import sys, json
setup = json.loads(next(sys.stdin))
print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
for line in sys.stdin:
    req = json.loads(line)
    op = req["call"]["op"]
    if op == "alpha_only":
        open({a_mark}, "a").write("1\n")
        print(json.dumps({{"id": req["id"], "result": {{"ok": True}}}}), flush=True)
    else:
        open({ab_mark}, "a").write("1\n")
        print(json.dumps({{"id": req["id"], "port": {{"op": "sql.execute", "args": {{"statement": "ins", "params": [req["call"]["input"]["v"]]}}}}}}), flush=True)
        reply = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({{"id": req["id"], "result": reply}}), flush=True)
"#,
            a_mark = serde_json::to_string(&beta_only_marker.display().to_string()).unwrap(),
            ab_mark = serde_json::to_string(&ab_marker.display().to_string()).unwrap(),
        ),
    )
    .unwrap();
    fs::write(
        repo.join("zeta.py"),
        format!(
            r#"# Prompt: prompts/zeta.prompt.md
import sys, json
setup = json.loads(next(sys.stdin))
print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
for line in sys.stdin:
    req = json.loads(line)
    op = req["call"]["op"]
    if op == "zeta_only":
        open({z_mark}, "a").write("1\n")
        print(json.dumps({{"id": req["id"], "result": {{"who": "zeta"}}}}), flush=True)
    else:
        print(json.dumps({{"id": req["id"], "port": {{"op": "sql.execute", "args": {{"statement": "all", "params": []}}}}}}), flush=True)
        rows = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({{"id": req["id"], "result": {{"who": "zeta", "rows": rows}}}}), flush=True)
"#,
            z_mark = serde_json::to_string(&zeta_only_marker.display().to_string()).unwrap(),
        ),
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (alpha): {
                        "kind": "door",
                        "start": ["python3", "alpha.py"],
                        "seed": "create table items(v integer)",
                        "actions": ["sql.execute"],
                        "statements": {"ins": "insert into items values (?)"}
                    },
                    (zeta): {
                        "kind": "door",
                        "start": ["python3", "zeta.py"],
                        "actions": ["sql.execute"],
                        "statements": {"all": "select v from items"}
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    for (story, title) in [
        ("alpha_only", "Alpha Only"),
        ("zeta_only", "Zeta Only"),
        ("ab", "Alpha Beta"),
    ] {
        fs::write(
            repo.join(format!("user_stories/{story}.md")),
            format!("# {title}\n\n## Acceptance criteria\n\n1. **ok** Passes.\n"),
        )
        .unwrap();
    }
    fs::write(
        repo.join("tests/alpha_only.json"),
        json!({"entry_path": alpha, "steps": [{"id": "a1", "op": "alpha_only", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("tests/zeta_only.json"),
        json!({"entry_path": zeta, "steps": [{"id": "z1", "op": "zeta_only", "input": {}, "checks": {"ok": [["result", "/who", "=", "zeta"]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("tests/ab.json"),
        json!({"entry_path": alpha, "steps": [
            {"id": "w", "entry_path": alpha, "op": "write", "input": {"v": 7}, "checks": {"ok": [["result", "/affectedRows", "=", 1]]}},
            {"id": "r", "entry_path": zeta, "op": "read", "input": {}, "checks": {"ok": [["result", "/rows", "=", [{"v": 7}]]]}}
        ]}).to_string(),
    )
    .unwrap();
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "-qm",
        "base",
    ]);

    let run_with_home = |h: &std::path::Path, args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", h)
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .args(args)
            .output()
            .unwrap()
    };

    // 1. Cold selection of `alpha_only` alone pulls in `ab.json` AND co-owner `zeta`
    // cleanly (never `mixed-session-unavailable`), without dragging in unrelated `zeta_only`.
    let out = run_with_home(home.path(), &["test", "alpha_only", "--approve-workspace"]);
    passed(&out);
    assert!(beta_only_marker.exists(), "alpha_only should have run");
    assert!(
        ab_marker.exists(),
        "ab should have run for cold alpha receipt"
    );
    assert!(
        !zeta_only_marker.exists(),
        "unrelated zeta_only must NOT have been pulled in by alpha"
    );

    // 2. Cold direct call on `zeta` (which sorts AFTER `alpha`) runs co-owner closure
    // and then invokes `zeta` (the requested primary owner), not `alpha`.
    let home2 = tempfile::tempdir().unwrap();
    let _ = fs::remove_file(&beta_only_marker);
    let _ = fs::remove_file(&ab_marker);
    let _ = fs::remove_file(&zeta_only_marker);
    passed(&run_with_home(
        home2.path(),
        &["test", "zeta_only", "--approve-workspace"],
    ));
    let direct = run_with_home(
        home2.path(),
        &[zeta, "--call", "zeta_only", "--input", "{}", "--json"],
    );
    passed(&direct);
    let val: serde_json::Value = serde_json::from_slice(&direct.stdout).unwrap();
    assert_eq!(val["result"]["who"], "zeta");

    // 3. Cold `--affected` run executes ONLY the affected Story (`alpha_only.json`)
    // and NEVER pulls in unrelated `ab.json` or `zeta_only.json`.
    let home3 = tempfile::tempdir().unwrap();
    let _ = fs::remove_file(&beta_only_marker);
    let _ = fs::remove_file(&ab_marker);
    let _ = fs::remove_file(&zeta_only_marker);
    // Approve workspace via a direct noop test on a non-affected run? No, use --approve-workspace right on --affected!
    fs::write(
        repo.join("tests/alpha_only.json"),
        json!({"entry_path": alpha, "steps": [{"id": "a1", "op": "alpha_only", "input": {"bump": 1}, "checks": {"ok": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();
    let affected = run_with_home(
        home3.path(),
        &[
            "test",
            "--affected",
            "--base",
            "HEAD",
            "--approve-workspace",
        ],
    );
    passed(&affected);
    assert!(beta_only_marker.exists(), "affected alpha_only must run");
    assert!(
        !ab_marker.exists(),
        "cold --affected must NOT pull in unrelated ab.json"
    );
    assert!(
        !zeta_only_marker.exists(),
        "cold --affected must NOT pull in unrelated zeta_only.json"
    );
}

#[test]
fn mixed_story_executes_ready_local_step_and_hosted_step_end_to_end() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let local_owner = "prompts/local_inc.prompt.md";
    let hosted_owner = "prompts/hosted_double.prompt.md";
    fs::write(repo.join(local_owner), "# Local Inc\n\nAdd one.\n").unwrap();
    fs::write(repo.join(hosted_owner), "# Hosted Double\n\nDouble n.\n").unwrap();
    let local_marker = home.path().join("local-ran");
    fs::write(
        repo.join("local_inc.py"),
        format!(
            r#"# Prompt: prompts/local_inc.prompt.md
import sys, json
setup = json.loads(next(sys.stdin))
print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
for line in sys.stdin:
    req = json.loads(line)
    open({mark}, "a").write(str(req["call"]["input"]["n"]) + "\n")
    print(json.dumps({{"id": req["id"], "result": {{"n": req["call"]["input"]["n"] + 1}}}}), flush=True)
"#,
            mark = serde_json::to_string(&local_marker.display().to_string()).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (local_owner): {"kind": "door", "start": ["python3", "local_inc.py"]}
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/local_only.md"),
        "# Local Only\n\n## Acceptance criteria\n\n1. **inc** Add one.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/local_only.json"),
        json!({"entry_path": local_owner, "steps": [{"id": "s1", "op": "inc", "input": {"n": 1}, "checks": {"inc": [["result", "/n", "=", 2]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/mixed.md"),
        "# Mixed\n\n## Acceptance criteria\n\n1. **local** Local inc.\n2. **hosted** Hosted double.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/mixed.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {"id": "s1", "entry_path": local_owner, "op": "inc", "input": {"n": 4}, "checks": {"local": [["result", "/n", "=", 5]]}},
                {"id": "s2", "entry_path": hosted_owner, "op": "double", "input": {"n": {"$step_result": {"step_id": "s1", "path": "/n"}}}, "checks": {"hosted": [["result", "/doubled", "=", 10]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();

    let hosted_log = home.path().join("hosted-calls.log");
    let runner = home.path().join("mixed_runner.mjs");
    fs::write(
        &runner,
        format!(
            r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] !== 'call' || !payload.interpreter_only) {{
  console.error('unexpected runner mode', process.argv[2], payload.interpreter_only);
  process.exit(5);
}}
fs.appendFileSync({log}, JSON.stringify({{prompt: payload.prompt, op: payload.operation, input: payload.input}}) + '\n');
console.log(JSON.stringify({{
  ok: true,
  result: {{ doubled: payload.input.n * 2 }},
  prompt: payload.prompt,
  operation: payload.operation,
  usage: {{ calls: 1 }}
}}));
"#,
            log = serde_json::to_string(&hosted_log.display().to_string()).unwrap()
        ),
    )
    .unwrap();

    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(args)
            .output()
            .unwrap()
    };

    // Approve & warm local_inc (runs local_only and mixed).
    let approved = run(&["test", "local_only", "--approve-workspace"]);
    passed(&approved);

    // Clear logs and run mixed Story end-to-end through the router!
    let _ = fs::remove_file(&local_marker);
    let _ = fs::remove_file(&hosted_log);
    let mixed = run(&["test", "mixed", "--json"]);
    passed(&mixed);
    let err_log = stderr(&mixed);
    assert!(
        err_log.contains(&format!("{local_owner}: local code (ready, 0 AI calls)")),
        "{err_log}"
    );
    assert!(
        err_log.contains(&format!("{hosted_owner}: Interpreter (prompt-only)")),
        "{err_log}"
    );
    let out_json: serde_json::Value = serde_json::from_slice(&mixed.stdout).unwrap();
    assert_eq!(out_json["engine"], "mixed");
    assert_eq!(out_json["accounting"]["total_turns"], 2);
    assert_eq!(out_json["accounting"]["local_ai_calls"], 0);
    assert_eq!(out_json["accounting"]["ai_calls"], 1);
    assert_eq!(out_json["prompt_proven"], false);

    assert_eq!(fs::read_to_string(&local_marker).unwrap(), "4\n");
    let calls_raw = fs::read_to_string(&hosted_log).unwrap();
    let calls: Vec<serde_json::Value> = calls_raw
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(calls.len(), 1, "only hosted step must invoke hosted runner");
    assert_eq!(calls[0]["prompt"], hosted_owner);
    assert_eq!(calls[0]["op"], "double");
    assert_eq!(calls[0]["input"]["n"], 5);

    // Mixed Story under --jit --offline must refuse honestly.
    let offline = run(&["test", "mixed", "--jit", "--offline"]);
    assert_eq!(offline.status.code(), Some(1), "{}", stderr(&offline));
    assert!(
        stderr(&offline).contains("mixed-session-unavailable"),
        "{}",
        stderr(&offline)
    );
}

#[test]
fn door_grading_checks_world_calls_and_expected_errors() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let owner = "prompts/bank.prompt.md";
    fs::write(
        repo.join(owner),
        "# Bank\n\nRecord moves and reject invalid ones.\n",
    )
    .unwrap();
    fs::write(
        repo.join("bank.py"),
        r#"# Prompt: prompts/bank.prompt.md
import sys, json
setup = json.loads(next(sys.stdin))
print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
for line in sys.stdin:
    req = json.loads(line)
    i = req["id"]
    op = req["call"]["op"]
    disk = req["call"]["input"]["disk"]
    print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins", "params": [disk]}}}), flush=True)
    sql_reply = json.loads(next(sys.stdin))["reply"]
    if op == "reject":
        print(json.dumps({"id": i, "error": {"code": "invalid_move", "message": "disk too large"}}), flush=True)
    else:
        print(json.dumps({"id": i, "port": {"op": "key-value.set", "args": {"key": "last_disk", "value": disk}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": sql_reply}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (owner): {
                        "kind": "door",
                        "start": ["python3", "bank.py"],
                        "seed": "create table moves(disk integer)",
                        "actions": ["sql.execute", "key-value.set"],
                        "statements": {"ins": "insert into moves values (?)"},
                        "errors": ["invalid_move"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/bank.md"),
        "# Bank\n\n## Acceptance criteria\n\n1. **saved** Row and KV saved with call counts.\n2. **rejected** Declared error rolls back DB.\n",
    )
    .unwrap();
    let passing_scenario = json!({
        "entry_path": owner,
        "steps": [
            {
                "id": "s1",
                "op": "save",
                "input": {"disk": 2},
                "checks": {
                    "saved": [
                        ["result", "/affectedRows", "=", 1],
                        ["world", "/moves", "=", [{"disk": 2}]],
                        ["world", "/tables/moves", "=", [{"disk": 2}]],
                        ["world", "/values/last_disk", "=", 2],
                        ["calls", "sql.execute", "=", 1],
                        ["calls", "key-value.set", "=", 1],
                        ["calls", "collection.put", "=", 0]
                    ]
                }
            },
            {
                "id": "s2",
                "op": "reject",
                "input": {"disk": 99},
                "expected_error": "invalid_move",
                "checks": {
                    "rejected": [
                        ["error", "/code", "=", "invalid_move"],
                        ["error", "/message", "=", "disk too large"],
                        ["world", "/moves", "=", [{"disk": 2}]],
                        ["calls", "sql.execute", "=", 1]
                    ]
                }
            }
        ]
    });
    fs::write(repo.join("tests/bank.json"), passing_scenario.to_string()).unwrap();

    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .args(args)
            .output()
            .unwrap()
    };

    passed(&run(&["test", "--approve-workspace"]));
    passed(&run(&["test", "bank"]));

    let run_fresh = |args: &[&str]| {
        let fresh_home = tempfile::tempdir().unwrap();
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", fresh_home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .args(args)
            .output()
            .unwrap()
    };

    // Deliberate break 1: wrong world expectation must fail grading.
    let mut bad_world = passing_scenario.clone();
    bad_world["steps"][0]["checks"]["saved"][1][3] = json!([{"disk": 999}]);
    fs::write(repo.join("tests/bank.json"), bad_world.to_string()).unwrap();
    let f1 = run_fresh(&["test", "bank", "--approve-workspace"]);
    assert_eq!(f1.status.code(), Some(1), "{}", stderr(&f1));
    assert!(stderr(&f1).contains("failed-contract"), "{}", stderr(&f1));

    // Deliberate break 2: wrong calls count must fail grading.
    let mut bad_calls = passing_scenario.clone();
    bad_calls["steps"][0]["checks"]["saved"][4][3] = json!(9);
    fs::write(repo.join("tests/bank.json"), bad_calls.to_string()).unwrap();
    let f2 = run_fresh(&["test", "bank", "--approve-workspace"]);
    assert_eq!(f2.status.code(), Some(1), "{}", stderr(&f2));
    assert!(stderr(&f2).contains("failed-contract"), "{}", stderr(&f2));

    // Deliberate break 3: unexpected declared Door error must fail grading.
    let mut bad_err = passing_scenario.clone();
    bad_err["steps"][1]
        .as_object_mut()
        .unwrap()
        .remove("expected_error");
    bad_err["steps"][1]["checks"]["rejected"] = json!([["world", "/moves", "=", [{"disk": 2}]]]);
    fs::write(repo.join("tests/bank.json"), bad_err.to_string()).unwrap();
    let f3 = run_fresh(&["test", "bank", "--approve-workspace"]);
    assert_eq!(f3.status.code(), Some(1), "{}", stderr(&f3));
    assert!(stderr(&f3).contains("failed-contract"), "{}", stderr(&f3));
}

#[test]
fn transport_mcp_and_door_failures_invalidate_warm_receipt() {
    for kind in ["door", "mcp"] {
        let home = tempfile::tempdir().unwrap();
        let repo = home.path().join("project");
        for dir in ["prompts", "tests", "user_stories"] {
            fs::create_dir_all(repo.join(dir)).unwrap();
        }
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(["init", "-q"])
                .output()
                .unwrap(),
        );
        let owner = "prompts/flaky.prompt.md";
        let trigger = home.path().join("fail-trigger");
        fs::write(repo.join(owner), "# Flaky\n\nIncrement n.\n").unwrap();
        fs::write(
            repo.join("user_stories/flaky.md"),
            "# Flaky\n\n## Acceptance criteria\n\n1. **ok** Increment n.\n",
        )
        .unwrap();
        fs::write(
            repo.join("tests/flaky.json"),
            json!({"entry_path": owner, "steps": [{"id": "s1", "op": "inc", "input": {"n": 2}, "checks": {"ok": [["result", "/n", "=", 3]]}}]}).to_string(),
        )
        .unwrap();
        fs::write(
            repo.join("flaky.py"),
            format!(
                r#"# Prompt: prompts/flaky.prompt.md
import sys, json, os
trigger = {trig}
for line in sys.stdin:
    req = json.loads(line)
    if 'setup' in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    if 'id' not in req:
        continue
    i = req['id']
    if 'call' in req:
        if os.path.exists(trigger):
            print(json.dumps({{"id": i, "port": {{"op": "sql.execute", "args": {{"statement": "ins", "params": [1]}}}}}}), flush=True)
            next(sys.stdin)
            sys.exit(0)
        print(json.dumps({{"id": i, "result": {{"n": req["call"]["input"]["n"] + 1}}}}), flush=True)
    else:
        reply = {{"jsonrpc": "2.0", "id": i}}
        if req["method"] == "tools/call":
            if os.path.exists(trigger):
                reply["result"] = {{"isError": True}}
            else:
                reply["result"] = {{"structuredContent": {{"n": req["params"]["arguments"]["n"] + 1}}}}
        else:
            reply["result"] = {{}}
        print(json.dumps(reply), flush=True)
"#,
                trig = serde_json::to_string(&trigger.display().to_string()).unwrap()
            ),
        )
        .unwrap();
        let target = if kind == "door" {
            json!({
                "kind": "door",
                "start": ["python3", "flaky.py"],
                "seed": "create table log(v integer)",
                "actions": ["sql.execute"],
                "statements": {"ins": "insert into log values (?)"}
            })
        } else {
            json!({
                "kind": "mcp",
                "start": ["python3", "flaky.py"]
            })
        };
        fs::write(
            repo.join("pdd.json"),
            json!({"code": {"targets": {(owner): target}}}).to_string(),
        )
        .unwrap();

        let run = |args: &[&str]| {
            Command::new(BIN)
                .current_dir(&repo)
                .env_clear()
                .env("HOME", home.path())
                .env("PATH", test_path())
                .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
                .args(args)
                .output()
                .unwrap()
        };

        // 1. Mint warm passing receipt and confirm warm run succeeds.
        passed(&run(&["test", "--approve-workspace"]));
        let warm = run(&["test", "flaky"]);
        passed(&warm);
        assert!(stderr(&warm).contains("ready"), "{}", stderr(&warm));

        // 2. Trigger transport/Door lost reply or MCP tool error on the EXACT SAME repo bytes.
        fs::write(&trigger, "fail\n").unwrap();
        let broken = run(&["test", "flaky"]);
        assert_eq!(broken.status.code(), Some(1), "{kind}: {}", stderr(&broken));
        let expected_err = if kind == "door" {
            "uncertain-effect"
        } else {
            "tool-error"
        };
        assert!(
            stderr(&broken).contains(expected_err),
            "{kind}: {}",
            stderr(&broken)
        );

        // 3. Remove trigger without modifying any repo file: warm passing receipt MUST be gone
        // and the next run on the same bytes MUST be blocked with `failed-contract`.
        fs::remove_file(&trigger).unwrap();
        let blocked = run(&["test", "flaky"]);
        assert_eq!(
            blocked.status.code(),
            Some(1),
            "{kind}: {}",
            stderr(&blocked)
        );
        assert!(
            stderr(&blocked).contains("blocked:")
                && stderr(&blocked).contains("failed-contract")
                && !stderr(&blocked).contains("local code"),
            "{kind}: stale warm receipt survived! stderr={}",
            stderr(&blocked)
        );
    }
}

#[test]
fn live_local_bypasses_jit_interception_with_matching_binding() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let owner = "prompts/inc.prompt.md";
    fs::write(repo.join(owner), "# Inc\n\nReturn n + 1.\n").unwrap();
    fs::write(
        repo.join("user_stories/inc.md"),
        "# Inc\n\n## Acceptance criteria\n\n1. **inc** Return n + 1.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/inc.json"),
        json!({"entry_path": owner, "steps": [{"id": "s1", "op": "inc", "input": {"n": 2}, "checks": {"inc": [["result", "/n", "=", 3]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("inc.py"),
        "# Prompt: prompts/inc.prompt.md\nprint('ok')\n",
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({"code": {"targets": {(owner): {"kind": "cli", "start": ["python3", "inc.py"]}}}})
            .to_string(),
    )
    .unwrap();

    let out = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
        .args(["test", "--live-local"])
        .output()
        .unwrap();
    let log = stderr(&out);
    assert!(
        !log.contains("unsupported local options") && !log.contains("blocked:"),
        "pdd test --live-local must bypass JIT interception: {log}"
    );
}

#[test]
fn page_opens_browser_with_opt_outs_and_bare_serve_defaults_to_8080() {
    use std::io::{BufRead, BufReader, Read, Write};
    use std::os::unix::fs::PermissionsExt;
    use std::process::Stdio;
    use std::time::{Duration, Instant};

    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    let fake_bin = home.path().join("fake-bin");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    fs::create_dir_all(&fake_bin).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let owner = "prompts/web.prompt.md";
    fs::write(repo.join(owner), "# Web\n\nServe add.\n").unwrap();
    fs::write(
        repo.join("user_stories/web.md"),
        "# Web\n\n## Acceptance criteria\n\n1. **add** Add one.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/web.json"),
        json!({"entry_path": owner, "steps": [{"id": "s1", "op": "add", "input": {"n": 2}, "checks": {"add": [["result", "/n", "=", 3]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("web.py"),
        r#"# Prompt: prompts/web.prompt.md
import json, os
from http.server import BaseHTTPRequestHandler, HTTPServer
class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_GET(self):
        self.send_response(200); self.end_headers(); self.wfile.write(b'ok')
    def do_POST(self):
        data = json.loads(self.rfile.read(int(self.headers['content-length'])))
        self.send_response(200); self.end_headers(); self.wfile.write(json.dumps({'n': data['n'] + 1}).encode())
HTTPServer(('127.0.0.1', int(os.environ['PORT'])), Handler).serve_forever()
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({"entry": owner, "code": {"targets": {(owner): {"kind": "http", "start": ["python3", "web.py"]}}}}).to_string(),
    )
    .unwrap();

    let browser_log = home.path().join("browser.log");
    let launcher = format!("#!/bin/sh\necho \"$1\" >> '{}'\n", browser_log.display());
    for name in ["xdg-open", "open"] {
        let p = fake_bin.join(name);
        fs::write(&p, &launcher).unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let path_with_fake = format!("{}:{}", fake_bin.display(), test_path());

    let spawn_cli = |args: &[&str], extra_env: &[(&str, &str)]| {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&repo)
            .args(args)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", &path_with_fake)
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        cmd.spawn().unwrap()
    };

    let approve = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", &path_with_fake)
        .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
        .args(["test", "--approve-workspace"])
        .output()
        .unwrap();
    passed(&approve);

    let stop_supervised = |mut child: std::process::Child| {
        let web_path = repo.join("web.py");
        let orig = fs::read_to_string(&web_path).unwrap();
        fs::write(&web_path, format!("{orig}\n# stop\n")).unwrap();
        let _ = child.wait();
        fs::write(&web_path, orig).unwrap();
    };

    // 1. `--page` opens the browser with the printed URL when DISPLAY is present.
    let mut p = spawn_cli(&[owner, "--page"], &[("DISPLAY", ":0")]);
    let mut url = String::new();
    BufReader::new(p.stdout.take().unwrap())
        .read_line(&mut url)
        .unwrap();
    let url = url.trim().to_string();
    assert!(url.starts_with("http://127.0.0.1:"), "{url}");
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline && !browser_log.exists() {
        std::thread::sleep(Duration::from_millis(25));
    }
    stop_supervised(p);
    assert_eq!(
        fs::read_to_string(&browser_log).unwrap_or_default().trim(),
        url
    );

    // 2. `--page --no-open`, `PDD_NO_BROWSER=1`, and headless Linux suppress browser launch.
    for (args, env_pairs) in [
        (vec![owner, "--page", "--no-open"], vec![("DISPLAY", ":0")]),
        (
            vec![owner, "--page"],
            vec![("DISPLAY", ":0"), ("PDD_NO_BROWSER", "1")],
        ),
        (vec![owner, "--page"], vec![]),
        (vec![owner, "--serve", "0"], vec![("DISPLAY", ":0")]),
    ] {
        let _ = fs::remove_file(&browser_log);
        let mut child = spawn_cli(&args, &env_pairs);
        let mut line = String::new();
        BufReader::new(child.stdout.take().unwrap())
            .read_line(&mut line)
            .unwrap();
        assert!(line.trim().starts_with("http://127.0.0.1:"), "{line}");
        std::thread::sleep(Duration::from_millis(150));
        stop_supervised(child);
        assert!(
            !browser_log.exists(),
            "{args:?} {env_pairs:?} should not have opened browser"
        );
    }

    // 3. Bare `--serve` defaults to port 8080 when 8080 is available.
    if let Ok(listener) = std::net::TcpListener::bind(("127.0.0.1", 8080)) {
        drop(listener);
        let _ = fs::remove_file(&browser_log);
        let mut child = spawn_cli(&[owner, "--serve"], &[("DISPLAY", ":0")]);
        let mut line = String::new();
        BufReader::new(child.stdout.take().unwrap())
            .read_line(&mut line)
            .unwrap();
        assert_eq!(line.trim(), "http://127.0.0.1:8080");
        let mut stream = std::net::TcpStream::connect("127.0.0.1:8080").unwrap();
        stream
            .write_all(b"POST /add HTTP/1.0\r\nContent-Length: 7\r\n\r\n{\"n\":4}")
            .unwrap();
        let mut response = String::new();
        stream.read_to_string(&mut response).unwrap();
        assert!(response.ends_with(r#"{"n": 5}"#), "{response}");
        stop_supervised(child);
        assert!(!browser_log.exists(), "bare --serve must not open browser");
    }
}
