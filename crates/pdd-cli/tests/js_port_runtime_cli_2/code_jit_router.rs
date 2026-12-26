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
        "user.name=Serhan Asad",
        "-c",
        "user.email=95069916+Serhan-Asad@users.noreply.github.com",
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
                for mode in ["--serve", "--page"] {
                    let mut p = run(&[owner, mode]).stdout(Stdio::piped()).spawn().unwrap();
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
