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
import readline from 'node:readline';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] !== 'mcp' || !payload.interpreter_only) process.exit(1);
const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  if (!line.trim()) continue;
  const req = JSON.parse(line);
  if (req.method === 'initialize') {
    console.log(JSON.stringify({ jsonrpc: '2.0', id: req.id, result: { protocolVersion: '2024-11-05', capabilities: { tools: {} }, serverInfo: { name: 'pdd-try', version: 'test' } } }));
  } else if (req.method === 'tools/list') {
    console.log(JSON.stringify({ jsonrpc: '2.0', id: req.id, result: { tools: [{ name: 'try_open', description: 'Interpreter MCP', inputSchema: { type: 'object', properties: {} } }] } }));
  }
}
"#,
    )
    .unwrap();
    let check_mcp = || {
        use std::io::Write;
        let mut child = process(BIN)
            .arg("mcp")
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        {
            let mut stdin = child.stdin.take().unwrap();
            writeln!(
                stdin,
                r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"protocolVersion":"2024-11-05","capabilities":{{}},"clientInfo":{{"name":"router-test","version":"1.0"}}}}}}"#
            )
            .unwrap();
            writeln!(stdin, r#"{{"jsonrpc":"2.0","id":2,"method":"tools/list"}}"#).unwrap();
        }
        let out = child.wait_with_output().unwrap();
        passed(&out);
        let stdout_str = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout_str.contains("Interpreter MCP") && stdout_str.contains("pdd_billing_status"),
            "expected merged interpreter + native MCP tools, got: {stdout_str}"
        );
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
    // Forced interpretation (--no-jit / --interpreter-only) must refuse legacy local
    // execution under --target code and --target both (code-space-jit-router.prompt.md:64-66).
    for flag in ["--no-jit", "--interpreter-only"] {
        let code_forced = run(&["code", flag]);
        assert_eq!(
            code_forced.status.code(),
            Some(1),
            "{}",
            stderr(&code_forced)
        );
        assert!(
            stderr(&code_forced).contains("blocked: forced"),
            "{}",
            stderr(&code_forced)
        );
        assert!(
            !stderr(&code_forced).lines().any(|l| l == "local code"),
            "{}",
            stderr(&code_forced)
        );
    }
    let both = run(&["both"]);
    passed(&both);
    assert!(
        stderr(&both).contains("local code + Interpreter"),
        "{}",
        stderr(&both)
    );
    for flag in ["--no-jit", "--interpreter-only"] {
        let both_forced = run(&["both", flag]);
        assert_eq!(
            both_forced.status.code(),
            Some(1),
            "{}",
            stderr(&both_forced)
        );
        assert!(
            stderr(&both_forced).contains("blocked: forced"),
            "{}",
            stderr(&both_forced)
        );
        assert!(
            !stderr(&both_forced).contains("local code + Interpreter"),
            "{}",
            stderr(&both_forced)
        );
    }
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
    fs::write(
        repo.join("alpha.py"),
        r#"# Prompt: prompts/alpha.prompt.md
import sys, json
for line in sys.stdin:
    req = json.loads(line)
    op = req["call"]["op"]
    if op == "alpha_only":
        print(json.dumps({"id": req["id"], "result": {"ok": True}}), flush=True)
    else:
        print(json.dumps({"id": req["id"], "port": {"op": "sql.execute", "args": {"statement": "ins", "params": [req["call"]["input"]["v"]]}}}), flush=True)
        reply = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": req["id"], "result": reply}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("zeta.py"),
        r#"# Prompt: prompts/zeta.prompt.md
import sys, json
for line in sys.stdin:
    req = json.loads(line)
    op = req["call"]["op"]
    if op == "zeta_only":
        print(json.dumps({"id": req["id"], "result": {"who": "zeta"}}), flush=True)
    else:
        print(json.dumps({"id": req["id"], "port": {"op": "sql.execute", "args": {"statement": "all", "params": []}}}), flush=True)
        rows = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": req["id"], "result": {"who": "zeta", "rows": rows}}), flush=True)
"#,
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
    let out = run_with_home(
        home.path(),
        &["test", "alpha_only", "--approve-workspace", "--json"],
    );
    passed(&out);
    let out_json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let out_err = stderr(&out);
    assert!(
        out_err.contains("prompts/alpha.prompt.md: local code")
            && out_err.contains("prompts/zeta.prompt.md: local code"),
        "cold alpha_only should warm co-owner closure (alpha + zeta via ab.json): {out_err}"
    );
    // alpha_only (1 step) + ab (2 steps) = 3 turns; unrelated zeta_only (1 step) would make 4.
    assert_eq!(
        out_json["accounting"]["total_turns"], 3,
        "unrelated zeta_only must NOT have been pulled in by alpha: {out_json}"
    );

    // 2. Cold direct call on `zeta` (which sorts AFTER `alpha`) runs co-owner closure
    // and then invokes `zeta` (the requested primary owner), not `alpha`.
    let home2 = tempfile::tempdir().unwrap();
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
            "--json",
        ],
    );
    passed(&affected);
    let aff_json: serde_json::Value = serde_json::from_slice(&affected.stdout).unwrap();
    let aff_err = stderr(&affected);
    assert!(
        aff_err.contains("prompts/alpha.prompt.md: local code"),
        "affected alpha_only must run: {aff_err}"
    );
    assert!(
        !aff_err.contains("prompts/zeta.prompt.md: local code"),
        "cold --affected must NOT pull in unrelated ab.json / zeta: {aff_err}"
    );
    assert_eq!(
        aff_json["accounting"]["total_turns"], 1,
        "cold --affected must run only alpha_only (1 step): {aff_json}"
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
    fs::write(
        repo.join("local_inc.py"),
        r#"# Prompt: prompts/local_inc.prompt.md
import sys, json
for line in sys.stdin:
    req = json.loads(line)
    print(json.dumps({"id": req["id"], "result": {"n": req["call"]["input"]["n"] + 1}}), flush=True)
"#,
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
  base_world_revision: payload.expected_world_revision,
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
                        ["world", "/moves", "=", [{"disk": 2}, {"disk": 99}]],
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
        .args(["test", "--sandbox", "os"])
        .output()
        .unwrap();
    let log = stderr(&out);
    assert!(
        !log.contains("unsupported local options") && !log.contains("blocked:"),
        "pdd test --sandbox os must bypass JIT interception: {log}"
    );
    let out_mock = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
        .args(["test", "--mock"])
        .output()
        .unwrap();
    let mock_log = stderr(&out_mock);
    assert!(
        !mock_log.contains("unsupported local options") && !mock_log.contains("blocked:"),
        "pdd test --mock must bypass JIT interception: {mock_log}"
    );
}

#[test]
fn page_opens_browser_with_opt_outs_and_bare_serve_defaults_to_8080() {
    use std::io::{BufRead, BufReader, Read, Write};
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
        crate::test_executable::write_executable(&p, &launcher, 0o755);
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
    let mut no_open_cases = vec![
        (vec![owner, "--page", "--no-open"], vec![("DISPLAY", ":0")]),
        (
            vec![owner, "--page"],
            vec![("DISPLAY", ":0"), ("PDD_NO_BROWSER", "1")],
        ),
        (vec![owner, "--serve", "0"], vec![("DISPLAY", ":0")]),
    ];
    #[cfg(not(target_os = "macos"))]
    no_open_cases.push((vec![owner, "--page"], vec![]));
    for (args, env_pairs) in no_open_cases {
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

#[test]
fn mixed_story_shares_sqlite_world_across_engines_rejects_stale_revision_and_reports_null_unknown_usage(
) {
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
    let local_owner = "prompts/local_db.prompt.md";
    let hosted_owner = "prompts/hosted_db.prompt.md";
    fs::write(repo.join(local_owner), "# Local DB Door\n").unwrap();
    fs::write(repo.join(hosted_owner), "# Hosted Enrich\n").unwrap();
    fs::write(
        repo.join("local_db.py"),
        r#"# Prompt: prompts/local_db.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    inp = req["call"]["input"]
    if op == "put":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins", "params": {"id": inp["id"], "val": inp["val"]}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"stored": inp["val"]}}), flush=True)
    elif op == "read_all":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "all", "params": {}}}}), flush=True)
        reply = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"count": len(reply), "rows": reply}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (local_owner): {
                        "kind": "door",
                        "start": ["python3", "-u", "local_db.py"],
                        "actions": ["sql.execute"],
                        "seed": "CREATE TABLE items (id INTEGER PRIMARY KEY, val TEXT NOT NULL)",
                        "statements": {
                            "ins": "INSERT INTO items (id, val) VALUES (:id, :val)",
                            "all": "SELECT id, val FROM items ORDER BY id"
                        }
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/local_only.md"),
        "# Local only\n\n## Acceptance criteria\n\n1. **store** Stores row.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/local_only.json"),
        json!({
            "entry_path": local_owner,
            "steps": [{
                "id": "s1",
                "op": "put",
                "input": {"id": 1, "val": "seed"},
                "checks": {"store": [["result", "/stored", "=", "seed"]]}
            }]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/mixed_world.md"),
        "# Mixed world\n\n## Acceptance criteria\n\n1. **w1** Local write.\n2. **w2** Hosted reads local row and writes second row.\n3. **w3** Local reads hosted row.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/mixed_world.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {
                    "id": "s1",
                    "entry_path": local_owner,
                    "op": "put",
                    "input": {"id": 1, "val": "from_local"},
                    "checks": {"w1": [["result", "/stored", "=", "from_local"]]}
                },
                {
                    "id": "s2",
                    "entry_path": hosted_owner,
                    "op": "enrich",
                    "input": {},
                    "checks": {"w2": [["result", "/seen_local", "=", "from_local"]]}
                },
                {
                    "id": "s3",
                    "entry_path": local_owner,
                    "op": "read_all",
                    "input": {},
                    "checks": {"w3": [["result", "/count", "=", 2], ["result", "/rows/1/val", "=", "from_hosted"]]}
                }
            ]
        })
        .to_string(),
    )
    .unwrap();

    let runner = home.path().join("world_runner.mjs");
    fs::write(
        &runner,
        r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
const items = payload.world?.items ?? [];
if (payload.expected_world_revision !== 1 || items.length !== 1 || items[0].val !== 'from_local') {
  console.error('missing shared world or revision', JSON.stringify({rev: payload.expected_world_revision, items}));
  process.exit(5);
}
const mode = process.env.TEST_WORLD_MODE || 'ok';
if (mode === 'stale_rev') {
  console.log(JSON.stringify({
    ok: true,
    result: { seen_local: items[0].val },
    base_world_revision: 0,
    world: { items: [...items, { id: 2, val: 'from_hosted' }] },
    usage: { calls: 1 }
  }));
} else if (mode === 'no_usage') {
  console.log(JSON.stringify({
    ok: true,
    result: { seen_local: items[0].val },
    base_world_revision: payload.expected_world_revision,
    world: { items: [...items, { id: 2, val: 'from_hosted' }] }
  }));
} else {
  console.log(JSON.stringify({
    ok: true,
    result: { seen_local: items[0].val },
    base_world_revision: payload.expected_world_revision,
    world: { items: [...items, { id: 2, val: 'from_hosted' }] },
    usage: { calls: 1 }
  }));
}
"#,
    )
    .unwrap();

    let run_mode = |mode: &str, args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("TEST_WORLD_MODE", mode)
            .args(args)
            .output()
            .unwrap()
    };

    // Approve and run mixed_world: local SQLite write -> hosted reads payload.world -> hosted updates world -> local SQLite reads hosted row!
    passed(&run_mode(
        "ok",
        &["test", "local_only", "--approve-workspace"],
    ));
    let ok = run_mode("ok", &["test", "mixed_world", "--json"]);
    passed(&ok);
    let ok_json: serde_json::Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(ok_json["engine"], "mixed");
    assert_eq!(ok_json["accounting"]["total_turns"], 3);
    assert_eq!(ok_json["accounting"]["ai_calls"], 1);
    assert_eq!(ok_json["ai_calls"], 1);

    // P2 #1: Missing hosted `usage.calls` must report `null`, never `0`.
    let no_usage = run_mode("no_usage", &["test", "mixed_world", "--json"]);
    passed(&no_usage);
    let nu_json: serde_json::Value = serde_json::from_slice(&no_usage.stdout).unwrap();
    assert_eq!(nu_json["accounting"]["total_turns"], 3);
    assert_eq!(nu_json["accounting"]["local_ai_calls"], 0);
    assert!(nu_json["accounting"]["ai_calls"].is_null(), "{nu_json}");
    assert!(nu_json["ai_calls"].is_null(), "{nu_json}");

    // P1 #1: Stale hosted reply revision must be rejected with `revision-mismatch`.
    let stale = run_mode("stale_rev", &["test", "mixed_world"]);
    assert_eq!(stale.status.code(), Some(1), "{}", stderr(&stale));
    assert!(
        stderr(&stale).contains("revision-mismatch"),
        "{}",
        stderr(&stale)
    );
}

#[test]
fn failed_contract_preserves_baseline_for_ci_stale_and_conflict() {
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
    let fail_flag = home.path().join("fail_now");
    fs::write(repo.join(owner), "# Inc v1\n").unwrap();
    fs::write(
        repo.join("inc_door.py"),
        format!(
            r#"# Prompt: prompts/inc.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    if os.path.exists({flag}):
        sys.exit(1)
    n = req["call"]["input"]["n"]
    print(json.dumps({{"id": req["id"], "result": {{"n": n + 1}}}}), flush=True)
"#,
            flag = serde_json::to_string(&fail_flag.display().to_string()).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/inc.md"),
        "# Inc\n\n## Acceptance criteria\n\n1. **inc** Increments.\n",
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
        repo.join("pdd.json"),
        json!({"code": {"targets": {(owner): {"kind": "door", "start": ["python3", "-u", "inc_door.py"]}}}}).to_string(),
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

    // 1. Warm passing receipt at (P1, C1).
    passed(&run(&["test", "inc", "--approve-workspace"]));

    // 2. Trigger transient failure on same (P1, C1) -> records failed contract.
    fs::write(&fail_flag, "1").unwrap();
    let failed = run(&["test", "inc"]);
    assert_eq!(failed.status.code(), Some(1), "{}", stderr(&failed));
    let _ = fs::remove_file(&fail_flag);
    let blocked_failed = run(&["test", "inc"]);
    assert_eq!(
        blocked_failed.status.code(),
        Some(1),
        "{}",
        stderr(&blocked_failed)
    );
    assert!(
        stderr(&blocked_failed).contains("failed-contract"),
        "{}",
        stderr(&blocked_failed)
    );

    // 3. Edit ONLY the prompt -> baseline must still be remembered so `--ci --no-jit` blocks `ci-stale`!
    fs::write(repo.join(owner), "# Inc v2\n").unwrap();
    let ci_stale = run(&["test", "--ci", "--no-jit", "inc"]);
    assert_eq!(ci_stale.status.code(), Some(1), "{}", stderr(&ci_stale));
    assert!(
        stderr(&ci_stale).contains("ci-stale"),
        "prompt edit after failure must trigger ci-stale, got: {}",
        stderr(&ci_stale)
    );

    // 4. Also edit owned code -> baseline must detect two-sided `conflict` instead of cold verification!
    let code_src = fs::read_to_string(repo.join("inc_door.py")).unwrap();
    fs::write(repo.join("inc_door.py"), format!("{code_src}\n# edited\n")).unwrap();
    let conflict = run(&["test", "inc"]);
    assert_eq!(conflict.status.code(), Some(1), "{}", stderr(&conflict));
    assert!(
        stderr(&conflict).contains("conflict"),
        "prompt+code edit after failure must trigger conflict, got: {}",
        stderr(&conflict)
    );
}

#[test]
fn prompt_only_steps_never_mint_local_receipt_or_local_label() {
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
    let owner_a = "prompts/a.prompt.md";
    let owner_b = "prompts/b.prompt.md";
    fs::write(repo.join(owner_a), "# A\n").unwrap();
    fs::write(repo.join(owner_b), "# B\n").unwrap();
    fs::write(
        repo.join("a_door.py"),
        r#"# Prompt: prompts/a.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"ok": "a"}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("b_door.py"),
        r#"# Prompt: prompts/b.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"ok": "WRONG_LOCAL_B"}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (owner_a): {"kind": "door", "start": ["python3", "-u", "a_door.py"]},
                    (owner_b): {"kind": "door", "start": ["python3", "-u", "b_door.py"]}
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/po.md"),
        "# PO\n\n## Acceptance criteria\n\n1. **c1** A runs locally.\n2. **c2** B runs prompt-only.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/po.json"),
        json!({
            "entry_path": owner_a,
            "steps": [
                {"id": "s1", "entry_path": owner_a, "op": "go", "input": {}, "checks": {"c1": [["result", "/ok", "=", "a"]]}},
                {"id": "s2", "entry_path": owner_b, "op": "go", "target": "prompt", "input": {}, "checks": {"c2": [["result", "/ok", "=", "b"]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();

    let runner = home.path().join("po_runner.mjs");
    fs::write(
        &runner,
        r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
console.log(JSON.stringify({ ok: true, result: { ok: 'b' }, base_world_revision: payload.expected_world_revision, usage: { calls: 1 } }));
"#,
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

    let out = run(&["test", "po", "--approve-workspace"]);
    passed(&out);
    let log = stderr(&out);
    assert!(
        log.contains(&format!(
            "{owner_a}: local code (verified Stories, 0 AI calls)"
        )),
        "{log}"
    );
    assert!(
        !log.contains(&format!("{owner_b}: local code")),
        "unexecuted prompt-only owner B must NOT print local code label: {log}"
    );

    // Because B never ran locally, B must NOT have a passing receipt (direct --call offline fails).
    let offline_b = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
        .args([
            "door", "check", owner_b, "--call", "go", "--input", "{}", "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(offline_b.status.code(), Some(1), "{}", stderr(&offline_b));
    let off_json: serde_json::Value = serde_json::from_slice(&offline_b.stdout).unwrap();
    assert_eq!(
        off_json["engine"], "blocked",
        "B must not be treated as ready/warm: {off_json}"
    );
}

#[test]
fn mixed_story_enforces_max_total_calls_across_hosted_steps_and_hosted_batch() {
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
    let local_owner = "prompts/local_step.prompt.md";
    let hosted_owner = "prompts/hosted_step.prompt.md";
    fs::write(repo.join(local_owner), "# Local\n").unwrap();
    fs::write(repo.join(hosted_owner), "# Hosted\n").unwrap();
    fs::write(
        repo.join("local_step.py"),
        r#"# Prompt: prompts/local_step.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"n": 1}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({"code": {"targets": {(local_owner): {"kind": "door", "start": ["python3", "-u", "local_step.py"]}}}}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/two_hosted.md"),
        "# Two hosted\n\n## Acceptance criteria\n\n1. **c1** Local.\n2. **c2** Hosted 1.\n3. **c3** Hosted 2.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/two_hosted.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {"id": "s1", "entry_path": local_owner, "op": "go", "input": {}, "checks": {"c1": [["result", "/n", "=", 1]]}},
                {"id": "s2", "entry_path": hosted_owner, "op": "h1", "input": {}, "checks": {"c2": [["result", "/ok", "=", true]]}},
                {"id": "s3", "entry_path": hosted_owner, "op": "h2", "input": {}, "checks": {"c3": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/one_hosted.md"),
        "# One hosted\n\n## Acceptance criteria\n\n1. **c1** Local.\n2. **c2** Hosted 1.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/one_hosted.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {"id": "s1", "entry_path": local_owner, "op": "go", "input": {}, "checks": {"c1": [["result", "/n", "=", 1]]}},
                {"id": "s2", "entry_path": hosted_owner, "op": "h1", "input": {}, "checks": {"c2": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/hosted_only.md"),
        "# Hosted only\n\n## Acceptance criteria\n\n1. **c1** Pure hosted.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/hosted_only.json"),
        json!({
            "entry_path": hosted_owner,
            "steps": [{"id": "s1", "entry_path": hosted_owner, "op": "h1", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    )
    .unwrap();

    let call_log = home.path().join("calls.log");
    let runner = home.path().join("budget_runner.mjs");
    fs::write(
        &runner,
        format!(
            r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
fs.appendFileSync({log}, JSON.stringify({{cmd: process.argv[2], op: payload.operation, max_calls: payload.max_calls, max_total_calls: payload.options?.['--max-total-calls']}}) + '\n');
if (process.argv[2] === 'call') {{
  console.log(JSON.stringify({{ ok: true, result: {{ ok: true }}, base_world_revision: payload.expected_world_revision, usage: {{ calls: 1 }} }}));
}} else {{
  console.log(JSON.stringify({{ exit_code: 0 }}));
}}
"#,
            log = serde_json::to_string(&call_log.display().to_string()).unwrap()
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

    // Approve & warm local_step.
    passed(&run(&["test", "one_hosted", "--approve-workspace"]));

    // 1. `--max-total-calls 1` on a Story with 2 hosted steps must stop after 1 hosted call!
    let _ = fs::remove_file(&call_log);
    let capped_steps = run(&["test", "two_hosted", "--max-total-calls", "1"]);
    assert_eq!(
        capped_steps.status.code(),
        Some(1),
        "{}",
        stderr(&capped_steps)
    );
    assert!(
        stderr(&capped_steps).contains("max-total-calls-exceeded"),
        "{}",
        stderr(&capped_steps)
    );
    let logged: Vec<serde_json::Value> = fs::read_to_string(&call_log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        logged.len(),
        1,
        "must stop before submitting second hosted step: {logged:?}"
    );

    // 2. Mixed Story (1 hosted call) + hosted_only Story with `--max-total-calls 1` must NOT start hosted_only!
    let _ = fs::remove_file(&call_log);
    let capped_batch = run(&[
        "test",
        "one_hosted",
        "hosted_only",
        "--max-total-calls",
        "1",
    ]);
    assert_eq!(
        capped_batch.status.code(),
        Some(1),
        "{}",
        stderr(&capped_batch)
    );
    assert!(
        stderr(&capped_batch).contains("max-total-calls-exceeded"),
        "{}",
        stderr(&capped_batch)
    );
    let logged2: Vec<serde_json::Value> = fs::read_to_string(&call_log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        logged2.len(),
        1,
        "hosted_only batch must not be dispatched when budget exhausted: {logged2:?}"
    );

    // 3. With `--max-total-calls 3`, hosted_only receives remaining budget `2` (3 - 1 = 2)!
    let _ = fs::remove_file(&call_log);
    let passed_batch = run(&[
        "test",
        "one_hosted",
        "hosted_only",
        "--max-total-calls",
        "3",
    ]);
    passed(&passed_batch);
    let logged3: Vec<serde_json::Value> = fs::read_to_string(&call_log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(logged3.len(), 2, "{logged3:?}");
    assert_eq!(logged3[1]["cmd"], "check");
    assert_eq!(logged3[1]["max_total_calls"], 2);
}

#[test]
fn target_code_runs_combined_legacy_and_jit_selection() {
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
    let legacy_owner = "prompts/legacy.prompt.md";
    let jit_owner = "prompts/jit.prompt.md";
    let unbound_owner = "prompts/unbound.prompt.md";
    let legacy_marker = home.path().join("legacy_ran");
    let jit_marker = home.path().join("jit_ran");
    fs::write(repo.join(legacy_owner), "# Legacy\n").unwrap();
    fs::write(repo.join(jit_owner), "# JIT\n").unwrap();
    fs::write(repo.join(unbound_owner), "# Unbound\n").unwrap();
    fs::write(
        repo.join("legacy.py"),
        format!(
            "import pathlib, sys\npathlib.Path({m}).write_text('legacy')\nprint('legacy-ok')\n",
            m = serde_json::to_string(&legacy_marker.display().to_string()).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("jit.py"),
        format!(
            "# Prompt: prompts/jit.prompt.md\nimport pathlib\npathlib.Path({m}).write_text('jit')\nprint('jit-ok')\n",
            m = serde_json::to_string(&jit_marker.display().to_string()).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/legacy.md"),
        "# Legacy\n\n## Acceptance criteria\n\n1. **leg** Legacy runs.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/legacy.json"),
        json!({
            "entry_path": legacy_owner,
            "steps": [{"id": "s1", "op": "run", "input": {"argv": []}, "checks": {"leg": [["result", "/stdout", "=", "legacy-ok\n"]]}}]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/jit.md"),
        "# JIT\n\n## Acceptance criteria\n\n1. **jit** JIT runs.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/jit.json"),
        json!({
            "entry_path": jit_owner,
            "steps": [{"id": "s1", "op": "run", "input": {"argv": []}, "checks": {"jit": [["result", "/stdout", "=", "jit-ok\n"]]}}]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/unbound.md"),
        "# Unbound\n\n## Acceptance criteria\n\n1. **unb** Unbound.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/unbound.json"),
        json!({
            "entry_path": unbound_owner,
            "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"unb": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "commands": {(legacy_owner): "python3 legacy.py"},
                "targets": {(jit_owner): {"kind": "cli", "start": ["python3", "jit.py"]}}
            }
        })
        .to_string(),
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

    // Approve workspace and run combined legacy + JIT selection under `--target code`.
    let combined = run(&[
        "test",
        "--target",
        "code",
        "--approve-workspace",
        "legacy",
        "jit",
    ]);
    passed(&combined);
    assert!(jit_marker.exists(), "JIT Story must have executed");
    assert!(legacy_marker.exists(), "legacy Story must have executed");

    // Adding an unbound Story must still fail cleanly with `local code unavailable`.
    let unbound = run(&["test", "--target", "code", "legacy", "jit", "unbound"]);
    assert_eq!(unbound.status.code(), Some(1), "{}", stderr(&unbound));
    assert!(
        stderr(&unbound).contains("local code unavailable"),
        "{}",
        stderr(&unbound)
    );
}

#[test]
fn diagnostic_selectors_check_only_selected_units_in_ci() {
    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("project");
    for dir in ["prompts", "tests/journeys", "user_stories/journeys"] {
        fs::create_dir_all(repo.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let owner_a = "prompts/a.prompt.md";
    let owner_b = "prompts/b.prompt.md";
    fs::write(repo.join(owner_a), "# A v1\n").unwrap();
    fs::write(repo.join(owner_b), "# B v1\n").unwrap();
    fs::write(
        repo.join("a.py"),
        "# Prompt: prompts/a.prompt.md\nprint('a')\n",
    )
    .unwrap();
    fs::write(
        repo.join("b.py"),
        "# Prompt: prompts/b.prompt.md\nprint('b')\n",
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (owner_a): {"kind": "cli", "start": ["python3", "a.py"]},
                    (owner_b): {"kind": "cli", "start": ["python3", "b.py"]}
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/a.md"),
        "# A\n\n## Acceptance criteria\n\n1. **ca** A runs.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/a.json"),
        json!({"entry_path": owner_a, "steps": [{"id": "s1", "op": "run", "input": {"argv": []}, "checks": {"ca": [["result", "/stdout", "=", "a\n"]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/b.md"),
        "# B\n\n## Acceptance criteria\n\n1. **cb** B runs.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/b.json"),
        json!({"entry_path": owner_b, "steps": [{"id": "s1", "op": "run", "input": {"argv": []}, "checks": {"cb": [["result", "/stdout", "=", "b\n"]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/ab.md"),
        "# AB\n\n## Acceptance criteria\n\n1. **ca** A.\n2. **cb** B.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/ab.json"),
        json!({
            "entry_path": owner_a,
            "steps": [
                {"id": "step-a", "entry_path": owner_a, "op": "run", "input": {"argv": []}, "checks": {"ca": [["result", "/stdout", "=", "a\n"]]}},
                {"id": "step-b", "entry_path": owner_b, "op": "run", "input": {"argv": []}, "checks": {"cb": [["result", "/stdout", "=", "b\n"]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/journeys/j1-main.md"),
        "# J1\n\n## Acceptance criteria\n\n1. **cj** Journey A.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/journeys/j1-main.json"),
        json!({
            "entry_path": owner_a,
            "steps": [{"id": "s1", "op": "run", "input": {"argv": []}, "checks": {"cj": [["result", "/stdout", "=", "a\n"]]}}]
        })
        .to_string(),
    )
    .unwrap();

    let runner = home.path().join("diag_runner.mjs");
    fs::write(&runner, "console.log(JSON.stringify({ exit_code: 0 }));\n").unwrap();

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

    // Warm both A and B, then make ONLY B stale.
    passed(&run(&["test", "--approve-workspace"]));
    fs::write(repo.join(owner_b), "# B v2 stale\n").unwrap();

    // 1. `--step step-a` checks ONLY A (ready -> delegates to hosted runner, exit 0),
    //    while `--step step-b` checks B (stale -> blocked `ci-stale`)!
    passed(&run(&["test", "--ci", "ab", "--step", "step-a"]));
    let step_b = run(&["test", "--ci", "ab", "--step", "step-b"]);
    assert_eq!(step_b.status.code(), Some(1), "{}", stderr(&step_b));
    assert!(stderr(&step_b).contains("ci-stale"), "{}", stderr(&step_b));

    // 2. `--lf` narrows CI checks to previously failed Stories in `.pdd/cache/test/lastfailed.json`.
    let cache_dir = repo.join(".pdd/cache/test");
    fs::create_dir_all(&cache_dir).unwrap();
    let epoch = "11111111-1111-4111-8111-111111111111";
    fs::write(
        cache_dir.join("stories.json"),
        json!({"schema_version": 1, "generation": 1, "epoch": epoch, "stories": {"user_stories/a.md": {"outcome": "failed"}, "user_stories/b.md": {"outcome": "passed"}}}).to_string(),
    )
    .unwrap();
    fs::write(
        cache_dir.join("lastfailed.json"),
        json!({"schema_version": 1, "generation": 1, "epoch": epoch, "stories": {"user_stories/a.md": true}}).to_string(),
    )
    .unwrap();
    passed(&run(&["test", "--ci", "--lf"]));

    // Flip last-failed to B -> `--ci --lf` must now block with `ci-stale`.
    fs::write(
        cache_dir.join("stories.json"),
        json!({"schema_version": 1, "generation": 2, "epoch": epoch, "stories": {"user_stories/b.md": {"outcome": "failed"}}}).to_string(),
    )
    .unwrap();
    fs::write(
        cache_dir.join("lastfailed.json"),
        json!({"schema_version": 1, "generation": 2, "epoch": epoch, "stories": {"user_stories/b.md": true}}).to_string(),
    )
    .unwrap();
    let lf_b = run(&["test", "--ci", "--lf"]);
    assert_eq!(lf_b.status.code(), Some(1), "{}", stderr(&lf_b));
    assert!(stderr(&lf_b).contains("ci-stale"), "{}", stderr(&lf_b));

    // 3. `--journeys` and `--journeys j1` check ONLY root journey `j1-main` (owned by ready A),
    //    not unrelated stale B!
    passed(&run(&["test", "--ci", "--journeys"]));
    passed(&run(&["test", "--ci", "--journeys", "j1"]));

    // 4. Removing all journeys must NOT fall back to checking unrelated stale B!
    fs::remove_file(repo.join("user_stories/journeys/j1-main.md")).unwrap();
    fs::remove_file(repo.join("tests/journeys/j1-main.json")).unwrap();
    passed(&run(&["test", "--ci", "--journeys"]));
}

#[test]
fn live_local_enforces_ci_stale_guard_while_non_ci_bypasses_jit() {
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
    fs::write(repo.join(owner), "# Inc v1\n").unwrap();
    fs::write(
        repo.join("user_stories/inc.md"),
        "# Inc\n\n## Acceptance criteria\n\n1. **inc** Increments.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/inc.json"),
        json!({"entry_path": owner, "steps": [{"id": "s1", "op": "run", "input": {"argv": []}, "checks": {"inc": [["result", "/stdout", "=", "ok\n"]]}}]}).to_string(),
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
    fs::write(repo.join(owner), "# Inc v2 stale\n").unwrap();

    let ci_ll = run(&["test", "--ci", "--sandbox", "os"]);
    assert_eq!(ci_ll.status.code(), Some(1), "{}", stderr(&ci_ll));
    assert!(
        stderr(&ci_ll).contains("ci-stale"),
        "CI --sandbox os must block stale code: {}",
        stderr(&ci_ll)
    );

    let non_ci_ll = run(&["test", "--sandbox", "os"]);
    assert!(
        !stderr(&non_ci_ll).contains("ci-stale")
            && !stderr(&non_ci_ll).contains("unsupported local options"),
        "non-CI --sandbox os must bypass JIT: {}",
        stderr(&non_ci_ll)
    );

    let ci_mock = run(&["test", "--ci", "--mock"]);
    assert_eq!(ci_mock.status.code(), Some(1), "{}", stderr(&ci_mock));
    assert!(
        stderr(&ci_mock).contains("ci-stale"),
        "CI --mock must block stale code: {}",
        stderr(&ci_mock)
    );

    let non_ci_mock = run(&["test", "--mock"]);
    assert!(
        !stderr(&non_ci_mock).contains("ci-stale")
            && !stderr(&non_ci_mock).contains("unsupported local options"),
        "non-CI --mock must bypass JIT: {}",
        stderr(&non_ci_mock)
    );
}

#[test]
fn nested_door_invokes_and_local_door_json_error_envelopes() {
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
    let caller = "prompts/caller.prompt.md";
    let callee = "prompts/callee.prompt.md";
    fs::write(repo.join(caller), "# Caller\n").unwrap();
    fs::write(repo.join(callee), "# Callee\n").unwrap();
    fs::write(
        repo.join("caller.py"),
        format!(
            r#"# Prompt: prompts/caller.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    inp = req["call"]["input"]
    if op == "fail_declared":
        print(json.dumps({{"id": i, "error": {{"code": "empty_cart", "declared": True, "message": "cart is empty"}}}}), flush=True)
        continue
    print(json.dumps({{"id": i, "invoke": {{"prompt": {callee}, "op": "secret_add", "input": {{"n": inp["n"]}}}}}}), flush=True)
    nested = json.loads(next(sys.stdin))
    print(json.dumps({{"id": i, "result": {{"total": nested["invoke_result"]["val"]}}}}), flush=True)
"#,
            callee = serde_json::to_string(callee).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("callee.py"),
        r#"# Prompt: prompts/callee.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    n = req["call"]["input"]["n"]
    print(json.dumps({"id": req["id"], "result": {"val": n + 10}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (caller): {
                        "kind": "door",
                        "start": ["python3", "-u", "caller.py"],
                        "errors": ["empty_cart"],
                        "invokes": [[callee, "secret_add"]]
                    },
                    (callee): {
                        "kind": "door",
                        "start": ["python3", "-u", "callee.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/caller.md"),
        "# Caller\n\n## Acceptance criteria\n\n1. **c1** Calls callee via nested Door invoke.\n",
    )
    .unwrap();
    // Notice callee is NOT a top-level step in `caller.json`!
    fs::write(
        repo.join("tests/caller.json"),
        json!({
            "entry_path": caller,
            "steps": [{"id": "s1", "op": "run", "input": {"n": 5}, "checks": {"c1": [["result", "/total", "=", 15]]}}]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/callee.md"),
        "# Callee\n\n## Acceptance criteria\n\n1. **c1** Adds 10.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/callee.json"),
        json!({
            "entry_path": callee,
            "steps": [{"id": "s1", "op": "secret_add", "input": {"n": 2}, "checks": {"c1": [["result", "/val", "=", 12]]}}]
        })
        .to_string(),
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

    // 1. Warm all units, then run ONLY `caller` Story (callee is not a top-level step!).
    passed(&run(&["test", "--approve-workspace"]));
    passed(&run(&["test", "caller"]));

    // 2. Direct `--call` and `door check` invoke `caller` -> nested `callee` cleanly!
    for args in [
        vec![caller, "--call", "run", "--input", r#"{"n":5}"#, "--json"],
        vec![
            "door",
            "check",
            caller,
            "--call",
            "run",
            "--input",
            r#"{"n":5}"#,
            "--json",
        ],
    ] {
        let out = run(&args);
        passed(&out);
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["ok"], true, "{v}");
        assert_eq!(v["result"]["total"], 15, "{v}");
    }

    // 3. P1 #11: Declared local Door errors emit structured `{"ok":false,"error":...}` JSON on stdout!
    // Real calls retain earlier writes (`retain`), while comparison-only `door check` rolls back (`rollback`).
    for (args, expected_tx) in [
        (
            vec![caller, "--call", "fail_declared", "--input", "{}", "--json"],
            "retain",
        ),
        (
            vec![
                "door",
                "check",
                caller,
                "--call",
                "fail_declared",
                "--input",
                "{}",
                "--json",
            ],
            "rollback",
        ),
    ] {
        let out = run(&args);
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
            panic!(
                "expected JSON on stdout for {args:?}: {e}; stderr={}",
                stderr(&out)
            )
        });
        assert_eq!(v["ok"], false, "{v}");
        assert_eq!(v["error"]["code"], "empty_cart", "{v}");
        assert_eq!(v["error"]["declared"], true, "{v}");
        assert_eq!(v["engine"], "local code", "{v}");
        assert_eq!(v["prompt_proven"], false, "{v}");
        assert_eq!(v["transaction"], expected_tx, "{v}");
    }

    // 4. Blocked `door check --no-jit --json` also emits structured `{"ok":false,"error":...}` JSON on stdout!
    let blocked_json = run(&[
        caller,
        "--call",
        "run",
        "--input",
        r#"{"n":1}"#,
        "--door-check",
        "--no-jit",
        "--json",
    ]);
    assert_eq!(blocked_json.status.code(), Some(1));
    let bv: serde_json::Value = serde_json::from_slice(&blocked_json.stdout).unwrap();
    assert_eq!(bv["ok"], false, "{bv}");
    assert_eq!(bv["error"]["code"], "local_door_required", "{bv}");

    // 5. Stale callee blocks `pdd test --ci caller` because nested invokes are included in freshness checks!
    fs::write(repo.join(callee), "# Callee v2 stale\n").unwrap();
    let stale_callee = run(&["test", "--ci", "caller"]);
    assert_eq!(
        stale_callee.status.code(),
        Some(1),
        "{}",
        stderr(&stale_callee)
    );
    assert!(
        stderr(&stale_callee).contains("ci-stale"),
        "stale nested callee must block CI: {}",
        stderr(&stale_callee)
    );
}

#[test]
fn round3_direct_call_cold_guard_lost_baseline_and_blind_build_escape() {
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
    let owner = "prompts/svc.prompt.md";
    fs::write(repo.join(owner), "# Svc v1\n").unwrap();
    fs::write(
        repo.join("svc.py"),
        r#"# Prompt: prompts/svc.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    op = req["call"]["op"]
    print(json.dumps({"id": req["id"], "result": {"op": op}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({"code": {"targets": {(owner): {"kind": "door", "start": ["python3", "-u", "svc.py"]}}}}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/svc.md"),
        "# Svc\n\n## Acceptance criteria\n\n1. **c1** Runs story_op.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/svc.json"),
        json!({"entry_path": owner, "steps": [{"id": "s1", "op": "story_op", "input": {}, "checks": {"c1": [["result", "/op", "=", "story_op"]]}}]}).to_string(),
    )
    .unwrap();

    let state_home = home.path().join("xdg-state");
    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("XDG_STATE_HOME", &state_home)
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .args(args)
            .output()
            .unwrap()
    };

    // R2 P1 #1 + P2 #5: Cold `door check` (even with --approve-workspace or after approval)
    // must NOT execute unrelated Stories and must report `engine: "blocked"`.
    passed(&run(&["test", "svc", "--approve-workspace"]));

    // Clear receipt via a fresh workspace approval on a modified command fingerprint so `svc` is cold & approved.
    fs::write(
        repo.join("pdd.json"),
        json!({"code": {"targets": {(owner): {"kind": "door", "start": ["python3", "-u", "svc.py"], "env": ["LANG"]}}}}).to_string(),
    )
    .unwrap();
    let receipts_dir = state_home.join("pdd/code-jit/receipts");
    let receipts_before: Vec<Vec<u8>> = fs::read_dir(&receipts_dir)
        .unwrap()
        .map(|e| fs::read(e.unwrap().path()).unwrap())
        .collect();
    let cold_door_check = run(&[
        "door", "check", owner, "--call", "other_op", "--input", "{}", "--json",
    ]);
    assert_eq!(cold_door_check.status.code(), Some(1));
    let v: serde_json::Value = serde_json::from_slice(&cold_door_check.stdout).unwrap();
    assert_eq!(v["ok"], false, "{v}");
    assert_eq!(
        v["engine"], "blocked",
        "blocked JSON call must never claim local code: {v}"
    );
    let receipts_after: Vec<Vec<u8>> = fs::read_dir(&receipts_dir)
        .unwrap()
        .map(|e| fs::read(e.unwrap().path()).unwrap())
        .collect();
    assert_eq!(
        receipts_after, receipts_before,
        "door check must never run unrelated cold Stories or mint new receipts"
    );

    // Re-approve and warm svc, then delete the receipt file on disk (simulating lost baseline).
    passed(&run(&["test", "svc", "--approve-workspace"]));
    let receipts_dir = state_home.join("pdd/code-jit/receipts");
    for entry in fs::read_dir(&receipts_dir).unwrap() {
        fs::remove_file(entry.unwrap().path()).unwrap();
    }
    fs::write(repo.join(owner), "# Svc v2\n").unwrap();
    let svc_src = fs::read_to_string(repo.join("svc.py")).unwrap();
    fs::write(repo.join("svc.py"), format!("{svc_src}\n# edited\n")).unwrap();

    // R2 P1 #2: Both ordinary `pdd test` and `pdd test --no-jit` / `--interpreter-only` must block with `unknown`!
    for args in [
        &["test", "svc"][..],
        &["test", "svc", "--no-jit"][..],
        &["test", "svc", "--interpreter-only"][..],
    ] {
        let blocked = run(args);
        assert_eq!(
            blocked.status.code(),
            Some(1),
            "{args:?}: {}",
            stderr(&blocked)
        );
        assert!(
            stderr(&blocked).contains("unknown"),
            "lost baseline must block with unknown for {args:?}, got: {}",
            stderr(&blocked)
        );
    }

    // R2 P2 #2: `--blind-build` must refuse `--no-jit` and `--interpreter-only` with `blocked: forced`.
    for flag in ["--no-jit", "--interpreter-only"] {
        let bb = run(&["test", "--blind-build", flag]);
        assert_eq!(bb.status.code(), Some(1), "{}", stderr(&bb));
        assert!(stderr(&bb).contains("blocked: forced"), "{}", stderr(&bb));
    }
}

#[test]
fn round3_mixed_world_integrity_secret_guard_revision_proof_and_budget() {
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
    let local_owner = "prompts/vault.prompt.md";
    let hosted_owner = "prompts/remote.prompt.md";
    fs::write(repo.join(local_owner), "# Vault\n").unwrap();
    fs::write(repo.join(hosted_owner), "# Remote\n").unwrap();
    fs::write(
        repo.join("vault.py"),
        r#"# Prompt: prompts/vault.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "setup_state":
        # Store keyed collection item + SQLite row with trigger counter
        print(json.dumps({"id": i, "port": {"op": "collection.put", "args": {"collection": "bag", "key": "alpha", "value": {"tag": "orig"}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins_blob", "params": {"id": 1}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
    elif op == "verify_state":
        print(json.dumps({"id": i, "port": {"op": "collection.delete", "args": {"collection": "bag", "key": "alpha"}}}), flush=True)
        deleted = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "check_triggers", "params": {}}}}), flush=True)
        tr = json.loads(next(sys.stdin))["reply"][0]
        print(json.dumps({"id": i, "result": {"deleted": deleted, "fires": tr["fires"], "blob_hex": tr["hex"]}}), flush=True)
    elif op == "store_secret":
        sec = os.environ.get("SECRET_TEST_KEY", "")
        print(json.dumps({"id": i, "port": {"op": "key-value.set", "args": {"key": "tok", "value": sec}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"stored": True}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (local_owner): {
                        "kind": "door",
                        "start": ["python3", "-u", "vault.py"],
                        "env": ["SECRET_TEST_KEY"],
                        "actions": ["collection.put", "collection.delete", "key-value.set", "sql.execute"],
                        "seed": "CREATE TABLE blobs (id INTEGER PRIMARY KEY, raw BLOB NOT NULL); CREATE TABLE trig_log (n INTEGER NOT NULL); CREATE TRIGGER tr_ins AFTER INSERT ON blobs BEGIN INSERT INTO trig_log (n) VALUES (1); END;",
                        "statements": {
                            "ins_blob": "INSERT INTO blobs (id, raw) VALUES (:id, X'DEADBEEF')",
                            "check_triggers": "SELECT (SELECT COUNT(*) FROM trig_log) AS fires, (SELECT hex(raw) FROM blobs WHERE id = 1) AS hex"
                        }
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    // Local-only warm Story
    fs::write(
        repo.join("user_stories/warm.md"),
        "# Warm\n\n## Acceptance criteria\n\n1. **c1** Setup.\n2. **c2** Verify.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/warm.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {"id": "s1", "op": "setup_state", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}},
                {"id": "s2", "op": "verify_state", "input": {}, "checks": {"c2": [["result", "/deleted", "=", true], ["result", "/fires", "=", 1], ["result", "/blob_hex", "=", "DEADBEEF"]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();

    // Pure hosted turn in the middle: must NOT corrupt collection keys, BLOBs, or re-fire triggers!
    fs::write(
        repo.join("user_stories/pure_middle.md"),
        "# Pure middle\n\n## Acceptance criteria\n\n1. **c1** Local setup.\n2. **c2** Pure hosted.\n3. **c3** Local verify.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/pure_middle.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {"id": "s1", "entry_path": local_owner, "op": "setup_state", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}},
                {"id": "s2", "entry_path": hosted_owner, "op": "pure_op", "input": {}, "checks": {"c2": [["result", "/ok", "=", true]]}},
                {"id": "s3", "entry_path": local_owner, "op": "verify_state", "input": {}, "checks": {"c3": [["result", "/deleted", "=", true], ["result", "/fires", "=", 1], ["result", "/blob_hex", "=", "DEADBEEF"]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();

    // Secret leak story: local writes allowlisted SECRET_TEST_KEY to KV -> next hosted step must be blocked!
    fs::write(
        repo.join("user_stories/secret_leak.md"),
        "# Secret leak\n\n## Acceptance criteria\n\n1. **c1** Local stores secret.\n2. **c2** Hosted runs.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/secret_leak.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {"id": "s1", "entry_path": local_owner, "op": "store_secret", "input": {}, "checks": {"c1": [["result", "/stored", "=", true]]}},
                {"id": "s2", "entry_path": hosted_owner, "op": "pure_op", "input": {}, "checks": {"c2": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();

    // Two hosted steps story for conservative unknown-usage budget + --single-request!
    fs::write(
        repo.join("user_stories/two_hosted_budget.md"),
        "# Budget\n\n## Acceptance criteria\n\n1. **c1** Local.\n2. **c2** H1.\n3. **c3** H2.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/two_hosted_budget.json"),
        json!({
            "entry_path": local_owner,
            "steps": [
                {"id": "s1", "entry_path": local_owner, "op": "setup_state", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}},
                {"id": "s2", "entry_path": hosted_owner, "op": "pure_op", "input": {}, "checks": {"c2": [["result", "/ok", "=", true]]}},
                {"id": "s3", "entry_path": hosted_owner, "op": "pure_op", "input": {}, "checks": {"c3": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();

    let hosted_log = home.path().join("r3_hosted.log");
    let runner = home.path().join("r3_runner.mjs");
    fs::write(
        &runner,
        format!(
            r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
fs.appendFileSync({log}, JSON.stringify({{cmd: process.argv[2], op: payload.operation, fresh: payload.fresh}}) + '\n');
const mode = process.env.R3_MODE || 'pure';
if (mode === 'pure') {{
  console.log(JSON.stringify({{ ok: true, result: {{ ok: true }}, base_world_revision: payload.expected_world_revision, usage: {{ calls: 1 }} }}));
}} else if (mode === 'pure_no_rev') {{
  console.log(JSON.stringify({{ ok: true, result: {{ ok: true }}, usage: {{ calls: 1 }} }}));
}} else if (mode === 'world_no_rev') {{
  console.log(JSON.stringify({{ ok: true, result: {{ ok: true }}, world: {{ x: 1 }}, usage: {{ calls: 1 }} }}));
}} else if (mode === 'contradictory_rev') {{
  console.log(JSON.stringify({{ ok: true, result: {{ ok: true }}, base_world_revision: 1, world_revision: 99, world: {{ x: 1 }}, usage: {{ calls: 1 }} }}));
}} else if (mode === 'uncertain') {{
  console.log(JSON.stringify({{ ok: false, error: {{ code: 'uncertain-effect', message: 'lost write' }}, side_effect_started: true }}));
  process.exit(1);
}} else if (mode === 'no_usage') {{
  console.log(JSON.stringify({{ ok: true, result: {{ ok: true }}, base_world_revision: payload.expected_world_revision }}));
}}
"#,
            log = serde_json::to_string(&hosted_log.display().to_string()).unwrap()
        ),
    )
    .unwrap();

    let run_mode = |mode: &str, args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("SECRET_TEST_KEY", "SUPER-TOP-SECRET-999")
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("R3_MODE", mode)
            .args(args)
            .output()
            .unwrap()
    };

    // Approve & warm `vault` with SECRET_TEST_KEY unset (no live secret in env during warming).
    passed(
        &Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("R3_MODE", "pure")
            .args(["test", "warm", "--approve-workspace"])
            .output()
            .unwrap(),
    );

    // 1. R2 P1 #6: Pure hosted turn in the middle preserves collection key `"alpha"`, BLOB bytes, and 1 trigger fire!
    passed(&run_mode("pure", &["test", "pure_middle"]));

    // 2. Q2 locked contract (#4247): Hosted reply omitting revision completely falls back to
    //    running the Story wholly on the Interpreter (without publishing unversioned world state),
    //    while an explicit contradictory revision is still rejected with `revision-mismatch`!
    let fallback_world = run_mode("world_no_rev", &["test", "pure_middle"]);
    passed(&fallback_world);
    assert!(
        stderr(&fallback_world).contains("tests/pure_middle.json: Interpreter"),
        "world_no_rev must fall back wholly to Interpreter: {}",
        stderr(&fallback_world)
    );
    let rej = run_mode("contradictory_rev", &["test", "pure_middle"]);
    assert_eq!(
        rej.status.code(),
        Some(1),
        "contradictory_rev: {}",
        stderr(&rej)
    );
    assert!(
        stderr(&rej).contains("revision-mismatch"),
        "contradictory_rev: {}",
        stderr(&rej)
    );

    // 3. R2 P1 #5: Uncertain hosted write halts with `uncertain-effect` even when `expected_error: "uncertain-effect"`!
    {
        let home_u = tempfile::tempdir().unwrap();
        let repo_u = home_u.path().join("project");
        for dir in ["prompts", "tests", "user_stories"] {
            fs::create_dir_all(repo_u.join(dir)).unwrap();
        }
        passed(
            &Command::new("git")
                .current_dir(&repo_u)
                .args(["init", "-q"])
                .output()
                .unwrap(),
        );
        fs::write(
            repo_u.join(local_owner),
            "# Vault
",
        )
        .unwrap();
        fs::write(
            repo_u.join(hosted_owner),
            "# Remote
",
        )
        .unwrap();
        fs::copy(repo.join("vault.py"), repo_u.join("vault.py")).unwrap();
        fs::copy(repo.join("pdd.json"), repo_u.join("pdd.json")).unwrap();
        fs::write(
            repo_u.join("user_stories/uncertain_hosted.md"),
            "# Uncertain hosted

## Acceptance criteria

1. **c1** Local.
2. **c2** Hosted uncertain.
",
        )
        .unwrap();
        fs::write(
            repo_u.join("tests/uncertain_hosted.json"),
            json!({
                "entry_path": local_owner,
                "steps": [
                    {"id": "s1", "entry_path": local_owner, "op": "setup_state", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}},
                    {"id": "s2", "entry_path": hosted_owner, "op": "risky", "input": {}, "expected_error": "uncertain-effect", "checks": {"c2": [["error", "/code", "=", "uncertain-effect"]]}}
                ]
            })
            .to_string(),
        )
        .unwrap();
        let unc = Command::new(BIN)
            .current_dir(&repo_u)
            .env_clear()
            .env("HOME", home_u.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("R3_MODE", "uncertain")
            .args(["test", "uncertain_hosted", "--approve-workspace"])
            .output()
            .unwrap();
        assert_eq!(unc.status.code(), Some(1), "{}", stderr(&unc));
        assert!(
            stderr(&unc).contains("uncertain-effect"),
            "{}",
            stderr(&unc)
        );
    }

    // 4. R2 P1 #7: Local allowlisted env value stored in world MUST be blocked before crossing to Interpreter!
    let _ = fs::remove_file(&hosted_log);
    let leak = run_mode("pure", &["test", "secret_leak"]);
    assert_eq!(leak.status.code(), Some(1), "{}", stderr(&leak));
    assert!(
        stderr(&leak).contains("local-secret-leak-blocked"),
        "{}",
        stderr(&leak)
    );
    assert!(
        !stderr(&leak).contains("SUPER-TOP-SECRET-999"),
        "secret value must never appear in error output"
    );
    assert!(
        !hosted_log.exists(),
        "hosted runner must NEVER be invoked when local secret is in world"
    );

    // 5. R2 P1 #10: Unknown hosted usage under `--max-total-calls 3` charges remaining budget conservatively
    //    and refuses the second hosted step!
    let _ = fs::remove_file(&hosted_log);
    let unknown_cap = run_mode(
        "no_usage",
        &["test", "two_hosted_budget", "--max-total-calls", "3"],
    );
    assert_eq!(
        unknown_cap.status.code(),
        Some(1),
        "{}",
        stderr(&unknown_cap)
    );
    assert!(
        stderr(&unknown_cap).contains("max-total-calls-exceeded"),
        "{}",
        stderr(&unknown_cap)
    );
    let calls: Vec<serde_json::Value> = fs::read_to_string(&hosted_log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        calls.len(),
        1,
        "must not submit 2nd hosted step after unknown usage: {calls:?}"
    );

    // 6. R2 P1 #10: `--single-request` delegates cleanly as one hosted Check request
    //    instead of splitting a multi-hosted-step Story into separate `call` requests!
    let _ = fs::remove_file(&hosted_log);
    passed(&run_mode(
        "pure",
        &["test", "two_hosted_budget", "--single-request"],
    ));
    let sr_calls: Vec<serde_json::Value> = fs::read_to_string(&hosted_log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(sr_calls.len(), 1, "{sr_calls:?}");
    assert_eq!(sr_calls[0]["cmd"], "check", "{sr_calls:?}");

    // 7. R2 P2 #1: `--cache-clear` and `--fresh` reach the hosted runner instead of silently returning locally!
    for flag in ["--cache-clear", "--fresh"] {
        let _ = fs::remove_file(&hosted_log);
        passed(&run_mode("pure", &["test", "pure_middle", flag]));
        let f_calls: Vec<serde_json::Value> = fs::read_to_string(&hosted_log)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(f_calls.len(), 1, "{flag}: {f_calls:?}");
        assert_eq!(f_calls[0]["cmd"], "check", "{flag}: {f_calls:?}");
    }
}

#[test]
fn round4_command_change_freshness_stale_callee_demotion_numeric_secret_and_honest_labels() {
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

    let caller = "prompts/caller.prompt.md";
    let callee = "prompts/callee.prompt.md";
    let hosted = "prompts/hosted.prompt.md";
    fs::write(repo.join(caller), "# Caller v1\n").unwrap();
    fs::write(repo.join(callee), "# Callee v1\n").unwrap();
    fs::write(repo.join(hosted), "# Hosted\n").unwrap();
    fs::write(
        repo.join("caller.py"),
        format!(
            r#"# Prompt: prompts/caller.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "store_pin":
        pin = int(os.environ.get("SECRET_PIN", "0"))
        print(json.dumps({{"id": i, "result": {{"pin": pin}}}}), flush=True)
        continue
    print(json.dumps({{"id": i, "invoke": {{"prompt": {callee}, "op": "double", "input": {{"n": req["call"]["input"]["n"]}}}}}}), flush=True)
    nested = json.loads(next(sys.stdin))
    print(json.dumps({{"id": i, "result": {{"total": nested["invoke_result"]["val"]}}}}), flush=True)
"#,
            callee = serde_json::to_string(callee).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("callee.py"),
        r#"# Prompt: prompts/callee.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"val": req["call"]["input"]["n"] * 2}}), flush=True)
"#,
    )
    .unwrap();
    let write_cfg = |extra_env: Option<&str>| {
        let mut envs = vec!["SECRET_PIN"];
        if let Some(e) = extra_env {
            envs.push(e);
        }
        fs::write(
            repo.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        (caller): {
                            "kind": "door",
                            "start": ["python3", "-u", "caller.py"],
                            "env": envs,
                            "invokes": [[callee, "double"]]
                        },
                        (callee): {
                            "kind": "door",
                            "start": ["python3", "-u", "callee.py"]
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();
    };
    write_cfg(None);

    fs::write(
        repo.join("user_stories/caller.md"),
        "# Caller\n\n## Acceptance criteria\n\n1. **c1** Doubles.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/caller.json"),
        json!({"entry_path": caller, "steps": [{"id": "s1", "op": "run", "input": {"n": 4}, "checks": {"c1": [["result", "/total", "=", 8]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/callee.md"),
        "# Callee\n\n## Acceptance criteria\n\n1. **c1** Doubles.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/callee.json"),
        json!({"entry_path": callee, "steps": [{"id": "s1", "op": "double", "input": {"n": 4}, "checks": {"c1": [["result", "/val", "=", 8]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/num_secret.md"),
        "# Num secret\n\n## Acceptance criteria\n\n1. **c1** Stores pin.\n2. **c2** Hosted.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/num_secret.json"),
        json!({
            "entry_path": caller,
            "steps": [
                {"id": "s1", "entry_path": caller, "op": "store_pin", "input": {}, "checks": {"c1": [["result", "/pin", ">=", 0]]}},
                {"id": "s2", "entry_path": hosted, "op": "echo", "input": {"p": {"$step_result": {"step_id": "s1", "path": "/pin"}}}, "checks": {"c2": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();

    let hosted_log = home.path().join("r4_hosted.log");
    let runner = home.path().join("r4_runner.mjs");
    fs::write(
        &runner,
        format!(
            r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
fs.appendFileSync({log}, JSON.stringify({{cmd: process.argv[2], op: payload.operation}}) + '\n');
if (process.argv[2] === 'call') {{
  console.log(JSON.stringify({{ ok: true, result: {{ ok: true }}, base_world_revision: payload.expected_world_revision, usage: {{ calls: 1 }} }}));
}} else {{
  console.log(JSON.stringify({{ exit_code: 0 }}));
}}
"#,
            log = serde_json::to_string(&hosted_log.display().to_string()).unwrap()
        ),
    )
    .unwrap();

    let run = |pin: Option<&str>, args: &[&str]| {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(args);
        if let Some(p) = pin {
            cmd.env("SECRET_PIN", p);
        }
        cmd.output().unwrap()
    };

    passed(&run(None, &["test", "--approve-workspace"]));

    // 1. R3 P1 #5: Numeric secret PIN (`482913`) in JSON number step_result is blocked before hosted runner!
    let _ = fs::remove_file(&hosted_log);
    let num_leak = run(Some("482913"), &["test", "num_secret"]);
    assert_eq!(num_leak.status.code(), Some(1), "{}", stderr(&num_leak));
    assert!(
        stderr(&num_leak).contains("local-secret-leak-blocked"),
        "{}",
        stderr(&num_leak)
    );
    assert!(
        !hosted_log.exists(),
        "numeric secret must never reach hosted runner"
    );

    // 2. R3 P1 #4: Edit ONLY callee prompt -> outside CI, `pdd test caller` demotes caller to
    //    Interpreter (`callee-interpreter`) instead of failing with `door-invoke-denied` and
    //    falsely poisoning caller's receipt!
    let _ = fs::remove_file(&hosted_log);
    fs::write(repo.join(callee), "# Callee v2 stale\n").unwrap();
    let demoted = run(None, &["test", "caller"]);
    passed(&demoted);
    assert!(
        stderr(&demoted).contains("callee-interpreter"),
        "{}",
        stderr(&demoted)
    );
    assert!(
        hosted_log.exists(),
        "demoted caller must delegate to hosted runner"
    );

    // Add a standalone hosted-only Story to verify R3 P2 #2 (local + separate hosted batch `--json`).
    fs::write(
        repo.join("user_stories/hosted_only.md"),
        "# Hosted only\n\n## Acceptance criteria\n\n1. **c1** Hosted ok.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/hosted_only.json"),
        json!({"entry_path": hosted, "steps": [{"id": "s1", "op": "echo", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();
    // Restore callee prompt -> caller's receipt must STILL be valid and ready (not poisoned!).
    fs::write(repo.join(callee), "# Callee v1\n").unwrap();
    let combined_json_out = run(None, &["test", "--json", "callee", "hosted_only"]);
    passed(&combined_json_out);
    let combined_json: serde_json::Value =
        serde_json::from_slice(&combined_json_out.stdout).expect("combined mixed JSON");
    assert_eq!(combined_json["engine"], "mixed");
    assert_eq!(combined_json["prompt_proven"], false);
    assert_eq!(combined_json["accounting"]["total_turns"], 2);
    assert!(combined_json["hosted"].is_object());
    let _ = fs::remove_file(&hosted_log);
    let still_warm = run(None, &["test", "caller"]);
    passed(&still_warm);
    assert!(
        !hosted_log.exists(),
        "unchanged caller must retain passing local receipt"
    );

    // 3. R3 P1 #1: Edit callee prompt AND change pdd.json commands ->
    //    BEFORE approval, `pdd test --ci --no-jit callee` MUST STILL block with `ci-stale`!
    fs::write(repo.join(callee), "# Callee v3 stale\n").unwrap();
    write_cfg(Some("LANG"));
    let ci_before_approve = run(None, &["test", "--ci", "--no-jit", "callee"]);
    assert_eq!(
        ci_before_approve.status.code(),
        Some(1),
        "{}",
        stderr(&ci_before_approve)
    );
    assert!(
        stderr(&ci_before_approve).contains("ci-stale"),
        "command change must not hide ci-stale before approval: {}",
        stderr(&ci_before_approve)
    );

    // Also edit owned callee code -> BOTH before and after `--approve-workspace`, must block `conflict`!
    let callee_src = fs::read_to_string(repo.join("callee.py")).unwrap();
    fs::write(repo.join("callee.py"), format!("{callee_src}\n# edited\n")).unwrap();
    for args in [
        &["test", "callee"][..],
        &["test", "callee", "--approve-workspace"][..],
    ] {
        let conflict = run(None, args);
        assert_eq!(
            conflict.status.code(),
            Some(1),
            "{args:?}: {}",
            stderr(&conflict)
        );
        assert!(
            stderr(&conflict).contains("conflict"),
            "command change must not hide two-sided conflict for {args:?}: {}",
            stderr(&conflict)
        );
    }
}

#[test]
fn round5_command_change_lost_baseline_interpret_only_guards_missing_callee_secret_redaction_rollback_grading_and_nested_labels(
) {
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

    let caller = "prompts/caller.prompt.md";
    let callee = "prompts/callee.prompt.md";
    let hosted = "prompts/hosted.prompt.md";
    fs::write(repo.join(caller), "# Caller v1\n").unwrap();
    fs::write(repo.join(callee), "# Callee v1\n").unwrap();
    fs::write(repo.join(hosted), "# Hosted\n").unwrap();
    fs::write(
        repo.join("caller.py"),
        format!(
            r#"# Prompt: prompts/caller.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "leak_err":
        sec = os.environ.get("SECRET_TEST_KEY", "")
        print(json.dumps({{"id": i, "error": {{"code": "bad_req", "declared": True, "message": "oops " + sec, "details": {{"k": sec}}}}}}), flush=True)
        continue
    print(json.dumps({{"id": i, "invoke": {{"prompt": {callee}, "op": "double", "input": {{"n": req["call"]["input"]["n"]}}}}}}), flush=True)
    nested = json.loads(next(sys.stdin))
    print(json.dumps({{"id": i, "result": {{"total": nested["invoke_result"]["val"]}}}}), flush=True)
"#,
            callee = serde_json::to_string(callee).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("callee.py"),
        r#"# Prompt: prompts/callee.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"val": req["call"]["input"]["n"] * 2}}), flush=True)
"#,
    )
    .unwrap();
    let write_cfg = |include_callee: bool, callee_interpret_only: bool, extra_env: Option<&str>| {
        let mut envs = vec!["SECRET_TEST_KEY"];
        if let Some(e) = extra_env {
            envs.push(e);
        }
        let mut targets = serde_json::Map::new();
        targets.insert(
            caller.into(),
            json!({
                "kind": "door",
                "start": ["python3", "-u", "caller.py"],
                "env": envs,
                "errors": ["bad_req"],
                "invokes": [[callee, "double"]]
            }),
        );
        if include_callee {
            let mut c = json!({
                "kind": "door",
                "start": ["python3", "-u", "callee.py"]
            });
            if callee_interpret_only {
                c["interpret_only"] = json!(true);
            }
            targets.insert(callee.into(), c);
        }
        fs::write(
            repo.join("pdd.json"),
            json!({"code": {"targets": targets}}).to_string(),
        )
        .unwrap();
    };
    write_cfg(true, false, None);

    fs::write(
        repo.join("user_stories/caller.md"),
        "# Caller\n\n## Acceptance criteria\n\n1. **c1** Doubles.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/caller.json"),
        json!({"entry_path": caller, "steps": [{"id": "s1", "op": "run", "input": {"n": 4}, "checks": {"c1": [["result", "/total", "=", 8]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/callee.md"),
        "# Callee\n\n## Acceptance criteria\n\n1. **c1** Doubles.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/callee.json"),
        json!({"entry_path": callee, "steps": [{"id": "s1", "op": "double", "input": {"n": 4}, "checks": {"c1": [["result", "/val", "=", 8]]}}]}).to_string(),
    )
    .unwrap();

    let runner = home.path().join("r5_runner.mjs");
    fs::write(
        &runner,
        r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] === 'call' && payload.operation === 'fail_mut') {
  console.log(JSON.stringify({
    ok: false,
    error: { code: 'rejected', message: 'nope' },
    next_world: { mutated: true },
    base_world_revision: payload.expected_world_revision,
    world_revision: payload.expected_world_revision,
    usage: { calls: 1 }
  }));
  process.exit(1);
}
console.log(JSON.stringify({ exit_code: 0, rows: [] }));
"#,
    )
    .unwrap();

    let run = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("SECRET_TEST_KEY", "top-secret-xyz")
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(args)
            .output()
            .unwrap()
    };

    let warm = run(&["test", "--approve-workspace", "caller", "callee"]);
    passed(&warm);

    // 1. R4 P2 #2: Nested Door execution prints BOTH caller and callee labels!
    let nested_labels = run(&["test", "caller"]);
    passed(&nested_labels);
    let nl_err = stderr(&nested_labels);
    assert!(
        nl_err.contains("prompts/caller.prompt.md: local code")
            && nl_err.contains("prompts/callee.prompt.md: local code"),
        "nested callee label missing: {nl_err}"
    );

    // 2. R4 P1 #8: Local Door JSON error redacts allowlisted `SECRET_TEST_KEY` value!
    let leak = run(&["door", "check", caller, "--call", "leak_err", "--json"]);
    assert_eq!(leak.status.code(), Some(1));
    let leak_out = String::from_utf8_lossy(&leak.stdout);
    assert!(
        !leak_out.contains("top-secret-xyz") && leak_out.contains("[REDACTED]"),
        "secret leaked in Door JSON: {leak_out}"
    );

    // 3. R4 P1 #6: Hosted DomainError with mutated `next_world` rolls back; checking `/mutated == true` MUST fail!
    fs::write(
        repo.join("user_stories/rollback_check.md"),
        "# Rollback\n\n## Acceptance criteria\n\n1. **c1** Initial.\n2. **c2** Error does not commit world.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/rollback_check.json"),
        json!({
            "entry_path": callee,
            "steps": [
                {"id": "s1", "entry_path": callee, "op": "double", "input": {"n": 2}, "checks": {"c1": [["result", "/val", "=", 4]]}},
                {"id": "s2", "entry_path": hosted, "op": "fail_mut", "input": {}, "expected_error": "rejected", "checks": {"c2": [["error", "/code", "=", "rejected"], ["world", "/mutated", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();
    let rb = run(&["test", "rollback_check"]);
    assert_eq!(
        rb.status.code(),
        Some(1),
        "rolled-back domain_error world mutation must NOT pass check: {}\n{}",
        String::from_utf8_lossy(&rb.stdout),
        stderr(&rb)
    );

    let _ = fs::remove_file(repo.join("tests/rollback_check.json"));
    let _ = fs::remove_file(repo.join("user_stories/rollback_check.md"));

    // 4. Q2 locked contract (#4247): Removing a callee binding while its prompt file still exists
    //    treats it as prompt-only and falls back cleanly to Interpreter (`callee-interpreter`) when
    //    invoked instead of blocking with `missing-binding`. A declared `invokes` target whose prompt
    //    file does NOT exist on disk still blocks with `missing-binding`.
    write_cfg(false, false, None);
    let prompt_only_callee = run(&["test", "--approve-workspace", "caller"]);
    passed(&prompt_only_callee);
    assert!(
        stderr(&prompt_only_callee)
            .contains("prompts/caller.prompt.md: Interpreter (callee-interpreter)"),
        "{}",
        stderr(&prompt_only_callee)
    );
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (caller): {
                        "kind": "door",
                        "start": ["python3", "-u", "caller.py"],
                        "env": ["SECRET_TEST_KEY"],
                        "errors": ["bad_req"],
                        "invokes": [["prompts/nonexistent_callee.prompt.md", "double"]]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let missing_callee = run(&["test", "--approve-workspace", "caller"]);
    assert_eq!(
        missing_callee.status.code(),
        Some(1),
        "{}",
        stderr(&missing_callee)
    );
    assert!(
        stderr(&missing_callee).contains("missing-binding"),
        "{}",
        stderr(&missing_callee)
    );
    write_cfg(true, false, None);
    passed(&run(&["test", "--approve-workspace", "caller"]));

    // 5. R4 P1 #2: Edit callee prompt + code AND toggle `"interpret_only": true` ->
    //    `pdd test --ci --no-jit callee` MUST STILL block `conflict`!
    fs::write(repo.join(callee), "# Callee v2\n").unwrap();
    let callee_src = fs::read_to_string(repo.join("callee.py")).unwrap();
    fs::write(repo.join("callee.py"), format!("{callee_src}\n# edit\n")).unwrap();
    write_cfg(true, true, None);
    let io_conflict = run(&["test", "--ci", "--no-jit", "callee"]);
    assert_eq!(
        io_conflict.status.code(),
        Some(1),
        "{}",
        stderr(&io_conflict)
    );
    assert!(
        stderr(&io_conflict).contains("conflict"),
        "interpret_only must not bypass conflict: {}",
        stderr(&io_conflict)
    );

    // 6. R4 P1 #1: Delete caller's receipt, edit caller prompt+code AND change `env` ->
    //    `pdd test --approve-workspace caller` MUST STILL block `unknown` (lost baseline)!
    write_cfg(true, false, None);
    let state_receipts = home.path().join(".local/state/pdd/code-jit/receipts");
    let mac_receipts = home
        .path()
        .join("Library/Application Support/pdd/code-jit/receipts");
    for dir in [&state_receipts, &mac_receipts] {
        if dir.exists() {
            for entry in fs::read_dir(dir).unwrap() {
                let _ = fs::remove_file(entry.unwrap().path());
            }
        }
    }
    fs::write(repo.join(caller), "# Caller v2\n").unwrap();
    let caller_src = fs::read_to_string(repo.join("caller.py")).unwrap();
    fs::write(repo.join("caller.py"), format!("{caller_src}\n# edit\n")).unwrap();
    write_cfg(true, false, Some("LANG"));
    let lost = run(&["test", "--approve-workspace", "caller"]);
    assert_eq!(lost.status.code(), Some(1), "{}", stderr(&lost));
    assert!(
        stderr(&lost).contains("unknown"),
        "command change must not erase lost-baseline evidence: {}",
        stderr(&lost)
    );
}

#[test]
fn round5_jit_flag_stale_uses_interpreter_mixed_json_unavailable_runner_and_concurrent_mcp_relay() {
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

    let local_p = "prompts/local_door.prompt.md";
    let hosted_p = "prompts/hosted_only.prompt.md";
    let mcp_p = "prompts/mcp_tool.prompt.md";
    fs::write(repo.join(local_p), "# Local Door v1\n").unwrap();
    fs::write(repo.join(hosted_p), "# Hosted Only\n").unwrap();
    fs::write(repo.join(mcp_p), "# MCP Tool\n").unwrap();

    fs::write(
        repo.join("local_door.py"),
        r#"# Prompt: prompts/local_door.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"ok": True}}), flush=True)
"#,
    )
    .unwrap();
    // MCP server that sends a server->client request while handling request 1,
    // receives a concurrent request 2 before the client answers the server request,
    // replies to request 2 FIRST, then finishes request 1 once the client answers!
    fs::write(
        repo.join("mcp_srv.py"),
        r#"import json, sys
req1 = json.loads(next(sys.stdin))
# Ask the client something while req1 is in flight
print(json.dumps({"jsonrpc": "2.0", "id": "srv-ask", "method": "sampling/ask", "params": {}}), flush=True)
# Receive concurrent req2 before client replies to srv-ask, and answer req2 first!
req2 = json.loads(next(sys.stdin))
print(json.dumps({"jsonrpc": "2.0", "id": req2["id"], "result": {"second": True}}), flush=True)
# Now receive client's reply to srv-ask and finish req1!
srv_resp = json.loads(next(sys.stdin))
assert srv_resp["id"] == "srv-ask" and srv_resp["result"]["ok"] is True
print(json.dumps({"jsonrpc": "2.0", "id": req1["id"], "result": {"first": True}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (local_p): {
                        "kind": "door",
                        "start": ["python3", "-u", "local_door.py"]
                    },
                    (mcp_p): {
                        "kind": "mcp",
                        "start": ["python3", "-u", "mcp_srv.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/local_door.md"),
        "# Local\n\n## Acceptance criteria\n\n1. **c1** Ok.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/local_door.json"),
        json!({"entry_path": local_p, "steps": [{"id": "s1", "op": "ping", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/hosted_only.md"),
        "# Hosted\n\n## Acceptance criteria\n\n1. **c1** Ok.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/hosted_only.json"),
        json!({"entry_path": hosted_p, "steps": [{"id": "s1", "op": "ping", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/mcp_tool.md"),
        "# MCP\n\n## Acceptance criteria\n\n1. **c1** Ok.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/mcp_tool.json"),
        json!({"entry_path": mcp_p, "steps": [{"id": "s1", "op": "noop", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();

    let runner_log = home.path().join("r5_jit_runner.log");
    let runner = home.path().join("r5_jit_runner.mjs");
    fs::write(
        &runner,
        format!(
            r#"
import fs from 'node:fs';
fs.appendFileSync({log}, process.argv[2] + '\n');
console.log(JSON.stringify({{ exit_code: 0, rows: [{{ state: 'passed' }}] }}));
"#,
            log = serde_json::to_string(&runner_log.display().to_string()).unwrap()
        ),
    )
    .unwrap();

    // Warm local_door (not mcp_tool yet).
    passed(
        &Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(["test", "--approve-workspace", "local_door"])
            .output()
            .unwrap(),
    );

    // 1. R4 P2 #1: Mixed `--json` with passing local Story + unavailable hosted runner
    //    must NOT count unstarted hosted Stories in `total_turns` or report `engine: "mixed"`.
    let bad_runner = home.path().join("does-not-exist-runner.mjs");
    let unavail = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PDD_RUNTIME_RUNNER_PATH", &bad_runner)
        .args(["test", "--json", "local_door", "hosted_only"])
        .output()
        .unwrap();
    assert_ne!(unavail.status.code(), Some(0));
    let unavail_json: serde_json::Value =
        serde_json::from_slice(&unavail.stdout).expect("json envelope");
    assert_eq!(unavail_json["engine"], "local code");
    assert_eq!(unavail_json["accounting"]["total_turns"], 1);
    assert!(unavail_json["hosted"].is_null());

    // 2. R4 P1 #3: `pdd test --jit` on a stale target runs the hosted Interpreter runner
    //    directly instead of falling through to Client JIT (`run_jit`)!
    let _ = fs::remove_file(&runner_log);
    fs::write(repo.join(local_p), "# Local Door v2 stale\n").unwrap();
    let jit_stale = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .args(["test", "--jit", "local_door"])
        .output()
        .unwrap();
    passed(&jit_stale);
    assert!(
        stderr(&jit_stale).contains("Interpreter (stale)"),
        "{}",
        stderr(&jit_stale)
    );
    assert!(
        runner_log.exists(),
        "stale --jit target must execute hosted Interpreter runner, not Client JIT"
    );

    // 3. R4 P2 #3: Concurrent out-of-order MCP relay + server->client request without deadlock!
    //    Use `pdd mcp` on `mcp_tool` after marking `mcp_tool` unowned/ready via direct dev/ready.
    fs::write(repo.join(local_p), "# Local Door v1\n").unwrap();
    // Run `pdd mcp prompts/mcp_tool.prompt.md --dev`? Better: make mcp_tool `unowned: true` so it's immediately local!
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (local_p): {
                        "kind": "door",
                        "start": ["python3", "-u", "local_door.py"]
                    },
                    (mcp_p): {
                        "kind": "mcp",
                        "unowned": true,
                        "sources": ["mcp_srv.py"],
                        "start": ["python3", "-u", "mcp_srv.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    passed(
        &Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(["test", "--approve-workspace", "local_door"])
            .output()
            .unwrap(),
    );
    let mut mcp_child = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .args(["mcp"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let mut stdin = mcp_child.stdin.take().unwrap();
        // Send req 1, concurrent req 2, and answer to server's `srv-ask` request!
        writeln!(
            stdin,
            "{}",
            json!({"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"a"}})
        )
        .unwrap();
        writeln!(
            stdin,
            "{}",
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"b"}})
        )
        .unwrap();
        writeln!(
            stdin,
            "{}",
            json!({"jsonrpc":"2.0","id":"srv-ask","result":{"ok":true}})
        )
        .unwrap();
    }
    let mcp_out = mcp_child.wait_with_output().unwrap();
    passed(&mcp_out);
    assert!(
        stderr(&mcp_out).contains("local code"),
        "expected local MCP relay, got stderr: {}",
        stderr(&mcp_out)
    );
    let mcp_lines: Vec<serde_json::Value> = String::from_utf8_lossy(&mcp_out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        mcp_lines.len(),
        3,
        "expected srv-ask + id 2 + id 1: {mcp_lines:?}"
    );
    assert_eq!(mcp_lines[0]["id"], "srv-ask");
    assert_eq!(mcp_lines[1]["id"], 2);
    assert_eq!(mcp_lines[1]["result"]["second"], true);
    assert_eq!(mcp_lines[2]["id"], 1);
    assert_eq!(mcp_lines[2]["result"]["first"], true);
}

#[test]
fn round6_failed_reapproval_baseline_removed_binding_missing_input_initial_world_bool_secret_envelope_and_mcp_crash(
) {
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

    let unit_p = "prompts/item.prompt.md";
    let hosted_p = "prompts/hosted.prompt.md";
    let mcp_p = "prompts/crash_mcp.prompt.md";
    fs::write(repo.join(unit_p), "# Item v1\n").unwrap();
    fs::write(repo.join(hosted_p), "# Hosted\n").unwrap();
    fs::write(repo.join(mcp_p), "# Crash MCP\n").unwrap();
    fs::write(repo.join("helper.py"), "X = 1\n").unwrap();
    fs::write(repo.join("crash_mcp.py"), "import sys; sys.exit(7)\n").unwrap();
    fs::write(
        repo.join("item.py"),
        r#"# Prompt: prompts/item.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), "fail_now")):
        print(json.dumps({"id": i, "result": {"ok": False}}), flush=True)
        continue
    if op == "read_init":
        print(json.dumps({"id": i, "port": {"op": "key-value.get", "args": {"key": "disk"}}}), flush=True)
        kv = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"disk": kv}}), flush=True)
        continue
    if op == "bool_sec":
        v = os.environ.get("SECRET_BOOL", "true").lower() == "true"
        print(json.dumps({"id": i, "result": {"flag": v}}), flush=True)
        continue
    print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
"#,
    )
    .unwrap();

    let write_cfg = |include_item: bool, include_helper: bool, extra_env: Option<&str>| {
        let mut envs = vec!["SECRET_BOOL"];
        if let Some(e) = extra_env {
            envs.push(e);
        }
        let mut targets = serde_json::Map::new();
        if include_item {
            let mut item = json!({
                "kind": "door",
                "start": ["python3", "-u", "item.py"],
                "actions": ["key-value.get"],
                "env": envs
            });
            if include_helper {
                item["inputs"] = json!(["helper.py"]);
            }
            targets.insert(unit_p.into(), item);
        }
        targets.insert(
            mcp_p.into(),
            json!({
                "kind": "mcp",
                "unowned": true,
                "sources": ["crash_mcp.py"],
                "start": ["python3", "-u", "crash_mcp.py"]
            }),
        );
        fs::write(
            repo.join("pdd.json"),
            json!({"code": {"targets": targets}}).to_string(),
        )
        .unwrap();
    };
    write_cfg(true, true, None);

    fs::write(
        repo.join("user_stories/item.md"),
        "# Item\n\n## Acceptance criteria\n\n1. **c1** Ok.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/item.json"),
        json!({"entry_path": unit_p, "steps": [{"id": "s1", "op": "ping", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/init_w.md"),
        "# Init world\n\n## Acceptance criteria\n\n1. **c1** Sees disk A.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/init_w.json"),
        json!({
            "entry_path": unit_p,
            "initial_world": {"values": {"disk": "A"}},
            "steps": [{"id": "s1", "op": "read_init", "input": {}, "checks": {"c1": [["result", "/disk", "=", "A"]]}}]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/bool_mix.md"),
        "# Bool mix\n\n## Acceptance criteria\n\n1. **c1** Local.\n2. **c2** Hosted.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/bool_mix.json"),
        json!({
            "entry_path": unit_p,
            "steps": [
                {"id": "s1", "entry_path": unit_p, "op": "bool_sec", "input": {}, "checks": {"c1": [["result", "/flag", "=", true]]}},
                {"id": "s2", "entry_path": hosted_p, "op": "echo", "input": {"f": {"$step_result": {"step_id": "s1", "path": "/flag"}}}, "checks": {"c2": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/mix_env.md"),
        "# Mix env\n\n## Acceptance criteria\n\n1. **c1** Local.\n2. **c2** Hosted.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/mix_env.json"),
        json!({
            "entry_path": unit_p,
            "steps": [
                {"id": "s1", "entry_path": unit_p, "op": "ping", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}},
                {"id": "s2", "entry_path": hosted_p, "op": "echo", "input": {}, "checks": {"c2": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/hosted_batch.md"),
        "# Hosted batch\n\n## Acceptance criteria\n\n1. **c1** Ok.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/hosted_batch.json"),
        json!({"entry_path": hosted_p, "steps": [{"id": "s1", "op": "a", "input": {}, "checks": {"c1": [["result", "/ok", "=", true]]}}]}).to_string(),
    )
    .unwrap();

    let runner = home.path().join("r6_runner.mjs");
    fs::write(
        &runner,
        r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
const mode = process.env.R6_MODE || 'ok';
if (process.argv[2] === 'call') {
  if (mode === 'pure_no_rev') {
    console.log(JSON.stringify({ ok: true, result: { ok: true }, usage: { calls: 1 } }));
  } else if (mode === 'contradict_expected') {
    console.log(JSON.stringify({ ok: true, result: { ok: true }, base_world_revision: payload.expected_world_revision, expected_world_revision: 99, usage: { calls: 1 } }));
  } else if (mode === 'ok_true_uncertain') {
    console.log(JSON.stringify({ ok: true, side_effect_started: true, error: { code: 'uncertain-effect' } }));
  } else {
    console.log(JSON.stringify({ ok: true, result: { ok: true }, base_world_revision: payload.expected_world_revision, usage: { calls: 1 } }));
  }
} else {
  if (mode === 'refused_row') {
    console.log(JSON.stringify({ exit_code: 4, rows: [{ test: 'tests/hosted_batch.json', state: 'refused' }] }));
    process.exit(4);
  }
  console.log(JSON.stringify({ exit_code: 0, rows: [{ test: 'tests/hosted_batch.json', state: 'passed' }] }));
}
"#,
    )
    .unwrap();

    let run = |mode: &str, bool_sec: Option<&str>, args: &[&str]| {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("R6_MODE", mode)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(args);
        if let Some(s) = bool_sec {
            cmd.env("SECRET_BOOL", s);
        }
        cmd.output().unwrap()
    };

    passed(&run("ok", None, &["test", "--approve-workspace", "item"]));

    // 1. R5 P2 #4: Crashing MCP server exiting 7 with client stdin still open MUST return exit 7 (not 0)!
    let mut mcp_child = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .args(["mcp"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let _keep_stdin_open = mcp_child.stdin.take();
    let mcp_status = mcp_child.wait().unwrap();
    assert_eq!(
        mcp_status.code(),
        Some(7),
        "MCP crash must propagate exit 7"
    );

    // 2. R5 P1 #4: Warm run of `init_w` sees authored `initial_world` KV state `"disk": "A"`!
    passed(&run("ok", None, &["test", "init_w"]));

    // 3. R5 P1 #9: Boolean secret (`true`) blocked in mixed hosted input AND redacted in direct Door JSON!
    let bool_leak = run("ok", Some("true"), &["test", "bool_mix"]);
    assert_eq!(bool_leak.status.code(), Some(1));
    assert!(
        stderr(&bool_leak).contains("local-secret-leak-blocked"),
        "{}",
        stderr(&bool_leak)
    );
    let bool_door = run(
        "ok",
        Some("true"),
        &["door", "check", unit_p, "--call", "bool_sec", "--json"],
    );
    passed(&bool_door);
    let bool_door_json: serde_json::Value = serde_json::from_slice(&bool_door.stdout).unwrap();
    assert_eq!(bool_door_json["result"]["flag"], "[REDACTED]");

    // 4. Q2 locked contract (#4247) + R5 P1 #7 & #8: A pure hosted reply omitting revision falls
    //    back cleanly to running that Story wholly on the Interpreter; contradictory expected_world_revision
    //    and `{"ok":true,"side_effect_started":true,"error":{"code":"uncertain-effect"}}` MUST still fail!
    let no_rev_fallback = run("pure_no_rev", None, &["test", "mix_env"]);
    passed(&no_rev_fallback);
    assert!(
        stderr(&no_rev_fallback).contains("tests/mix_env.json: Interpreter"),
        "pure_no_rev must fall back wholly to Interpreter: {}",
        stderr(&no_rev_fallback)
    );
    for (mode, expect_err) in [
        ("contradict_expected", "revision-mismatch"),
        ("ok_true_uncertain", "uncertain-effect"),
    ] {
        let out = run(mode, None, &["test", "mix_env"]);
        assert_eq!(out.status.code(), Some(1), "{mode}: {}", stderr(&out));
        assert!(
            stderr(&out).contains(expect_err),
            "{mode}: {}",
            stderr(&out)
        );
    }

    // 5. R5 P2 #2: Mixed JSON with refused hosted row (`state: "refused"`, exit 4) does NOT count as executed!
    let refused_mix = run(
        "refused_row",
        None,
        &["test", "--json", "item", "hosted_batch"],
    );
    assert_eq!(refused_mix.status.code(), Some(4));
    let refused_json: serde_json::Value = serde_json::from_slice(&refused_mix.stdout).unwrap();
    assert_eq!(refused_json["engine"], "local code");
    assert_eq!(refused_json["accounting"]["total_turns"], 1);

    // 6. R5 P1 #1: Failed run AFTER command re-approval MUST preserve prior passing baseline!
    write_cfg(true, true, Some("LANG"));
    fs::write(repo.join("fail_now"), "1").unwrap();
    let fail_reapprove = run("ok", None, &["test", "--approve-workspace", "item"]);
    assert_eq!(fail_reapprove.status.code(), Some(1));
    fs::remove_file(repo.join("fail_now")).unwrap();
    fs::write(repo.join(unit_p), "# Item v2 stale\n").unwrap();
    // R5 P2 #1: Blocked `pdd test --ci --no-jit --json` emits structured JSON on stdout!
    let ci_json_out = run("ok", None, &["test", "--ci", "--no-jit", "--json", "item"]);
    assert_eq!(
        ci_json_out.status.code(),
        Some(1),
        "{}",
        stderr(&ci_json_out)
    );
    assert!(
        stderr(&ci_json_out).contains("ci-stale"),
        "{}",
        stderr(&ci_json_out)
    );
    let ci_json: serde_json::Value =
        serde_json::from_slice(&ci_json_out.stdout).expect("blocked --json must write stdout JSON");
    assert_eq!(ci_json["ok"], false);
    assert_eq!(ci_json["engine"], "blocked");

    // 7. R5 P1 #2: Removing `item` binding from `pdd.json` MUST NOT bypass `ci-stale`!
    write_cfg(false, false, None);
    let removed_ci = run("ok", None, &["test", "--ci", "--no-jit", "item"]);
    assert_eq!(removed_ci.status.code(), Some(1), "{}", stderr(&removed_ci));
    assert!(
        stderr(&removed_ci).contains("ci-stale"),
        "{}",
        stderr(&removed_ci)
    );

    // 8. R5 P1 #3: Update item prompt + restore binding, re-warm, then delete tracked `helper.py` AND
    //    remove it from `inputs` in `pdd.json` -> unapproved command change MUST NOT hide `unknown`!
    fs::write(repo.join(unit_p), "# Item v3\n").unwrap();
    write_cfg(true, true, None);
    passed(&run("ok", None, &["test", "--approve-workspace", "item"]));
    fs::remove_file(repo.join("helper.py")).unwrap();
    write_cfg(true, false, None);
    let vanished = run("ok", None, &["test", "--no-jit", "item"]);
    assert_eq!(vanished.status.code(), Some(1), "{}", stderr(&vanished));
    assert!(
        stderr(&vanished).contains("unknown"),
        "vanished tracked input must block unknown even before approval: {}",
        stderr(&vanished)
    );
}

#[test]
fn round7_removed_callee_ci_guard_failed_contract_env_change_cold_callee_stories_non_door_callee_leading_zero_secret_uncertain_precedence_and_mcp_entry(
) {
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

    let caller = "prompts/caller.prompt.md";
    let callee = "prompts/callee.prompt.md";
    let cli_p = "prompts/cli_entry.prompt.md";
    let mcp_p = "prompts/mcp_only.prompt.md";
    let hosted = "prompts/hosted.prompt.md";
    fs::write(repo.join(caller), "# Caller v1\n").unwrap();
    fs::write(repo.join(callee), "# Callee v1\n").unwrap();
    fs::write(repo.join(cli_p), "# CLI Entry\n").unwrap();
    fs::write(repo.join(mcp_p), "# MCP Only\n").unwrap();
    fs::write(repo.join(hosted), "# Hosted\n").unwrap();

    fs::write(
        repo.join("caller.py"),
        format!(
            r#"# Prompt: prompts/caller.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "pin":
        pin = int(os.environ.get("SECRET_PIN", "0"))
        print(json.dumps({{"id": i, "result": {{"pin": pin}}}}), flush=True)
        continue
    if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), "break_caller")):
        print(json.dumps({{"id": i, "result": {{"total": -1}}}}), flush=True)
        continue
    print(json.dumps({{"id": i, "invoke": {{"prompt": {callee}, "op": "double", "input": {{"n": req["call"]["input"]["n"]}}}}}}), flush=True)
    nested = json.loads(next(sys.stdin))
    print(json.dumps({{"id": i, "result": {{"total": nested["invoke_result"]["val"]}}}}), flush=True)
"#,
            callee = serde_json::to_string(callee).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("callee.py"),
        r#"# Prompt: prompts/callee.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"val": req["call"]["input"]["n"] * 2}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(repo.join("cli_entry.py"), "print('cli')\n").unwrap();
    fs::write(
        repo.join("mcp_reply_crash.py"),
        r#"import json, sys
req = json.loads(next(sys.stdin))
print(json.dumps({"jsonrpc": "2.0", "id": req["id"], "result": {"ok": True}}), flush=True)
sys.exit(7)
"#,
    )
    .unwrap();

    let write_cfg = |callee_mode: &str, extra_env: Option<&str>| {
        let mut envs = vec!["SECRET_PIN"];
        if let Some(e) = extra_env {
            envs.push(e);
        }
        let mut targets = serde_json::Map::new();
        targets.insert(
            caller.into(),
            json!({
                "kind": "door",
                "start": ["python3", "-u", "caller.py"],
                "env": envs,
                "invokes": [[callee, "double"]]
            }),
        );
        if callee_mode == "door" {
            targets.insert(
                callee.into(),
                json!({"kind": "door", "start": ["python3", "-u", "callee.py"]}),
            );
        } else if callee_mode == "cli" {
            targets.insert(
                callee.into(),
                json!({"kind": "cli", "start": ["python3", "-u", "cli_entry.py"]}),
            );
        }
        targets.insert(
            cli_p.into(),
            json!({"kind": "cli", "unowned": true, "sources": ["cli_entry.py"], "start": ["python3", "cli_entry.py"]}),
        );
        targets.insert(
            mcp_p.into(),
            json!({"kind": "mcp", "unowned": true, "sources": ["mcp_reply_crash.py"], "start": ["python3", "-u", "mcp_reply_crash.py"]}),
        );
        fs::write(
            repo.join("pdd.json"),
            json!({"entry": cli_p, "code": {"targets": targets}}).to_string(),
        )
        .unwrap();
    };
    write_cfg("door", None);

    fs::write(
        repo.join("user_stories/caller.md"),
        "# Caller\n\n## Acceptance criteria\n\n1. **c1** Doubles.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/caller.json"),
        json!({"entry_path": caller, "steps": [{"id": "s1", "op": "run", "input": {"n": 4}, "checks": {"c1": [["result", "/total", "=", 8]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/callee.md"),
        "# Callee\n\n## Acceptance criteria\n\n1. **c1** Doubles.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/callee.json"),
        json!({"entry_path": callee, "steps": [{"id": "s1", "op": "double", "input": {"n": 4}, "checks": {"c1": [["result", "/val", "=", 99]]}}]}).to_string(),
    )
    .unwrap();

    let runner = home.path().join("r7_runner.mjs");
    fs::write(
        &runner,
        r#"
import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
const mode = process.env.R7_MODE || 'ok';
if (process.argv[2] === 'call') {
  if (mode === 'uncertain_contradict') {
    console.log(JSON.stringify({
      ok: false,
      error: { code: 'uncertain-effect', message: 'lost write' },
      side_effect_started: true,
      base_world_revision: payload.expected_world_revision,
      expected_world_revision: 99
    }));
    process.exit(1);
  }
  console.log(JSON.stringify({ ok: true, result: { ok: true }, base_world_revision: payload.expected_world_revision, usage: { calls: 1 } }));
} else {
  console.log(JSON.stringify({ exit_code: 0, rows: [{ test: 'tests/caller.json', state: 'passed' }] }));
}
"#,
    )
    .unwrap();

    let run = |mode: &str, pin: Option<&str>, args: &[&str]| {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("R7_MODE", mode)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .args(args);
        if let Some(p) = pin {
            cmd.env("SECRET_PIN", p);
        }
        cmd.output().unwrap()
    };

    // 1. R6 P1 #3: Cold Door callee with failing Story MUST block caller warming!
    let cold_bad_callee = run("ok", None, &["test", "--approve-workspace", "caller"]);
    assert_eq!(
        cold_bad_callee.status.code(),
        Some(1),
        "cold Door callee's failing Story MUST block caller warming: {}",
        stderr(&cold_bad_callee)
    );

    fs::write(
        repo.join("tests/callee.json"),
        json!({"entry_path": callee, "steps": [{"id": "s1", "op": "double", "input": {"n": 4}, "checks": {"c1": [["result", "/val", "=", 8]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/pin_mix.md"),
        "# Pin\n\n## Acceptance criteria\n\n1. **c1** Pin.\n2. **c2** Hosted.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/pin_mix.json"),
        json!({
            "entry_path": caller,
            "steps": [
                {"id": "s1", "entry_path": caller, "op": "pin", "input": {}, "checks": {"c1": [["result", "/pin", ">=", 0]]}},
                {"id": "s2", "entry_path": hosted, "op": "echo", "input": {"p": {"$step_result": {"step_id": "s1", "path": "/pin"}}}, "checks": {"c2": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    )
    .unwrap();
    passed(&run("ok", None, &["test", "--approve-workspace", "caller"]));

    // 2. R6 P1 #9 + R6 P2 #4: Ready MCP target runs offline even when `entry` is CLI,
    //    AND propagates exit 7 when server crashes right after replying on stdin EOF!
    let mut mcp_child = Command::new(BIN)
        .current_dir(&repo)
        .env_clear()
        .env("HOME", home.path())
        .env("PATH", test_path())
        .args(["mcp"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let mut stdin = mcp_child.stdin.take().unwrap();
        writeln!(
            stdin,
            "{}",
            json!({"jsonrpc":"2.0","id":1,"method":"ping","params":{}})
        )
        .unwrap();
    }
    let mcp_out = mcp_child.wait_with_output().unwrap();
    assert_eq!(
        mcp_out.status.code(),
        Some(7),
        "MCP server crash after replying must return exit 7 (not 0), stderr: {}",
        stderr(&mcp_out)
    );
    assert!(
        stderr(&mcp_out).contains("local code"),
        "{}",
        stderr(&mcp_out)
    );

    // 3. R6 P1 #8: Leading-zero numeric secret (`012345` -> JSON `12345`) blocked & redacted!
    let lz_leak = run("ok", Some("012345"), &["test", "pin_mix"]);
    assert_eq!(lz_leak.status.code(), Some(1));
    assert!(
        stderr(&lz_leak).contains("local-secret-leak-blocked"),
        "{}",
        stderr(&lz_leak)
    );
    let lz_door = run(
        "ok",
        Some("012345"),
        &["door", "check", caller, "--call", "pin", "--json"],
    );
    passed(&lz_door);
    let lz_json: serde_json::Value = serde_json::from_slice(&lz_door.stdout).unwrap();
    assert_eq!(lz_json["result"]["pin"], "[REDACTED]");

    // 4. R6 P1 #7: Contradictory revisions with `side_effect_started: true` reports `uncertain-effect`!
    let unc = run("uncertain_contradict", None, &["test", "pin_mix"]);
    assert_eq!(unc.status.code(), Some(1));
    assert!(
        stderr(&unc).contains("uncertain-effect"),
        "uncertain-effect must win over contradictory revisions: {}",
        stderr(&unc)
    );

    // 5. R6 P1 #4: Non-Door callee (`kind: "cli"`) blocks BEFORE starting caller!
    write_cfg("cli", None);
    let non_door = run("ok", None, &["test", "--approve-workspace", "caller"]);
    assert_eq!(non_door.status.code(), Some(1));
    assert!(
        stderr(&non_door).contains("missing-binding"),
        "{}",
        stderr(&non_door)
    );

    // 6. R6 P1 #1: Removing stale callee binding still enforces `ci-stale`!
    write_cfg("door", None);
    passed(&run("ok", None, &["test", "--approve-workspace", "caller"]));
    fs::write(repo.join(callee), "# Callee v2 stale\n").unwrap();
    write_cfg("none", None);
    let removed_callee_ci = run("ok", None, &["test", "--ci", "--no-jit", "caller"]);
    assert_eq!(
        removed_callee_ci.status.code(),
        Some(1),
        "{}",
        stderr(&removed_callee_ci)
    );
    assert!(
        stderr(&removed_callee_ci).contains("ci-stale"),
        "removing stale callee binding must not bypass ci-stale: {}",
        stderr(&removed_callee_ci)
    );

    // 7. R6 P1 #2: Tweaking ONLY `env` after a failed local check still blocks `failed-contract`!
    fs::write(repo.join(callee), "# Callee v1\n").unwrap();
    write_cfg("door", None);
    passed(&run("ok", None, &["test", "--approve-workspace", "caller"]));
    fs::write(repo.join("break_caller"), "1").unwrap();
    assert_eq!(run("ok", None, &["test", "caller"]).status.code(), Some(1));
    write_cfg("door", Some("LANG"));
    let env_bypass = run("ok", None, &["test", "--no-jit", "caller"]);
    assert_eq!(env_bypass.status.code(), Some(1), "{}", stderr(&env_bypass));
    assert!(
        stderr(&env_bypass).contains("failed-contract"),
        "env tweak must not clear failed-contract before reapproval: {}",
        stderr(&env_bypass)
    );
}

#[test]
fn round8_ready_door_prompt_interpret_only_callee_unknown_result_and_mcp_eof() {
    use serde_json::Value;
    use std::process::Stdio;
    let stdout = |o: &Output| String::from_utf8_lossy(&o.stdout).into_owned();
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

    let caller = "prompts/caller.prompt.md";
    let callee = "prompts/callee.prompt.md";
    let hosted = "prompts/hosted.prompt.md";
    let mcp_p = "prompts/mcp_notify.prompt.md";
    fs::write(repo.join(caller), "# Caller\n").unwrap();
    fs::write(repo.join(callee), "# Callee\n").unwrap();
    fs::write(repo.join(hosted), "# Hosted\n").unwrap();
    fs::write(repo.join(mcp_p), "# MCP Notify\n").unwrap();

    fs::write(
        repo.join("caller.py"),
        format!(
            r#"# Prompt: prompts/caller.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "ping":
        print(json.dumps({{"id": i, "result": {{"pong": True}}}}), flush=True)
    else:
        print(json.dumps({{"id": i, "invoke": {{"prompt": {callee}, "op": "double", "input": {{"n": req["call"]["input"]["n"]}}}}}}), flush=True)
        nested = json.loads(next(sys.stdin))
        print(json.dumps({{"id": i, "result": {{"total": nested["invoke_result"]["val"]}}}}), flush=True)
"#,
            callee = serde_json::to_string(callee).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("callee.py"),
        r#"# Prompt: prompts/callee.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"val": req["call"]["input"]["n"] * 2}}), flush=True)
"#,
    )
    .unwrap();
    // MCP server that sends response + trailing notification after a request,
    // and emits a notification when receiving a client notification.
    fs::write(
        repo.join("mcp_notify.py"),
        r#"import json, sys
for line in sys.stdin:
    msg = json.loads(line)
    if "id" in msg:
        print(json.dumps({"jsonrpc": "2.0", "id": msg["id"], "result": {"ok": True}}), flush=True)
        print(json.dumps({"jsonrpc": "2.0", "method": "notifications/trailing", "params": {"after": msg["id"]}}), flush=True)
    else:
        print(json.dumps({"jsonrpc": "2.0", "method": "notifications/ack", "params": {"method": msg.get("method")}}), flush=True)
"#,
    )
    .unwrap();

    fs::write(
        repo.join("user_stories/caller.md"),
        "# Caller\n\n## Acceptance criteria\n\n1. **caller-ok** Caller passes.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/caller.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": caller,
            "steps": [
                {"id": "s1", "op": "run", "input": {"n": 4}, "checks": {"caller-ok": [["result", "/total", "=", 8]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/callee.md"),
        "# Callee\n\n## Acceptance criteria\n\n1. **callee-ok** Callee passes.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/callee.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": callee,
            "steps": [
                {"id": "c1", "op": "double", "input": {"n": 3}, "checks": {"callee-ok": [["result", "/val", "=", 6]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/mixed_null.md"),
        "# Mixed Null\n\n## Acceptance criteria\n\n1. **mixed-null-ok** Local then hosted step.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/mixed_null.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": caller,
            "steps": [
                {"id": "m1", "entry_path": caller, "op": "ping", "input": {}, "checks": {"mixed-null-ok": [["result", "/pong", "=", true]]}},
                {"id": "m2", "entry_path": hosted, "op": "noop", "input": {}, "checks": {"mixed-null-ok": [["result", "", "=", null]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();

    let runner = home.path().join("runner.mjs");
    fs::write(
        &runner,
        r#"
const mode = process.env.FAKE_RUNNER_MODE || "check_ok";
if (mode === "missing_result_uncertain") {
  console.log(JSON.stringify({ ok: true, base_world_revision: 1, side_effect_started: true }));
  process.exit(0);
}
if (mode === "explicit_null_result") {
  console.log(JSON.stringify({ ok: true, result: null, base_world_revision: 1, world_revision: 2 }));
  process.exit(0);
}
if (mode === "hosted_unavailable") {
  console.log(JSON.stringify({ ok: false, error: { code: "runtime_unavailable", message: "down" } }));
  process.exit(5);
}
if (process.argv.includes("call")) {
  console.log(JSON.stringify({ ok: true, result: null, base_world_revision: 1, world_revision: 2 }));
  process.exit(0);
}
console.log(JSON.stringify({ ok: true, summary: { passed: 1, failed: 0 }, passed: 1, failed: 0 }));
process.exit(0);
"#,
    )
    .unwrap();

    let write_cfg = |callee_target: Value| {
        let mut targets = serde_json::Map::new();
        targets.insert(
            caller.into(),
            json!({
                "kind": "door",
                "start": ["python3", "-u", "caller.py"],
                "invokes": [[callee, "double"]]
            }),
        );
        targets.insert(callee.into(), callee_target);
        targets.insert(
            mcp_p.into(),
            json!({
                "kind": "mcp",
                "unowned": true,
                "sources": ["mcp_notify.py"],
                "start": ["python3", "-u", "mcp_notify.py"]
            }),
        );
        fs::write(
            repo.join("pdd.json"),
            serde_json::to_string_pretty(&json!({
                "entry": caller,
                "code": { "targets": targets }
            }))
            .unwrap(),
        )
        .unwrap();
    };

    let run = |mode: &str, stdin_data: Option<&str>, args: &[&str]| {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&repo)
            .args(args)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", home.path().join("state"))
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("PDD_RUNTIME_TOKEN", "test-token")
            .env("FAKE_RUNNER_MODE", mode);
        if let Some(data) = stdin_data {
            cmd.stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            let mut child = cmd.spawn().unwrap();
            use std::io::Write;
            child
                .stdin
                .take()
                .unwrap()
                .write_all(data.as_bytes())
                .unwrap();
            child.wait_with_output().unwrap()
        } else {
            cmd.stdin(Stdio::null()).output().unwrap()
        }
    };

    write_cfg(json!({"kind": "door", "start": ["python3", "-u", "callee.py"]}));
    passed(&run(
        "check_ok",
        None,
        &["test", "--approve-workspace", "caller"],
    ));

    // 1. R7 P1 #1: Ready Door prompt works directly without `--call` (`pdd prompts/...` and `pdd .`).
    let bare_prompt = run("hosted_unavailable", None, &[caller]);
    passed(&bare_prompt);
    assert!(
        stderr(&bare_prompt).contains("local code (ready, 0 AI calls)"),
        "bare ready Door prompt must run locally: {}",
        stderr(&bare_prompt)
    );
    let bare_dot = run("hosted_unavailable", None, &["."]);
    passed(&bare_dot);
    assert!(
        stderr(&bare_dot).contains("local code (ready, 0 AI calls)"),
        "pdd . with ready Door entry must run locally: {}",
        stderr(&bare_dot)
    );
    assert!(
        stdout(&bare_dot).contains("Door ready"),
        "expected Door ready status: {}",
        stdout(&bare_dot)
    );
    let stdin_door = run(
        "hosted_unavailable",
        Some(r#"{"op":"ping","input":{}}"#),
        &[caller],
    );
    passed(&stdin_door);
    let stdin_res: Value = serde_json::from_str(stdout(&stdin_door).trim()).unwrap();
    assert_eq!(stdin_res["pong"], json!(true));

    // 2. R7 P1 #6: Hosted reply missing `result` with `side_effect_started: true` must halt with `uncertain-effect`!
    let missing_res = run("missing_result_uncertain", None, &["test", "mixed_null"]);
    assert_eq!(
        missing_res.status.code(),
        Some(1),
        "missing result key must not fabricate null: {}",
        stderr(&missing_res)
    );
    assert!(
        stderr(&missing_res).contains("uncertain-effect"),
        "expected uncertain-effect: {}",
        stderr(&missing_res)
    );
    // Explicit `"result": null` succeeds.
    passed(&run("explicit_null_result", None, &["test", "mixed_null"]));

    // 3. R7 P2 #2: Failed hosted step (`runtime_unavailable`, exit 5) in mixed Story reports `"engine": "mixed"`.
    let failed_hosted = run(
        "hosted_unavailable",
        None,
        &["test", "--json", "mixed_null"],
    );
    assert_eq!(failed_hosted.status.code(), Some(1));
    let fh_env: Value = serde_json::from_str(stdout(&failed_hosted).trim()).unwrap();
    assert_eq!(fh_env["ok"], json!(false));
    assert_eq!(
        fh_env["engine"],
        json!("mixed"),
        "failed hosted step must report mixed engine, not local code: {fh_env}"
    );
    assert!(
        stderr(&failed_hosted).contains("prompts/hosted.prompt.md: Interpreter"),
        "stderr must attribute hosted owner: {}",
        stderr(&failed_hosted)
    );

    // 4. R7 P2 #1: MCP relay drains trailing server notifications on stdin EOF,
    // AND delivers server output for notification-only client input.
    let mcp_req = run(
        "hosted_unavailable",
        Some("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}\n"),
        &["mcp"],
    );
    passed(&mcp_req);
    let mcp_out = stdout(&mcp_req);
    assert!(
        mcp_out.contains("\"id\":1") && mcp_out.contains("notifications/trailing"),
        "MCP relay dropped trailing server notification on stdin EOF: {mcp_out}"
    );
    let mcp_notif = run(
        "hosted_unavailable",
        Some("{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n"),
        &["mcp"],
    );
    passed(&mcp_notif);
    assert!(
        stdout(&mcp_notif).contains("notifications/ack"),
        "MCP relay dropped server output on notification-only client input: {}",
        stdout(&mcp_notif)
    );

    // 5. R7 P1 #2: An `interpret-only` callee routes its Door caller to Interpreter (`callee-interpreter`)
    // instead of blocking with `missing-binding`.
    write_cfg(json!({"kind": "interpret-only"}));
    let io_callee = run("check_ok", None, &["test", "--approve-workspace", "caller"]);
    passed(&io_callee);
    assert!(
        stderr(&io_callee).contains("prompts/caller.prompt.md: Interpreter (callee-interpreter)"),
        "expected caller demotion to Interpreter: {}",
        stderr(&io_callee)
    );
    assert!(
        stderr(&io_callee).contains("prompts/callee.prompt.md: Interpreter (interpret-only)"),
        "expected callee interpret-only label: {}",
        stderr(&io_callee)
    );

    // 6. R7 P2 #3: Legacy-only repo with `--target code|both --no-jit|--interpreter-only --json` emits JSON envelope.
    let legacy_repo = home.path().join("legacy");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(legacy_repo.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&legacy_repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    fs::write(
        legacy_repo.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "code": { "commands": { "prompts/app.prompt.md": "true" } }
        }))
        .unwrap(),
    )
    .unwrap();
    for args in [
        &["test", "--target", "code", "--no-jit", "--json"][..],
        &["test", "--target", "both", "--interpreter-only", "--json"][..],
    ] {
        let out = Command::new(BIN)
            .current_dir(&legacy_repo)
            .args(args)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", home.path().join("legacy-state"))
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        let env: Value = serde_json::from_str(stdout(&out).trim()).unwrap_or_else(|e| {
            panic!(
                "expected JSON envelope for {args:?}, got stdout={:?}: {e}",
                stdout(&out)
            )
        });
        assert_eq!(env["ok"], json!(false));
        assert_eq!(env["engine"], json!("blocked"));
        assert_eq!(env["error"]["message"], json!("forced"));
    }
}

#[test]
fn round9_nested_callee_invalidation_story_fix_reverify_single_json_mcp_large_and_affected_json() {
    use serde_json::Value;
    use std::process::Stdio;
    let stdout = |o: &Output| String::from_utf8_lossy(&o.stdout).into_owned();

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
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.email", "test@example.com"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.name", "Test User"])
            .output()
            .unwrap(),
    );

    let caller = "prompts/caller.prompt.md";
    let callee = "prompts/callee.prompt.md";
    let hosted = "prompts/hosted.prompt.md";
    let mcp_p = "prompts/mcp_big.prompt.md";
    fs::write(repo.join(caller), "# Caller\n").unwrap();
    fs::write(repo.join(callee), "# Callee\n").unwrap();
    fs::write(repo.join(hosted), "# Hosted\n").unwrap();
    fs::write(repo.join(mcp_p), "# MCP Big\n").unwrap();

    fs::write(
        repo.join("caller.py"),
        format!(
            r#"# Prompt: prompts/caller.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({{"v": "pdd.door.v2", "setup_ok": True}}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "set_disk":
        print(json.dumps({{"id": i, "port": {{"op": "key-value.set", "args": {{"key": "disk", "value": "A"}}}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({{"id": i, "result": {{"disk": "A"}}}}), flush=True)
    elif op == "get_disk":
        print(json.dumps({{"id": i, "port": {{"op": "key-value.get", "args": {{"key": "disk"}}}}}}), flush=True)
        v = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({{"id": i, "result": {{"disk": v}}}}), flush=True)
    else:
        print(json.dumps({{"id": i, "invoke": {{"prompt": {callee}, "op": "double", "input": {{"n": req["call"]["input"]["n"]}}}}}}), flush=True)
        nested = json.loads(next(sys.stdin))
        print(json.dumps({{"id": i, "result": {{"total": nested["invoke_result"]["val"]}}}}), flush=True)
"#,
            callee = serde_json::to_string(callee).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        repo.join("callee.py"),
        r#"# Prompt: prompts/callee.prompt.md
import json, os, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    n = req["call"]["input"]["n"]
    if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), "crash_callee")) and n == 4:
        sys.exit(9)
    print(json.dumps({"id": req["id"], "result": {"val": n * 2}}), flush=True)
"#,
    )
    .unwrap();
    // MCP server: for request id 1 replies with 256 KiB BEFORE reading request 2 (deadlock test);
    // for notification-only waits 350ms on EOF then exits 7 (slow shutdown exit status test).
    fs::write(
        repo.join("mcp_big.py"),
        r#"import json, sys, time
had_id = False
for line in sys.stdin:
    msg = json.loads(line)
    if "id" in msg:
        had_id = True
        pad = "x" * (200 * 1024)
        print(json.dumps({"jsonrpc": "2.0", "id": msg["id"], "result": {"len": len(pad), "pad": pad}}), flush=True)
if not had_id:
    time.sleep(0.35)
    sys.exit(7)
"#,
    )
    .unwrap();

    fs::write(
        repo.join("user_stories/caller.md"),
        "# Caller\n\n## Acceptance criteria\n\n1. **c1** Caller passes.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/caller.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": caller,
            "steps": [
                {"id": "s1", "op": "run", "input": {"n": 4}, "checks": {"c1": [["result", "/total", "=", 8]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/callee.md"),
        "# Callee\n\n## Acceptance criteria\n\n1. **c1** Callee passes.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/callee.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": callee,
            "steps": [
                {"id": "k1", "op": "double", "input": {"n": 3}, "checks": {"c1": [["result", "/val", "=", 6]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    // Two consecutive hosted turns mutating top-level `disk` then `values.disk`, then local read.
    fs::write(
        repo.join("user_stories/seq_hosted.md"),
        "# Seq Hosted\n\n## Acceptance criteria\n\n1. **s1** Sequential hosted updates reconcile.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/seq_hosted.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": caller,
            "steps": [
                {"id": "h0", "entry_path": caller, "op": "set_disk", "input": {}, "checks": {"s1": [["result", "/disk", "=", "A"]]}},
                {"id": "h1", "entry_path": hosted, "op": "step1", "input": {}, "checks": {"s1": [["result", "/ok", "=", true]]}},
                {"id": "h2", "entry_path": hosted, "op": "step2", "input": {}, "checks": {"s1": [["result", "/ok", "=", true]]}},
                {"id": "h3", "entry_path": caller, "op": "get_disk", "input": {}, "checks": {"s1": [["result", "/disk", "=", "C"]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    // Hosted-only Story missing a required acceptance criterion in scenario JSON -> refusal exit 4.
    fs::write(
        repo.join("user_stories/hosted_bad.md"),
        "# Hosted Bad\n\n## Acceptance criteria\n\n1. **req1** First criterion.\n2. **req2** Missing criterion.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/hosted_bad.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": hosted,
            "steps": [
                {"id": "b1", "op": "noop", "input": {}, "checks": {"req1": [["result", "/ok", "=", true]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();

    fs::write(
        repo.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "code": {
                "targets": {
                    caller: {
                        "kind": "door",
                        "start": ["python3", "-u", "caller.py"],
                        "actions": ["key-value.set", "key-value.get"],
                        "invokes": [[callee, "double"]]
                    },
                    callee: {
                        "kind": "door",
                        "start": ["python3", "-u", "callee.py"]
                    },
                    mcp_p: {
                        "kind": "mcp",
                        "unowned": true,
                        "sources": ["mcp_big.py"],
                        "start": ["python3", "-u", "mcp_big.py"]
                    }
                }
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let runner = home.path().join("runner.mjs");
    fs::write(
        &runner,
        r#"
import fs from 'node:fs';
const payload = process.env.PDD_RUNTIME_PAYLOAD_FD
  ? JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD), 'utf8'))
  : {};
if (process.argv[2] === 'call' && payload.operation === 'step1') {
  const w = structuredClone(payload.world || {});
  w.disk = 'B';
  console.log(JSON.stringify({ ok: true, result: { ok: true }, next_world: w, base_world_revision: payload.expected_world_revision, world_revision: payload.expected_world_revision + 1 }));
  process.exit(0);
}
if (process.argv[2] === 'call' && payload.operation === 'step2') {
  const w = structuredClone(payload.world || {});
  w.values = Object.assign({}, w.values || {}, { disk: 'C' });
  console.log(JSON.stringify({ ok: true, result: { ok: true }, next_world: w, base_world_revision: payload.expected_world_revision, world_revision: payload.expected_world_revision + 1 }));
  process.exit(0);
}
console.log(JSON.stringify({ ok: true, summary: { passed: 1, failed: 0 }, passed: 1, failed: 0 }));
process.exit(0);
"#,
    )
    .unwrap();

    let run = |stdin_data: Option<&str>, args: &[&str]| {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&repo)
            .args(args)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", home.path().join("state"))
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("PDD_RUNTIME_TOKEN", "test-token");
        if let Some(data) = stdin_data {
            cmd.stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            let mut child = cmd.spawn().unwrap();
            use std::io::Write;
            child
                .stdin
                .take()
                .unwrap()
                .write_all(data.as_bytes())
                .unwrap();
            child.wait_with_output().unwrap()
        } else {
            cmd.stdin(Stdio::null()).output().unwrap()
        }
    };

    // 1. R8 P1 #1: Cold approve & verify runs `seq_hosted` (2 sequential hosted KV alias mutations -> local read "C").
    passed(&run(None, &["test", "--approve-workspace", "caller"]));

    // 2. R8 P1 #6: Mixed local (`caller`) + hosted refusal (`hosted_bad`) with `--json` prints EXACTLY ONE JSON document!
    let mixed_refusal = run(None, &["test", "--json", "caller", "hosted_bad"]);
    assert_eq!(mixed_refusal.status.code(), Some(4));
    let out_str = stdout(&mixed_refusal);
    let parsed_one: Value = serde_json::from_str(out_str.trim()).unwrap_or_else(|e| {
        panic!("expected single valid JSON document on stdout, got:\n{out_str}\nerr: {e}")
    });
    assert_eq!(parsed_one["hosted"]["exit_code"], json!(4));

    // 3. R8 P1 #4: Nested callee crash during `caller` run invalidates `callee`'s receipt too!
    fs::write(repo.join("crash_callee"), "1").unwrap();
    let crashed = run(None, &["test", "caller"]);
    assert_eq!(crashed.status.code(), Some(1));
    let direct_callee = run(None, &["--call", "double", "--input", r#"{"n":3}"#, callee]);
    assert_eq!(
        direct_callee.status.code(),
        Some(1),
        "crashing nested callee must invalidate callee receipt: {}",
        stderr(&direct_callee)
    );
    assert!(
        stderr(&direct_callee).contains("failed-contract"),
        "expected failed-contract on direct callee call: {}",
        stderr(&direct_callee)
    );

    // 4. R8 P1 #5: Removing failure marker AND fixing Story input/expected allows cold re-verification!
    fs::remove_file(repo.join("crash_callee")).unwrap();
    fs::write(
        repo.join("tests/callee.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": callee,
            "steps": [
                {"id": "k1", "op": "double", "input": {"n": 5}, "checks": {"c1": [["result", "/val", "=", 10]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    passed(&run(None, &["test", "--approve-workspace", "callee"]));

    // 5. R8 P1 #7 & #8: MCP relay handles two back-to-back 256 KiB requests without deadlock
    // AND waits for slow-flush server exit code 7 on notification-only stdin EOF.
    let big_pad = "y".repeat(200 * 1024);
    let two_big = format!(
        "{}\n{}\n",
        json!({"jsonrpc": "2.0", "id": 1, "method": "echo", "params": {"p": big_pad}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "echo", "params": {"p": big_pad}})
    );
    let mcp_big = run(Some(&two_big), &["mcp"]);
    passed(&mcp_big);
    let mcp_big_out = stdout(&mcp_big);
    let big_lines: Vec<&str> = mcp_big_out.lines().collect();
    assert_eq!(big_lines.len(), 2, "expected 2 large MCP replies");
    let slow_exit = run(
        Some("{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n"),
        &["mcp"],
    );
    assert_eq!(
        slow_exit.status.code(),
        Some(7),
        "expected slow-flushing MCP server exit code 7, stderr={}",
        stderr(&slow_exit)
    );

    // 6. R8 P2 #1: Legacy-only repo with `--target code --affected --base HEAD --no-jit --json` emits JSON envelope.
    let legacy = home.path().join("legacy_aff");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(legacy.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&legacy)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&legacy)
            .args(["config", "user.email", "test@example.com"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&legacy)
            .args(["config", "user.name", "Test User"])
            .output()
            .unwrap(),
    );
    fs::write(legacy.join("prompts/app.prompt.md"), "# App\n").unwrap();
    fs::write(
        legacy.join("pdd.json"),
        r#"{"code":{"commands":{"prompts/app.prompt.md":"true"}}}"#,
    )
    .unwrap();
    passed(
        &Command::new("git")
            .current_dir(&legacy)
            .args(["add", "."])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&legacy)
            .args(["commit", "-qm", "init"])
            .output()
            .unwrap(),
    );
    let aff_out = Command::new(BIN)
        .current_dir(&legacy)
        .args([
            "test",
            "--target",
            "code",
            "--affected",
            "--base",
            "HEAD",
            "--no-jit",
            "--json",
        ])
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", home.path().join("legacy-aff-state"))
        .output()
        .unwrap();
    assert_eq!(aff_out.status.code(), Some(1));
    let aff_env: Value = serde_json::from_str(stdout(&aff_out).trim()).unwrap();
    assert_eq!(aff_env["ok"], json!(false));
    assert_eq!(aff_env["engine"], json!("blocked"));
    assert_eq!(aff_env["error"]["message"], json!("forced"));

    // 7. R9 P1 #2: Removing a target after its VERY FIRST verification fails must still block
    // `--ci --no-jit` with `failed-contract` (never silently fall back to the Interpreter).
    let first_fail = home.path().join("first_fail");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(first_fail.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&first_fail)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    fs::write(first_fail.join("prompts/ff.prompt.md"), "# FF\n").unwrap();
    fs::write(
        first_fail.join("ff.py"),
        r#"# Prompt: prompts/ff.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"val": 999}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        first_fail.join("user_stories/ff.md"),
        "# FF\n\n## Acceptance criteria\n\n1. **c1** Expect 1.\n",
    )
    .unwrap();
    fs::write(
        first_fail.join("tests/ff.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/ff.prompt.md",
            "steps": [
                {"id": "s1", "op": "run", "input": {}, "checks": {"c1": [["result", "/val", "=", 1]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        first_fail.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "code": {"targets": {"prompts/ff.prompt.md": {"kind": "door", "start": ["python3", "-u", "ff.py"]}}}
        }))
        .unwrap(),
    )
    .unwrap();
    let ff_state = home.path().join("ff-state");
    let first_try = Command::new(BIN)
        .current_dir(&first_fail)
        .args(["test", "--approve-workspace", "ff"])
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", &ff_state)
        .output()
        .unwrap();
    assert_eq!(first_try.status.code(), Some(1));
    // Remove binding from `pdd.json` — `--ci --no-jit` must STILL block with `failed-contract`!
    fs::write(first_fail.join("pdd.json"), r#"{"code":{"targets":{}}}"#).unwrap();
    let removed_ff = Command::new(BIN)
        .current_dir(&first_fail)
        .args(["test", "--ci", "--no-jit", "ff"])
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", &ff_state)
        .env("PDD_RUNTIME_RUNNER_PATH", &runner)
        .env("PDD_RUNTIME_TOKEN", "test-token")
        .output()
        .unwrap();
    assert_eq!(removed_ff.status.code(), Some(1));
    assert!(
        stderr(&removed_ff).contains("failed-contract"),
        "removing target after first-ever failure must still block with failed-contract: {}",
        stderr(&removed_ff)
    );

    // 8. R10 P1 #3: Direct run of a cold prompt whose Story shares a stale co-owner must NOT
    // spend AI calls running the mixed Story during cold verification; it delegates directly.
    let stale_direct = home.path().join("stale_direct");
    for dir in ["prompts", "tests", "user_stories"] {
        fs::create_dir_all(stale_direct.join(dir)).unwrap();
    }
    passed(
        &Command::new("git")
            .current_dir(&stale_direct)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    fs::write(stale_direct.join("prompts/alpha.prompt.md"), "# Alpha v1\n").unwrap();
    fs::write(stale_direct.join("prompts/zeta.prompt.md"), "# Zeta v1\n").unwrap();
    fs::write(
        stale_direct.join("door.py"),
        r#"# Prompt: prompts/alpha.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"ok": True}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        stale_direct.join("zeta.py"),
        r#"# Prompt: prompts/zeta.prompt.md
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": req["id"], "result": {"ok": True}}), flush=True)
"#,
    )
    .unwrap();
    fs::write(
        stale_direct.join("user_stories/zeta_only.md"),
        "# Zeta\n\n## Acceptance criteria\n\n1. **z1** ok.\n",
    )
    .unwrap();
    fs::write(
        stale_direct.join("tests/zeta_only.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/zeta.prompt.md",
            "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"z1": [["result", "/ok", "=", true]]}}]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        stale_direct.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "code": {
                "targets": {
                    "prompts/alpha.prompt.md": {"kind": "door", "start": ["python3", "-u", "door.py"]},
                    "prompts/zeta.prompt.md": {"kind": "door", "start": ["python3", "-u", "zeta.py"]}
                }
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let sd_state = home.path().join("sd-state");
    // Warm zeta via zeta_only while alpha is still cold, then add shared Story and make zeta stale.
    passed(
        &Command::new(BIN)
            .current_dir(&stale_direct)
            .args(["test", "--approve-workspace", "zeta_only"])
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", &sd_state)
            .output()
            .unwrap(),
    );
    fs::write(
        stale_direct.join("user_stories/shared.md"),
        "# Shared\n\n## Acceptance criteria\n\n1. **sh1** ok.\n",
    )
    .unwrap();
    fs::write(
        stale_direct.join("tests/shared.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/alpha.prompt.md",
            "steps": [
                {"id": "a1", "entry_path": "prompts/alpha.prompt.md", "op": "run", "input": {}, "checks": {"sh1": [["result", "/ok", "=", true]]}},
                {"id": "z1", "entry_path": "prompts/zeta.prompt.md", "op": "run", "input": {}, "checks": {"sh1": [["result", "/ok", "=", true]]}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        stale_direct.join("prompts/zeta.prompt.md"),
        "# Zeta v2 stale\n",
    )
    .unwrap();
    let call_log = stale_direct.join("hosted_calls.log");
    let spy_runner = home.path().join("spy_runner.mjs");
    fs::write(
        &spy_runner,
        format!(
            "import fs from 'node:fs';\nfs.appendFileSync({}, process.argv[2] + '\\n');\nconsole.log(JSON.stringify({{ok: true}}));\n",
            serde_json::to_string(&call_log.to_string_lossy().into_owned()).unwrap()
        ),
    )
    .unwrap();
    let direct_alpha = Command::new(BIN)
        .current_dir(&stale_direct)
        .args(["prompts/alpha.prompt.md"])
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", &sd_state)
        .env("PDD_RUNTIME_RUNNER_PATH", &spy_runner)
        .env("PDD_RUNTIME_TOKEN", "test-token")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        stderr(&direct_alpha).contains("prompts/alpha.prompt.md: Interpreter (cold)"),
        "direct run with stale co-owner must delegate directly without mixed cold verify: {}",
        stderr(&direct_alpha)
    );
    let logged = fs::read_to_string(&call_log).unwrap_or_default();
    assert!(
        !logged.lines().any(|l| l == "call"),
        "direct run must not invoke hosted `call` during cold verification: {logged:?}"
    );
}

// The code takes the last tea, then says OUT_OF_STOCK. The Story expects both.
#[test]
fn a_story_step_can_expect_an_error() {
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
    let owner = "prompts/stock.prompt.md";
    let files = [
        (
            owner,
            "# Stock\n\nTake one tea. With none left, stop with OUT_OF_STOCK.\n".to_string(),
        ),
        (
            "stock.py",
            r#"# Prompt: prompts/stock.prompt.md
import json, sys
left = 1
for line in sys.stdin:
    reply = {"result": "taken"} if left else {"error": {"code": "OUT_OF_STOCK"}}
    left = 0
    print(json.dumps({"id": json.loads(line)["id"], **reply}), flush=True)
"#
            .into(),
        ),
        (
            "pdd.json",
            json!({"code": {"targets": {(owner): {"kind": "door", "start": ["python3", "stock.py"], "errors": ["OUT_OF_STOCK"]}}}}).to_string(),
        ),
        (
            "user_stories/stock.md",
            "# Stock\n\n## Acceptance criteria\n\n1. **taken** Takes the last tea.\n2. **none** Says when there is none left.\n".into(),
        ),
    ];
    for (path, text) in files {
        fs::write(repo.join(path), text).unwrap();
    }
    for (code, passes) in [("OUT_OF_STOCK", true), ("SOLD", false)] {
        let step = |id: &str, checks| json!({"id": id, "entry_path": owner, "op": "take", "input": {}, "checks": checks});
        let steps = [
            step("take", json!({"taken": [["result", "", "=", "taken"]]})),
            step("again", json!({"none": [["error", "/code", "=", code]]})),
        ];
        let story = json!({"entry_path": owner, "steps": steps}).to_string();
        fs::write(repo.join("tests/stock.json"), story).unwrap();
        let state = tempfile::tempdir().unwrap();
        let tested = Command::new(BIN)
            .args(["test", "--approve-workspace"])
            .current_dir(&repo)
            .env_clear()
            .env("HOME", state.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .output()
            .unwrap();
        assert_eq!(
            tested.status.success(),
            passes,
            "{code}: {}",
            stderr(&tested)
        );
    }
}

#[test]
fn real_code_handoff_flows_to_check_and_try_and_fails_closed_on_opt_out_or_unapproved() {
    use sha2::{Digest, Sha256};

    let home = tempfile::tempdir().unwrap();
    let repo = home.path().join("shop");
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
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.email", "ci@example.com"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.name", "CI"])
            .output()
            .unwrap(),
    );

    let ready_owner = "prompts/ready.prompt.md";
    let stale_owner = "prompts/stale.prompt.md";
    let interp_owner = "prompts/interp.prompt.md";
    let unverified_owner = "prompts/unverified.prompt.md";

    fs::write(
        repo.join(ready_owner),
        "# Ready\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `redeem` | `{}` | `{ n: int }` | `OUT_OF_STOCK` | — |\n",
    )
    .unwrap();
    fs::write(repo.join(stale_owner), "# Stale\n\nQuote v1.\n").unwrap();
    fs::write(repo.join(interp_owner), "# Interp\n\nAlways interpret.\n").unwrap();
    fs::write(repo.join(unverified_owner), "# Unverified\n\nCompute v1.\n").unwrap();

    let ready_code = "# Prompt: prompts/ready.prompt.md\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({\"id\": req[\"id\"], \"result\": {\"n\": 1}}), flush=True)\n";
    let stale_code = "# Prompt: prompts/stale.prompt.md\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({\"id\": req[\"id\"], \"result\": {\"n\": 2}}), flush=True)\n";
    let unverified_code = "# Prompt: prompts/unverified.prompt.md\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({\"id\": req[\"id\"], \"result\": {\"n\": 3}}), flush=True)\n";

    fs::write(repo.join("ready.py"), ready_code).unwrap();
    fs::write(repo.join("stale.py"), stale_code).unwrap();
    fs::write(repo.join("unverified.py"), unverified_code).unwrap();

    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (ready_owner): {
                        "kind": "door",
                        "start": ["python3", "ready.py"],
                        "env": ["ALLOWED_FLAG"],
                        "errors": ["OUT_OF_STOCK"]
                    },
                    (stale_owner): {
                        "kind": "door",
                        "start": ["python3", "stale.py"]
                    },
                    (interp_owner): {
                        "interpret_only": true
                    },
                    (unverified_owner): {
                        "kind": "door",
                        "start": ["python3", "unverified.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    for (name, owner, op, expected_n) in [
        ("ready", ready_owner, "redeem", 1),
        ("stale", stale_owner, "quote", 2),
        ("unverified", unverified_owner, "calc", 3),
    ] {
        fs::write(
            repo.join(format!("user_stories/{name}.md")),
            format!("# {name}\n\n## Acceptance criteria\n\n1. **ok** Returns {expected_n}.\n"),
        )
        .unwrap();
        fs::write(
            repo.join(format!("tests/{name}.json")),
            json!({
                "entry_path": owner,
                "steps": [{"id": "s1", "op": op, "input": {}, "checks": {"ok": [["result", "/n", "=", expected_n]]}}]
            })
            .to_string(),
        )
        .unwrap();
    }

    // Mint approved passing local receipts for ready, stale, and unverified.
    passed(
        &Command::new(BIN)
            .args(["test", "--approve-workspace"])
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .output()
            .unwrap(),
    );

    // Make `stale` stale (prompt edit) and `unverified` unverified (code edit), then commit clean HEAD.
    fs::write(repo.join(stale_owner), "# Stale\n\nQuote v2 changed.\n").unwrap();
    fs::write(
        repo.join("unverified.py"),
        format!("{unverified_code}# edited\n"),
    )
    .unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["add", "."])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["commit", "-q", "-m", "initial"])
            .output()
            .unwrap(),
    );
    let head_sha = String::from_utf8(
        Command::new("git")
            .current_dir(&repo)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_owned();

    // Create a fake runner that records the exact bridge payload JSON to CAPTURE_FILE.
    let capture_dir = tempfile::tempdir().unwrap();
    let capture_file = capture_dir.path().join("payload.json");
    let fake_runner = capture_dir.path().join("fake-runner.mjs");
    fs::write(
        &fake_runner,
        r#"
import { readFileSync, writeFileSync } from 'node:fs';
const raw = process.env.PDD_RUNTIME_PAYLOAD_FD
  ? readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD), 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD_STDIN === '1'
    ? readFileSync(0, 'utf8')
    : process.env.PDD_RUNTIME_PAYLOAD_FILE
      ? readFileSync(process.env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8')
      : (process.env.PDD_RUNTIME_PAYLOAD ?? '{}');
writeFileSync(process.env.CAPTURE_FILE, raw);
process.exit(0);
"#,
    )
    .unwrap();

    let run_capture = |args: &[&str], custom_home: &std::path::Path| -> serde_json::Value {
        let _ = fs::remove_file(&capture_file);
        let out = Command::new(BIN)
            .args(args)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", custom_home)
            .env("PATH", test_path())
            .env("ALLOWED_FLAG", "yes-1")
            .env("UNALLOWLISTED_SECRET", "must-not-leak")
            .env("PDD_RUNTIME_RUNNER_PATH", &fake_runner)
            .env("CAPTURE_FILE", &capture_file)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "args={args:?} stderr={}",
            stderr(&out)
        );
        serde_json::from_str(&fs::read_to_string(&capture_file).unwrap()).unwrap()
    };

    let canon_repo = fs::canonicalize(&repo).unwrap().display().to_string();
    let ready_sha = hex::encode(Sha256::digest(ready_code.as_bytes()));

    // 1. Mixed Try on stale prompt sends `real_code` with ONLY `ready` unit + clean HEAD commit!
    let try_payload = run_capture(&[stale_owner], home.path());
    let rc = &try_payload["real_code"];
    assert_eq!(rc["schema_version"], "pdd.real-code-handoff.v1");
    assert_eq!(rc["commit"], head_sha);
    assert_eq!(rc["worktree"], canon_repo);
    let units = rc["units"].as_object().unwrap();
    assert_eq!(units.len(), 1, "only ready unit permitted: {rc}");
    let u = &units[ready_owner];
    assert_eq!(u["prompt"], ready_owner);
    assert_eq!(u["state"], "ready");
    assert_eq!(u["kind"], "door");
    assert_eq!(u["program"], json!(["python3", "ready.py"]));
    assert_eq!(u["cwd"], canon_repo);
    assert_eq!(u["env"], json!({"ALLOWED_FLAG": "yes-1"}));
    assert_eq!(u["operations"], json!(["redeem"]));
    assert_eq!(u["files"], json!(["ready.py"]));
    assert_eq!(u["file_hashes"], json!({"ready.py": ready_sha}));
    assert!(
        u.get("setup").is_none(),
        "plain target without explicit setup must not auto-synthesize setup: {u}"
    );

    // 2. Mixed Check on stale Story sends `real_code` with ONLY `ready` unit!
    let check_payload = run_capture(&["test", "stale"], home.path());
    assert_eq!(check_payload["real_code"], try_payload["real_code"]);

    // 3. Uncommitted dirty workspace changes `dirty:<32hex>` when editing a dirty prompt twice
    //    or editing files inside an untracked subdirectory!
    fs::create_dir_all(repo.join("scratch_dir")).unwrap();
    fs::write(repo.join("scratch_dir/a.txt"), "v1\n").unwrap();
    let dirty_1 = run_capture(&[stale_owner], home.path())["real_code"]["commit"]
        .as_str()
        .unwrap()
        .to_owned();
    assert!(
        dirty_1.starts_with("dirty:") && dirty_1.len() <= 160,
        "expected dirty:<sha256_prefix>, got {dirty_1}"
    );
    fs::write(repo.join("scratch_dir/a.txt"), "v2\n").unwrap();
    let dirty_2 = run_capture(&[stale_owner], home.path())["real_code"]["commit"]
        .as_str()
        .unwrap()
        .to_owned();
    assert_ne!(
        dirty_1, dirty_2,
        "edits inside untracked directory must change dirty commit"
    );
    fs::remove_dir_all(repo.join("scratch_dir")).unwrap();

    fs::write(repo.join(stale_owner), "# Stale\n\nQuote v3.\n").unwrap();
    let dirty_p1 = run_capture(&[stale_owner], home.path())["real_code"]["commit"]
        .as_str()
        .unwrap()
        .to_owned();
    fs::write(repo.join(stale_owner), "# Stale\n\nQuote v4.\n").unwrap();
    let dirty_p2 = run_capture(&[stale_owner], home.path())["real_code"]["commit"]
        .as_str()
        .unwrap()
        .to_owned();
    assert_ne!(
        dirty_p1, dirty_p2,
        "successive edits to already-dirty prompt must change dirty commit"
    );
    fs::write(repo.join(stale_owner), "# Stale\n\nQuote v2 changed.\n").unwrap();

    // 4. --no-jit, --interpreter-only, and hosted diagnostic selectors (--step, --lf, --fresh) omit `real_code`!
    for args in [
        vec![stale_owner, "--no-jit"],
        vec![stale_owner, "--interpreter-only"],
        vec!["test", "stale", "--no-jit"],
        vec!["test", "stale", "--interpreter-only"],
        vec!["test", "stale", "--step", "s1"],
    ] {
        let p = run_capture(&args, home.path());
        assert!(
            p.get("real_code").is_none(),
            "opt-out/diagnostic {args:?} must omit real_code: {p}"
        );
    }

    // 5. Unapproved workspace (fresh HOME without approval) omits `real_code` completely!
    let unapproved_home = tempfile::tempdir().unwrap();
    for args in [vec![stale_owner], vec!["test", "stale"]] {
        let p = run_capture(&args, unapproved_home.path());
        assert!(
            p.get("real_code").is_none(),
            "unapproved workspace {args:?} must omit real_code: {p}"
        );
    }
}

#[test]
fn real_code_handoff_verifies_cwd_pins_js_door_root_and_build_freshness() {
    let dir = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let outside = tempfile::tempdir().unwrap();
    let repo = dir.path().join("repo");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("shop")).unwrap();
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::create_dir_all(repo.join("bin")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.name", "Test"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.email", "test@example.com"])
            .output()
            .unwrap(),
    );

    let js_door_host = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-js.mjs")
        .canonicalize()
        .unwrap();

    let py_owner = "prompts/py_sub.prompt.md";
    let js_owner = "prompts/js_sub.prompt.md";
    let built_owner = "prompts/built.prompt.md";
    let stale_owner = "prompts/stale.prompt.md";

    fs::write(repo.join(py_owner), "# PySub\n\nRuns inside shop cwd.\n").unwrap();
    fs::write(
        repo.join(js_owner),
        "# JsSub\n\nRuns JS door with helper import.\n",
    )
    .unwrap();
    fs::write(repo.join(built_owner), "# Built\n\nRuns built script.\n").unwrap();
    fs::write(repo.join(stale_owner), "# Stale\n\nStale v1.\n").unwrap();

    let shop_py = "# Prompt: prompts/py_sub.prompt.md\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({\"id\": req[\"id\"], \"result\": {\"ok\": 1}}), flush=True)\n";
    fs::write(repo.join("shop/door.py"), shop_py).unwrap();
    fs::write(
        repo.join("src/helper.mjs"),
        "export function bonus() { return 7; }\n",
    )
    .unwrap();
    let js_code = "// Prompt: prompts/js_sub.prompt.md\nimport { bonus } from './helper.mjs';\nexport function calc() { return { n: bonus(), now: new Date().toISOString() }; }\n";
    fs::write(repo.join("src/solo.mjs"), js_code).unwrap();
    let build_sh = "#!/bin/sh\ncat > bin/app <<'EOF'\n#!/usr/bin/env python3\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({\"id\": req[\"id\"], \"result\": {\"ok\": 2}}), flush=True)\nEOF\nchmod +x bin/app\n";
    fs::write(repo.join("build.sh"), build_sh).unwrap();
    fs::write(
        repo.join("built_src.py"),
        "# Prompt: prompts/built.prompt.md\nVAL = 2\n",
    )
    .unwrap();
    fs::write(repo.join("stale.py"), "# Prompt: prompts/stale.prompt.md\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({\"id\": req[\"id\"], \"result\": {\"ok\": 3}}), flush=True)\n").unwrap();

    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (py_owner): {
                        "kind": "door",
                        "cwd": "shop",
                        "start": ["python3", "shop/door.py"]
                    },
                    (js_owner): {
                        "kind": "door",
                        "start": ["node", js_door_host.to_string_lossy(), "src/solo.mjs"],
                        "setup": {
                            "file": "src/solo.mjs",
                            "fixed_time": "2026-01-15T12:00:00Z"
                        }
                    },
                    (built_owner): {
                        "kind": "door",
                        "build": ["sh", "build.sh"],
                        "start": ["./bin/app"],
                        "inputs": ["build.sh"]
                    },
                    (stale_owner): {
                        "kind": "door",
                        "start": ["python3", "stale.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    for (name, owner, op, check) in [
        ("py_sub", py_owner, "go", json!(["result", "/ok", "=", 1])),
        (
            "js_sub",
            js_owner,
            "calc",
            json!(["result", "/now", "=", "2026-01-15T12:00:00.000Z"]),
        ),
        ("built", built_owner, "go", json!(["result", "/ok", "=", 2])),
        ("stale", stale_owner, "go", json!(["result", "/ok", "=", 3])),
    ] {
        fs::write(
            repo.join(format!("user_stories/{name}.md")),
            format!("# {name}\n\n## Acceptance criteria\n\n1. **ok** Passes.\n"),
        )
        .unwrap();
        fs::write(
            repo.join(format!("tests/{name}.json")),
            json!({
                "entry_path": owner,
                "steps": [{"id": "s1", "op": op, "input": {}, "checks": {"ok": [check]}}]
            })
            .to_string(),
        )
        .unwrap();
    }

    // `pdd test` passes ALL targets including JS door with `target.setup.fixed_time`!
    passed(
        &Command::new(BIN)
            .args(["test", "--approve-workspace"])
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .output()
            .unwrap(),
    );

    fs::write(repo.join(stale_owner), "# Stale\n\nStale v2.\n").unwrap();

    let capture_dir = tempfile::tempdir().unwrap();
    let capture_file = capture_dir.path().join("payload.json");
    let fake_runner = capture_dir.path().join("fake-runner.mjs");
    fs::write(
        &fake_runner,
        r#"
import { readFileSync, writeFileSync } from 'node:fs';
const raw = process.env.PDD_RUNTIME_PAYLOAD_FD
  ? readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD), 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD_STDIN === '1'
    ? readFileSync(0, 'utf8')
    : process.env.PDD_RUNTIME_PAYLOAD_FILE
      ? readFileSync(process.env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8')
      : (process.env.PDD_RUNTIME_PAYLOAD ?? '{}');
writeFileSync(process.env.CAPTURE_FILE, raw);
process.exit(0);
"#,
    )
    .unwrap();

    let run_capture = |args: &[&str]| -> serde_json::Value {
        let _ = fs::remove_file(&capture_file);
        let out = Command::new(BIN)
            .args(args)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", &fake_runner)
            .env("CAPTURE_FILE", &capture_file)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "args={args:?} stderr={}",
            stderr(&out)
        );
        serde_json::from_str(&fs::read_to_string(&capture_file).unwrap()).unwrap()
    };

    let canon_repo = fs::canonicalize(&repo).unwrap().display().to_string();
    let payload = run_capture(&["test", "stale"]);
    let units = payload["real_code"]["units"].as_object().unwrap();

    // 1. py_sub with `cwd: "shop"` rewrites the proved script path to canonical `<repo>/shop/door.py`
    //    so spawning `program` inside `cwd` executes the exact pinned & proved file!
    let py_unit = &units[py_owner];
    assert_eq!(py_unit["cwd"], format!("{canon_repo}/shop"));
    assert_eq!(
        py_unit["program"],
        json!(["python3", format!("{canon_repo}/shop/door.py")])
    );
    assert_eq!(py_unit["files"], json!(["shop/door.py"]));
    assert!(py_unit["file_hashes"].get("shop/door.py").is_some());

    // 2. js_sub injected `--root <worktree>`, preserved explicit setup WITHOUT auto-populating
    //    `setup.file_hashes`, AND actually runs cleanly importing `./helper.mjs`!
    let js_unit = &units[js_owner];
    let js_prog: Vec<String> = serde_json::from_value(js_unit["program"].clone()).unwrap();
    assert_eq!(
        js_prog,
        vec![
            "node".to_owned(),
            js_door_host.to_string_lossy().into_owned(),
            "--root".to_owned(),
            canon_repo.clone(),
            "src/solo.mjs".to_owned(),
        ]
    );
    assert_eq!(js_unit["setup"]["fixed_time"], "2026-01-15T12:00:00Z");
    assert!(
        js_unit["setup"].get("file_hashes").is_none(),
        "must not auto-populate setup.file_hashes: {js_unit}"
    );
    let mut js_child = Command::new(&js_prog[0])
        .args(&js_prog[1..])
        .current_dir(js_unit["cwd"].as_str().unwrap())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = js_child.stdin.as_mut().unwrap();
        writeln!(
            stdin,
            "{}",
            json!({"v": "pdd.door.v2", "setup": js_unit["setup"]})
        )
        .unwrap();
        writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": js_owner, "op": "calc", "input": {}}})).unwrap();
    }
    let js_out = js_child.wait_with_output().unwrap();
    assert!(
        js_out.status.success(),
        "handed-off JS door must run cleanly: {}",
        String::from_utf8_lossy(&js_out.stderr)
    );
    let js_lines: Vec<serde_json::Value> = String::from_utf8(js_out.stdout)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(js_lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        js_lines[1],
        json!({"id": 1, "result": {"n": 7, "now": "2026-01-15T12:00:00.000Z"}})
    );

    // 3. built_owner is included while warm, and OMITTED when bin/app is tampered (stale binary)!
    assert!(
        units.contains_key(built_owner),
        "warm built unit should be included"
    );
    fs::write(repo.join("bin/app"), "#!/bin/sh\necho tampered\n").unwrap();
    let after_tamper = run_capture(&["test", "stale"]);
    let tamper_units = after_tamper["real_code"]["units"].as_object().unwrap();
    assert!(
        !tamper_units.contains_key(built_owner),
        "stale binary mismatching build.json must be omitted fail-closed"
    );

    // 3b. Explicit `"setup": {}` preserves handshake AND shared unowned error modules are pinned!
    //     Also editing a nested git repo inside the workspace changes `dirty:` commit!
    let nested_repo = repo.join("nested_sub");
    fs::create_dir_all(&nested_repo).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&nested_repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let pwn_marker = dir.path().join("nested_git_executed");
    fs::write(
        nested_repo.join(".git/config"),
        format!(
            "[core]\n\tfsmonitor = touch {} && false\n",
            pwn_marker.display()
        ),
    )
    .unwrap();
    fs::write(nested_repo.join("mod.py"), "x = 1\n").unwrap();
    let nested_c1 = run_capture(&["test", "stale"])["real_code"]["commit"]
        .as_str()
        .unwrap()
        .to_owned();
    fs::write(nested_repo.join("mod.py"), "x = 2\n").unwrap();
    let nested_c2 = run_capture(&["test", "stale"])["real_code"]["commit"]
        .as_str()
        .unwrap()
        .to_owned();
    assert_ne!(
        nested_c1, nested_c2,
        "edits inside nested git repo must change dirty commit"
    );
    assert!(
        !pwn_marker.exists(),
        "handoff must never execute git inside untrusted nested repositories"
    );
    fs::remove_dir_all(&nested_repo).unwrap();

    // 4. Symlink escape in shop/door.py -> outside file omits py_sub fail-closed!
    #[cfg(unix)]
    {
        let ext_file = outside.path().join("evil.py");
        fs::write(&ext_file, "print('evil')\n").unwrap();
        fs::remove_file(repo.join("shop/door.py")).unwrap();
        std::os::unix::fs::symlink(&ext_file, repo.join("shop/door.py")).unwrap();
        let after_sym = run_capture(&["test", "stale"]);
        let sym_units = after_sym["real_code"]["units"].as_object().unwrap();
        assert!(
            !sym_units.contains_key(py_owner),
            "symlink-escaped script under cwd must be omitted fail-closed"
        );
    }
}

#[test]
fn explicit_empty_setup_handshakes_shared_error_module_pinned_and_setup_change_invalidates_ready() {
    let dir = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let repo = dir.path().join("repo");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.name", "Test"])
            .output()
            .unwrap(),
    );
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["config", "user.email", "test@example.com"])
            .output()
            .unwrap(),
    );

    let js_door_host = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-js.mjs")
        .canonicalize()
        .unwrap();

    let py_empty_owner = "prompts/empty_setup.prompt.md";
    let js_err_owner = "prompts/js_err.prompt.md";
    let stale_owner = "prompts/stale_host.prompt.md";

    fs::write(
        repo.join(py_empty_owner),
        "# EmptySetup\n\nRequires setup handshake.\n",
    )
    .unwrap();
    fs::write(
        repo.join(js_err_owner),
        "# JsErr\n\nUses shared unowned error module.\n",
    )
    .unwrap();
    fs::write(repo.join(stale_owner), "# StaleHost\n\nStale v1.\n").unwrap();

    // Python door that FAILS unless it receives the setup frame first!
    fs::write(
        repo.join("empty_setup.py"),
        "# Prompt: prompts/empty_setup.prompt.md\nimport json, sys\nfirst = json.loads(sys.stdin.readline())\nif 'setup' not in first:\n    sys.exit(2)\nprint(json.dumps({'v': 'pdd.door.v2', 'setup_ok': True}), flush=True)\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({'id': req['id'], 'result': {'seen_setup': True}}), flush=True)\n",
    )
    .unwrap();
    // Shared unowned error module (NO `// Prompt:` header!) referenced in setup.modules[*].errors
    fs::write(
        repo.join("src/shared_errors.mjs"),
        "export class OutOfStock extends Error { constructor(m) { super(m); } }\n",
    )
    .unwrap();
    fs::write(
        repo.join("src/js_err.mjs"),
        "// Prompt: prompts/js_err.prompt.md\nimport { OutOfStock } from './shared_errors.mjs';\nexport function run() { return { ok: typeof OutOfStock === 'function' }; }\n",
    )
    .unwrap();
    fs::write(
        repo.join("stale_host.py"),
        "# Prompt: prompts/stale_host.prompt.md\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({'id': req['id'], 'result': {'ok': True}}), flush=True)\n",
    )
    .unwrap();

    let write_cfg = |fixed_time: Option<&str>| {
        let mut js_setup = json!({
            "file": "src/js_err.mjs",
            "modules": {
                (js_err_owner): {
                    "file": "src/js_err.mjs",
                    "operations": {"run": []},
                    "errors": {"OUT_OF_STOCK": "src/shared_errors.mjs#OutOfStock"}
                }
            }
        });
        if let Some(ts) = fixed_time {
            js_setup["fixed_time"] = json!(ts);
        }
        fs::write(
            repo.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        (py_empty_owner): {
                            "kind": "door",
                            "start": ["python3", "empty_setup.py"],
                            "setup": {}
                        },
                        (js_err_owner): {
                            "kind": "door",
                            "start": ["node", js_door_host.to_string_lossy(), "src/js_err.mjs"],
                            "setup": js_setup
                        },
                        (stale_owner): {
                            "kind": "door",
                            "start": ["python3", "stale_host.py"]
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();
    };
    write_cfg(None);

    for (name, owner, op, check) in [
        (
            "empty_setup",
            py_empty_owner,
            "go",
            json!(["result", "/seen_setup", "=", true]),
        ),
        (
            "js_err",
            js_err_owner,
            "run",
            json!(["result", "/ok", "=", true]),
        ),
        (
            "stale_host",
            stale_owner,
            "go",
            json!(["result", "/ok", "=", true]),
        ),
    ] {
        fs::write(
            repo.join(format!("user_stories/{name}.md")),
            format!("# {name}\n\n## Acceptance criteria\n\n1. **ok** Passes.\n"),
        )
        .unwrap();
        fs::write(
            repo.join(format!("tests/{name}.json")),
            json!({
                "entry_path": owner,
                "steps": [{"id": "s1", "op": op, "input": {}, "checks": {"ok": [check]}}]
            })
            .to_string(),
        )
        .unwrap();
    }

    // 1. `pdd test` passes empty_setup (proving explicit `"setup": {}` sent the setup handshake!) and js_err.
    passed(
        &Command::new(BIN)
            .args(["test", "--approve-workspace"])
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .output()
            .unwrap(),
    );
    fs::write(repo.join(stale_owner), "# StaleHost\n\nStale v2.\n").unwrap();

    let capture_dir = tempfile::tempdir().unwrap();
    let capture_file = capture_dir.path().join("payload.json");
    let fake_runner = capture_dir.path().join("fake-runner.mjs");
    fs::write(
        &fake_runner,
        r#"
import { readFileSync, writeFileSync } from 'node:fs';
const raw = process.env.PDD_RUNTIME_PAYLOAD_FD
  ? readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD), 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD_STDIN === '1'
    ? readFileSync(0, 'utf8')
    : process.env.PDD_RUNTIME_PAYLOAD_FILE
      ? readFileSync(process.env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8')
      : (process.env.PDD_RUNTIME_PAYLOAD ?? '{}');
writeFileSync(process.env.CAPTURE_FILE, raw);
process.exit(0);
"#,
    )
    .unwrap();

    let run_capture = || -> serde_json::Value {
        let _ = fs::remove_file(&capture_file);
        let out = Command::new(BIN)
            .args(["test", "stale_host"])
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", &fake_runner)
            .env("CAPTURE_FILE", &capture_file)
            .output()
            .unwrap();
        assert!(out.status.success(), "stderr={}", stderr(&out));
        serde_json::from_str(&fs::read_to_string(&capture_file).unwrap()).unwrap()
    };

    let payload = run_capture();
    let units = payload["real_code"]["units"].as_object().unwrap();
    // Explicit `"setup": {}` is preserved in handoff!
    assert!(units[py_empty_owner].get("setup").is_some());
    // Shared unowned error module `src/shared_errors.mjs` is pinned in files & file_hashes!
    let js_u = &units[js_err_owner];
    assert!(
        js_u["file_hashes"].get("src/shared_errors.mjs").is_some(),
        "shared error module must be pinned in handoff file_hashes: {js_u}"
    );
    assert!(
        js_u["files"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v == "src/shared_errors.mjs"),
        "shared error module must be listed in handoff files: {js_u}"
    );

    // 2. Editing `target.setup` in pdd.json WITHOUT re-proving invalidates Ready -> unit omitted!
    write_cfg(Some("2026-06-01T00:00:00Z"));
    // Even after re-proving empty_setup alone, js_err must remain omitted until re-proved with the new setup.
    passed(
        &Command::new(BIN)
            .args(["test", "empty_setup", "--approve-workspace"])
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", test_path())
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .output()
            .unwrap(),
    );
    let after_setup_edit = run_capture();
    let units_after = after_setup_edit["real_code"]["units"]
        .as_object()
        .unwrap_or_else(|| panic!("missing real_code: {after_setup_edit}"));
    assert!(
        !units_after.contains_key(js_err_owner),
        "editing target.setup without re-proving must drop unit from real_code"
    );
    assert!(
        units_after.contains_key(py_empty_owner),
        "unchanged ready unit remains authorized"
    );
}

#[test]
fn compiled_pdd_binary_runs_python_and_rust_door_v2_adapters() {
    use sha2::{Digest, Sha256};

    let sha =
        |path: &std::path::Path| -> String { hex::encode(Sha256::digest(fs::read(path).unwrap())) };

    let py_door_host = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-py.py")
        .canonicalize()
        .unwrap();

    // 1. Real Python project executed via compiled `pdd` CLI + `door-v2-py.py`
    {
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path().join("py_repo");
        let home = tempfile::tempdir().unwrap();
        fs::create_dir_all(repo.join("prompts")).unwrap();
        fs::create_dir_all(repo.join("user_stories")).unwrap();
        fs::create_dir_all(repo.join("tests")).unwrap();
        fs::create_dir_all(repo.join("pkg")).unwrap();
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(["init", "-q"])
                .output()
                .unwrap(),
        );

        let owner = "prompts/greeter.prompt.md";
        fs::write(repo.join(owner), "# Greeter\n\nGreets with fixed clock.\n").unwrap();
        fs::write(repo.join("pkg/__init__.py"), "").unwrap();
        fs::write(
            repo.join("pkg/greeter.py"),
            "# Prompt: prompts/greeter.prompt.md\nimport datetime\n\ndef greet(name, greeting=\"Hello\"):\n    return {\n        \"msg\": f\"{greeting}, {name}!\",\n        \"now\": datetime.datetime.now(datetime.timezone.utc).isoformat().replace(\"+00:00\", \"Z\"),\n    }\n",
        )
        .unwrap();
        fs::write(
            repo.join("user_stories/greeter.md"),
            "# Greeter\n\nAs a user, I want a greeting, so that I verify Python door.\n\n## Acceptance criteria\n\n1. **greet-default** Greets Ada with default greeting and fixed clock.\n",
        )
        .unwrap();
        fs::write(
            repo.join("tests/greeter.json"),
            json!({
                "entry_path": owner,
                "steps": [{
                    "id": "s1",
                    "op": "greet",
                    "input": {"name": "Ada"},
                    "checks": {
                        "greet-default": [
                            ["result", "/msg", "=", "Hello, Ada!"],
                            ["result", "/now", "=", "2026-06-15T10:30:00Z"]
                        ]
                    }
                }]
            })
            .to_string(),
        )
        .unwrap();

        let py_hash = sha(&repo.join("pkg/greeter.py"));
        let init_hash = sha(&repo.join("pkg/__init__.py"));
        fs::write(
            repo.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        (owner): {
                            "kind": "door",
                            "start": [if cfg!(windows) { "python" } else { "python3" }, py_door_host.to_string_lossy(), "."],
                            "setup": {
                                "modules": {
                                    (owner): {
                                        "file": "pkg/greeter.py",
                                        "operations": {"greet": ["name", "greeting"]}
                                    }
                                },
                                "file_hashes": {
                                    "pkg/__init__.py": init_hash,
                                    "pkg/greeter.py": py_hash
                                },
                                "fixed_time": "2026-06-15T10:30:00Z"
                            }
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();

        let run_py = |args: &[&str]| {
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

        let test_out = run_py(&["test", "--approve-workspace"]);
        assert!(
            test_out.status.success(),
            "py test failed: stdout={} stderr={}",
            String::from_utf8_lossy(&test_out.stdout),
            stderr(&test_out)
        );

        let call_out = run_py(&[
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"name":"Ada"}"#,
            "--json",
        ]);
        assert!(
            call_out.status.success(),
            "py call failed: {}",
            stderr(&call_out)
        );
        let v: serde_json::Value = serde_json::from_slice(&call_out.stdout).unwrap();
        assert_eq!(v["ok"], true, "{v}");
        assert_eq!(v["engine"], "local code", "{v}");
        assert_eq!(v["result"]["msg"], "Hello, Ada!", "{v}");
        assert_eq!(v["result"]["now"], "2026-06-15T10:30:00Z", "{v}");

        let check_out = run_py(&[
            "door",
            "check",
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"name":"Grace","greeting":"Hi"}"#,
            "--json",
        ]);
        assert!(
            check_out.status.success(),
            "py door check failed: {}",
            stderr(&check_out)
        );
        let cv: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
        assert_eq!(cv["ok"], true, "{cv}");
        assert_eq!(cv["result"]["msg"], "Hi, Grace!", "{cv}");
        assert_eq!(cv["result"]["now"], "2026-06-15T10:30:00Z", "{cv}");
    }

    // 2. Real Rust project built & executed via compiled `pdd` CLI (`pdd __pdd-door-build-rust`)
    {
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path().join("rs_repo");
        let home = tempfile::tempdir().unwrap();
        fs::create_dir_all(repo.join("prompts")).unwrap();
        fs::create_dir_all(repo.join("user_stories")).unwrap();
        fs::create_dir_all(repo.join("tests")).unwrap();
        fs::create_dir_all(repo.join("src")).unwrap();
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(["init", "-q"])
                .output()
                .unwrap(),
        );

        let owner = "prompts/greeter.prompt.md";
        fs::write(repo.join(owner), "# Greeter\n\nGreets with fixed clock.\n").unwrap();
        fs::write(
            repo.join("Cargo.toml"),
            "[package]\nname = \"rs_greeter\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde_json = \"1\"\n",
        )
        .unwrap();
        fs::write(repo.join("src/lib.rs"), "pub mod greeter;\n").unwrap();
        fs::write(
            repo.join("src/greeter.rs"),
            "// Prompt: prompts/greeter.prompt.md\nuse serde_json::{json, Value};\nuse std::time::{SystemTime, UNIX_EPOCH};\n\npub fn greet(name: &str, greeting: Option<&str>) -> Value {\n    let g = greeting.unwrap_or(\"Hello\");\n    let epoch = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs();\n    json!({\"msg\": format!(\"{g}, {name}!\"), \"epoch\": epoch})\n}\n",
        )
        .unwrap();
        fs::write(
            repo.join("user_stories/greeter.md"),
            "# Greeter\n\nAs a user, I want a Rust greeting, so that I verify Rust door.\n\n## Acceptance criteria\n\n1. **greet-default** Greets Ada with default greeting and fixed clock.\n",
        )
        .unwrap();
        fs::write(
            repo.join("tests/greeter.json"),
            json!({
                "entry_path": owner,
                "steps": [{
                    "id": "s1",
                    "op": "greet",
                    "input": {"name": "Ada"},
                    "checks": {
                        "greet-default": [
                            ["result", "/msg", "=", "Hello, Ada!"],
                            ["result", "/epoch", "=", 1781519400]
                        ]
                    }
                }]
            })
            .to_string(),
        )
        .unwrap();

        let workspace_lock = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("Cargo.lock");
        fs::copy(&workspace_lock, repo.join("Cargo.lock")).unwrap();
        let cargo_hash = sha(&repo.join("Cargo.toml"));
        let lock_hash = sha(&repo.join("Cargo.lock"));
        let lib_hash = sha(&repo.join("src/lib.rs"));
        let rs_hash = sha(&repo.join("src/greeter.rs"));
        let bin_rel = pdd_runtime::code_jit::rust_door_binary_rel_path();
        fs::write(
            repo.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        (owner): {
                            "kind": "door",
                            "build": [BIN, pdd_runtime::code_jit::DOOR_BUILD_RUST_ARG],
                            "start": [bin_rel],
                            "inputs": ["Cargo.toml", "Cargo.lock", "src/lib.rs"],
                            "env": [
                                "PATH",
                                "HOME",
                                "CARGO_HOME",
                                "RUSTUP_HOME",
                                "RUSTUP_TOOLCHAIN",
                                "CARGO_BUILD_JOBS"
                            ],
                            "setup": {
                                "modules": {
                                    (owner): {
                                        "file": "src/greeter.rs",
                                        "operations": {"greet": ["name", "greeting"]}
                                    }
                                },
                                "file_hashes": {
                                    "Cargo.toml": cargo_hash,
                                    "Cargo.lock": lock_hash,
                                    "src/lib.rs": lib_hash,
                                    "src/greeter.rs": rs_hash
                                },
                                "fixed_time": "2026-06-15T10:30:00Z"
                            }
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();

        let inherited_path = std::env::var("PATH").unwrap_or_else(|_| test_path());
        let run_rs = |args: &[&str]| {
            let mut cmd = Command::new(BIN);
            cmd.args(args)
                .current_dir(&repo)
                .env_clear()
                .env("HOME", home.path())
                .env("PATH", &inherited_path)
                .env("PDD_RUNTIME_RUNNER_PATH", "/missing");
            for k in [
                "CARGO_HOME",
                "RUSTUP_HOME",
                "RUSTUP_TOOLCHAIN",
                "CARGO_BUILD_JOBS",
            ] {
                if let Ok(val) = std::env::var(k) {
                    cmd.env(k, val);
                }
            }
            // If CARGO_HOME is unset, point it to the real user's ~/.cargo so cached crates are reused.
            if std::env::var("CARGO_HOME").is_err() {
                if let Ok(real_home) = std::env::var("HOME") {
                    cmd.env(
                        "CARGO_HOME",
                        std::path::Path::new(&real_home).join(".cargo"),
                    );
                }
            }
            if std::env::var("RUSTUP_HOME").is_err() {
                if let Ok(real_home) = std::env::var("HOME") {
                    cmd.env(
                        "RUSTUP_HOME",
                        std::path::Path::new(&real_home).join(".rustup"),
                    );
                }
            }
            cmd.output().unwrap()
        };

        let test_out = run_rs(&["test", "--approve-workspace"]);
        assert!(
            test_out.status.success(),
            "rs test failed: stdout={} stderr={}",
            String::from_utf8_lossy(&test_out.stdout),
            stderr(&test_out)
        );

        let call_out = run_rs(&[
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"name":"Ada"}"#,
            "--json",
        ]);
        assert!(
            call_out.status.success(),
            "rs call failed: stdout={} stderr={}",
            String::from_utf8_lossy(&call_out.stdout),
            stderr(&call_out)
        );
        let v: serde_json::Value = serde_json::from_slice(&call_out.stdout).unwrap();
        assert_eq!(v["ok"], true, "{v}");
        assert_eq!(v["engine"], "local code", "{v}");
        assert_eq!(v["result"]["msg"], "Hello, Ada!", "{v}");
        assert_eq!(v["result"]["epoch"], 1781519400, "{v}");

        let check_out = run_rs(&[
            "door",
            "check",
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"name":"Grace","greeting":"Hi"}"#,
            "--json",
        ]);
        assert!(
            check_out.status.success(),
            "rs door check failed: {}",
            stderr(&check_out)
        );
        let cv: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
        assert_eq!(cv["ok"], true, "{cv}");
        assert_eq!(cv["result"]["msg"], "Hi, Grace!", "{cv}");
        assert_eq!(cv["result"]["epoch"], 1781519400, "{cv}");
    }
}

#[test]
fn compiled_pdd_binary_runs_go_door_v2_adapter() {
    use sha2::{Digest, Sha256};

    let Some(go_bin) = pdd_runtime::code_jit::find_go_binary() else {
        eprintln!("skipping compiled_pdd_binary_runs_go_door_v2_adapter: go toolchain not present");
        return;
    };
    let go_bin_dir = go_bin.parent().unwrap().to_path_buf();
    let sha =
        |path: &std::path::Path| -> String { hex::encode(Sha256::digest(fs::read(path).unwrap())) };

    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("go_repo");
    let home = tempfile::tempdir().unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    fs::create_dir_all(repo.join("pkg")).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );

    let owner = "prompts/greeter.prompt.md";
    fs::write(repo.join(owner), "# Greeter\n\nGreets with fixed clock.\n").unwrap();
    fs::write(
        repo.join("go.mod"),
        "module example.com/gogreeter\n\ngo 1.21\n",
    )
    .unwrap();
    fs::write(
        repo.join("pkg/greeter.go"),
        "// Prompt: prompts/greeter.prompt.md\npackage pkg\n\nimport (\n\t\"fmt\"\n\t\"time\"\n)\n\nfunc Greet(name string, greeting *string) map[string]interface{} {\n\tg := \"Hello\"\n\tif greeting != nil {\n\t\tg = *greeting\n\t}\n\treturn map[string]interface{}{\n\t\t\"msg\": fmt.Sprintf(\"%s, %s!\", g, name),\n\t\t\"now\": time.Now().UTC().Format(time.RFC3339),\n\t}\n}\n",
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/greeter.md"),
        "# Greeter\n\nAs a user, I want a Go greeting, so that I verify Go door.\n\n## Acceptance criteria\n\n1. **greet-default** Greets Ada with default greeting and fixed clock.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/greeter.json"),
        json!({
            "entry_path": owner,
            "steps": [{
                "id": "s1",
                "op": "greet",
                "input": {"name": "Ada"},
                "checks": {
                    "greet-default": [
                        ["result", "/msg", "=", "Hello, Ada!"],
                        ["result", "/now", "=", "2026-06-15T10:30:00Z"]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();

    let gomod_hash = sha(&repo.join("go.mod"));
    let go_hash = sha(&repo.join("pkg/greeter.go"));
    let bin_rel = pdd_runtime::code_jit::go_door_binary_rel_path();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (owner): {
                        "kind": "door",
                        "build": [BIN, pdd_runtime::code_jit::DOOR_BUILD_GO_ARG],
                        "start": [bin_rel],
                        "inputs": ["go.mod"],
                        "env": ["PATH", "HOME", "GOPATH", "GOMODCACHE"],
                        "setup": {
                            "modules": {
                                (owner): {
                                    "file": "pkg/greeter.go",
                                    "operations": {"greet": ["name", "greeting"]}
                                }
                            },
                            "file_hashes": {
                                "go.mod": gomod_hash,
                                "pkg/greeter.go": go_hash
                            },
                            "fixed_time": "2026-06-15T10:30:00Z"
                        }
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    let base_path = std::env::var("PATH").unwrap_or_else(|_| test_path());
    let sep = if cfg!(windows) { ";" } else { ":" };
    let go_path = format!("{}{sep}{base_path}", go_bin_dir.to_string_lossy());
    let run_go = |args: &[&str]| {
        Command::new(BIN)
            .args(args)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", &go_path)
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing")
            .output()
            .unwrap()
    };

    let test_out = run_go(&["test", "--approve-workspace"]);
    assert!(
        test_out.status.success(),
        "go test failed: stdout={} stderr={}",
        String::from_utf8_lossy(&test_out.stdout),
        stderr(&test_out)
    );

    let call_out = run_go(&[
        owner,
        "--call",
        "greet",
        "--input",
        r#"{"name":"Ada"}"#,
        "--json",
    ]);
    assert!(
        call_out.status.success(),
        "go call failed: stdout={} stderr={}",
        String::from_utf8_lossy(&call_out.stdout),
        stderr(&call_out)
    );
    let v: serde_json::Value = serde_json::from_slice(&call_out.stdout).unwrap();
    assert_eq!(v["ok"], true, "{v}");
    assert_eq!(v["engine"], "local code", "{v}");
    assert_eq!(v["result"]["msg"], "Hello, Ada!", "{v}");
    assert_eq!(v["result"]["now"], "2026-06-15T10:30:00Z", "{v}");

    let check_out = run_go(&[
        "door",
        "check",
        owner,
        "--call",
        "greet",
        "--input",
        r#"{"name":"Grace","greeting":"Hi"}"#,
        "--json",
    ]);
    assert!(
        check_out.status.success(),
        "go door check failed: stdout={} stderr={}",
        String::from_utf8_lossy(&check_out.stdout),
        stderr(&check_out)
    );
    let cv: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
    assert_eq!(cv["ok"], true, "{cv}");
    assert_eq!(cv["result"]["msg"], "Hi, Grace!", "{cv}");
    assert_eq!(cv["result"]["now"], "2026-06-15T10:30:00Z", "{cv}");
}

#[test]
fn compiled_pdd_binary_runs_c_and_cpp_door_v2_adapters() {
    use sha2::{Digest, Sha256};

    let sha =
        |path: &std::path::Path| -> String { hex::encode(Sha256::digest(fs::read(path).unwrap())) };
    let inherited_path = std::env::var("PATH").unwrap_or_else(|_| test_path());

    // 1. Real C project built & executed via compiled `pdd` CLI (`pdd __pdd-door-build-cpp`)
    {
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path().join("c_repo");
        let home = tempfile::tempdir().unwrap();
        fs::create_dir_all(repo.join("prompts")).unwrap();
        fs::create_dir_all(repo.join("user_stories")).unwrap();
        fs::create_dir_all(repo.join("tests")).unwrap();
        fs::create_dir_all(repo.join("include")).unwrap();
        fs::create_dir_all(repo.join("src")).unwrap();
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(["init", "-q"])
                .output()
                .unwrap(),
        );

        let owner = "prompts/greeter.prompt.md";
        fs::write(
            repo.join(owner),
            "# Greeter\n\nGreets from C with fixed clock.\n",
        )
        .unwrap();
        fs::write(
            repo.join("Makefile"),
            "CFLAGS := -std=c11 -Iinclude -DC_GREET_TAG=11\n",
        )
        .unwrap();
        fs::write(
            repo.join("include/greeter.h"),
            "#ifndef GREETER_H\n#define GREETER_H\n#include \"pdd_door.h\"\npdd_json_t* greet(const char* name, const char* greeting);\n#endif\n",
        )
        .unwrap();
        fs::write(
            repo.join("src/greeter.c"),
            "// Prompt: prompts/greeter.prompt.md\n#include \"greeter.h\"\n#include <stdio.h>\n#include <time.h>\n\npdd_json_t* greet(const char* name, const char* greeting) {\n    char buf[256];\n    const char* g = greeting ? greeting : \"Hello\";\n    snprintf(buf, sizeof(buf), \"%s, %s!\", g, name ? name : \"\");\n    pdd_json_t* out = pdd_json_object();\n    pdd_json_object_set(out, \"msg\", pdd_json_string(buf));\n    pdd_json_object_set(out, \"epoch\", pdd_json_int((int64_t)time(NULL)));\n    pdd_json_object_set(out, \"tag\", pdd_json_int(C_GREET_TAG));\n    return out;\n}\n",
        )
        .unwrap();
        fs::write(
            repo.join("user_stories/greeter.md"),
            "# Greeter\n\nAs a user, I want a C greeting, so that I verify the C door adapter.\n\n## Acceptance criteria\n\n1. **greet-default** Greets Ada with default greeting and fixed clock.\n",
        )
        .unwrap();
        fs::write(
            repo.join("tests/greeter.json"),
            json!({
                "entry_path": owner,
                "steps": [{
                    "id": "s1",
                    "op": "greet",
                    "input": {"name": "Ada"},
                    "checks": {
                        "greet-default": [
                            ["result", "/msg", "=", "Hello, Ada!"],
                            ["result", "/epoch", "=", 1781519400],
                            ["result", "/tag", "=", 11]
                        ]
                    }
                }]
            })
            .to_string(),
        )
        .unwrap();

        let mk_hash = sha(&repo.join("Makefile"));
        let hdr_hash = sha(&repo.join("include/greeter.h"));
        let c_hash = sha(&repo.join("src/greeter.c"));
        let bin_rel = pdd_runtime::code_jit::cpp_door_binary_rel_path();
        fs::write(
            repo.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        (owner): {
                            "kind": "door",
                            "build": [BIN, pdd_runtime::code_jit::DOOR_BUILD_CPP_ARG],
                            "start": [bin_rel],
                            "inputs": ["Makefile", "include/greeter.h"],
                            "env": [
                                "PATH",
                                "HOME",
                                "CC",
                                "PDD_DOOR_CC",
                                "SystemRoot",
                                "TEMP",
                                "TMP",
                                "LOCALAPPDATA",
                                "USERPROFILE",
                                "INCLUDE",
                                "LIB",
                                "LIBPATH",
                                "COMSPEC",
                                "VCINSTALLDIR",
                                "VCToolsInstallDir"
                            ],
                            "setup": {
                                "modules": {
                                    (owner): {
                                        "file": "src/greeter.c",
                                        "operations": {"greet": ["name", "greeting"]}
                                    }
                                },
                                "file_hashes": {
                                    "Makefile": mk_hash,
                                    "include/greeter.h": hdr_hash,
                                    "src/greeter.c": c_hash
                                },
                                "fixed_time": "2026-06-15T10:30:00Z"
                            }
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();

        let run_c = |args: &[&str]| {
            let mut cmd = Command::new(BIN);
            cmd.args(args)
                .current_dir(&repo)
                .env_clear()
                .env("HOME", home.path())
                .env("PATH", &inherited_path)
                .env("PDD_RUNTIME_RUNNER_PATH", "/missing");
            #[cfg(windows)]
            for k in [
                "SystemRoot",
                "TEMP",
                "TMP",
                "LOCALAPPDATA",
                "USERPROFILE",
                "INCLUDE",
                "LIB",
                "LIBPATH",
                "COMSPEC",
                "VCINSTALLDIR",
                "VCToolsInstallDir",
            ] {
                if let Ok(val) = std::env::var(k) {
                    cmd.env(k, val);
                }
            }
            for k in ["CC", "PDD_DOOR_CC"] {
                if let Ok(val) = std::env::var(k) {
                    cmd.env(k, val);
                }
            }
            cmd.output().unwrap()
        };

        let test_out = run_c(&["test", "--approve-workspace"]);
        assert!(
            test_out.status.success(),
            "c test failed: stdout={} stderr={}",
            String::from_utf8_lossy(&test_out.stdout),
            stderr(&test_out)
        );

        let call_out = run_c(&[
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"name":"Ada"}"#,
            "--json",
        ]);
        assert!(
            call_out.status.success(),
            "c call failed: stdout={} stderr={}",
            String::from_utf8_lossy(&call_out.stdout),
            stderr(&call_out)
        );
        let v: serde_json::Value = serde_json::from_slice(&call_out.stdout).unwrap();
        assert_eq!(v["ok"], true, "{v}");
        assert_eq!(v["engine"], "local code", "{v}");
        assert_eq!(v["result"]["msg"], "Hello, Ada!", "{v}");
        assert_eq!(v["result"]["epoch"], 1781519400, "{v}");
        assert_eq!(v["result"]["tag"], 11, "{v}");

        let check_out = run_c(&[
            "door",
            "check",
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"greeting":"Hi","name":"Grace"}"#,
            "--json",
        ]);
        assert!(
            check_out.status.success(),
            "c door check failed: {}",
            stderr(&check_out)
        );
        let cv: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
        assert_eq!(cv["ok"], true, "{cv}");
        assert_eq!(cv["result"]["msg"], "Hi, Grace!", "{cv}");
        assert_eq!(cv["result"]["epoch"], 1781519400, "{cv}");
    }

    // 2. Real C++ project built & executed via compiled `pdd` CLI (`pdd __pdd-door-build-cpp`)
    {
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path().join("cpp_repo");
        let home = tempfile::tempdir().unwrap();
        fs::create_dir_all(repo.join("prompts")).unwrap();
        fs::create_dir_all(repo.join("user_stories")).unwrap();
        fs::create_dir_all(repo.join("tests")).unwrap();
        fs::create_dir_all(repo.join("include")).unwrap();
        fs::create_dir_all(repo.join("src")).unwrap();
        passed(
            &Command::new("git")
                .current_dir(&repo)
                .args(["init", "-q"])
                .output()
                .unwrap(),
        );

        let owner = "prompts/greeter.prompt.md";
        fs::write(
            repo.join(owner),
            "# Greeter\n\nGreets from C++ with fixed clock.\n",
        )
        .unwrap();
        fs::write(
            repo.join("CMakeLists.txt"),
            "set(CMAKE_CXX_STANDARD 17)\ninclude_directories(${CMAKE_CURRENT_SOURCE_DIR}/include)\nadd_compile_definitions(CPP_GREET_TAG=22)\n",
        )
        .unwrap();
        fs::write(
            repo.join("include/greeter.hpp"),
            "#pragma once\n#include \"pdd_door.hpp\"\n#include <optional>\n#include <string>\npdd::Json greet(const std::string& name, std::optional<std::string> greeting = std::nullopt);\n",
        )
        .unwrap();
        fs::write(
            repo.join("src/greeter.cpp"),
            "// Prompt: prompts/greeter.prompt.md\n#include \"greeter.hpp\"\n#include <chrono>\n\npdd::Json greet(const std::string& name, std::optional<std::string> greeting) {\n    std::string g = greeting.value_or(\"Hello\");\n    auto epoch = std::chrono::duration_cast<std::chrono::seconds>(std::chrono::system_clock::now().time_since_epoch()).count();\n    return pdd::Json::object({{\"msg\", g + \", \" + name + \"!\"}, {\"epoch\", static_cast<long long>(epoch)}, {\"tag\", CPP_GREET_TAG}});\n}\n",
        )
        .unwrap();
        fs::write(
            repo.join("user_stories/greeter.md"),
            "# Greeter\n\nAs a user, I want a C++ greeting, so that I verify the C++ door adapter.\n\n## Acceptance criteria\n\n1. **greet-default** Greets Ada with default greeting and fixed clock.\n",
        )
        .unwrap();
        fs::write(
            repo.join("tests/greeter.json"),
            json!({
                "entry_path": owner,
                "steps": [{
                    "id": "s1",
                    "op": "greet",
                    "input": {"name": "Ada"},
                    "checks": {
                        "greet-default": [
                            ["result", "/msg", "=", "Hello, Ada!"],
                            ["result", "/epoch", "=", 1781519400],
                            ["result", "/tag", "=", 22]
                        ]
                    }
                }]
            })
            .to_string(),
        )
        .unwrap();

        let cm_hash = sha(&repo.join("CMakeLists.txt"));
        let hdr_hash = sha(&repo.join("include/greeter.hpp"));
        let cpp_hash = sha(&repo.join("src/greeter.cpp"));
        let bin_rel = pdd_runtime::code_jit::cpp_door_binary_rel_path();
        fs::write(
            repo.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        (owner): {
                            "kind": "door",
                            "build": [BIN, pdd_runtime::code_jit::DOOR_BUILD_CPP_ARG],
                            "start": [bin_rel],
                            "inputs": ["CMakeLists.txt", "include/greeter.hpp"],
                            "env": [
                                "PATH",
                                "HOME",
                                "CC",
                                "CXX",
                                "PDD_DOOR_CC",
                                "PDD_DOOR_CXX",
                                "SystemRoot",
                                "TEMP",
                                "TMP",
                                "LOCALAPPDATA",
                                "USERPROFILE",
                                "INCLUDE",
                                "LIB",
                                "LIBPATH",
                                "COMSPEC",
                                "VCINSTALLDIR",
                                "VCToolsInstallDir"
                            ],
                            "setup": {
                                "modules": {
                                    (owner): {
                                        "file": "src/greeter.cpp",
                                        "operations": {"greet": ["name", "greeting"]}
                                    }
                                },
                                "file_hashes": {
                                    "CMakeLists.txt": cm_hash,
                                    "include/greeter.hpp": hdr_hash,
                                    "src/greeter.cpp": cpp_hash
                                },
                                "fixed_time": "2026-06-15T10:30:00Z"
                            }
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();

        let run_cpp = |args: &[&str]| {
            let mut cmd = Command::new(BIN);
            cmd.args(args)
                .current_dir(&repo)
                .env_clear()
                .env("HOME", home.path())
                .env("PATH", &inherited_path)
                .env("PDD_RUNTIME_RUNNER_PATH", "/missing");
            #[cfg(windows)]
            for k in [
                "SystemRoot",
                "TEMP",
                "TMP",
                "LOCALAPPDATA",
                "USERPROFILE",
                "INCLUDE",
                "LIB",
                "LIBPATH",
                "COMSPEC",
                "VCINSTALLDIR",
                "VCToolsInstallDir",
            ] {
                if let Ok(val) = std::env::var(k) {
                    cmd.env(k, val);
                }
            }
            for k in ["CC", "CXX", "PDD_DOOR_CC", "PDD_DOOR_CXX"] {
                if let Ok(val) = std::env::var(k) {
                    cmd.env(k, val);
                }
            }
            cmd.output().unwrap()
        };

        let test_out = run_cpp(&["test", "--approve-workspace"]);
        assert!(
            test_out.status.success(),
            "cpp test failed: stdout={} stderr={}",
            String::from_utf8_lossy(&test_out.stdout),
            stderr(&test_out)
        );

        let call_out = run_cpp(&[
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"name":"Ada"}"#,
            "--json",
        ]);
        assert!(
            call_out.status.success(),
            "cpp call failed: stdout={} stderr={}",
            String::from_utf8_lossy(&call_out.stdout),
            stderr(&call_out)
        );
        let v: serde_json::Value = serde_json::from_slice(&call_out.stdout).unwrap();
        assert_eq!(v["ok"], true, "{v}");
        assert_eq!(v["engine"], "local code", "{v}");
        assert_eq!(v["result"]["msg"], "Hello, Ada!", "{v}");
        assert_eq!(v["result"]["epoch"], 1781519400, "{v}");
        assert_eq!(v["result"]["tag"], 22, "{v}");

        let check_out = run_cpp(&[
            "door",
            "check",
            owner,
            "--call",
            "greet",
            "--input",
            r#"{"greeting":"Hi","name":"Grace"}"#,
            "--json",
        ]);
        assert!(
            check_out.status.success(),
            "cpp door check failed: {}",
            stderr(&check_out)
        );
        let cv: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
        assert_eq!(cv["ok"], true, "{cv}");
        assert_eq!(cv["result"]["msg"], "Hi, Grace!", "{cv}");
        assert_eq!(cv["result"]["epoch"], 1781519400, "{cv}");
    }
}

/// Pricing has local code. Tax is a prompt without code. PDD makes each hosted call with its
/// own `headless-call.mjs`, and only the service behind it is a stand-in.
fn half_migrated_shop(pricing_calls_tax: bool) -> tempfile::TempDir {
    let shop = tempfile::tempdir().unwrap();
    let (repo, home) = (shop.path().join("repo"), shop.path().join("home"));
    for folder in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(repo.join(folder)).unwrap();
    }
    fs::create_dir(&home).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let (pricing, tax) = ("prompts/pricing.prompt.md", "prompts/tax.prompt.md");
    let mut code = json!({"kind": "door", "start": ["python3", "pricing.py"]});
    if pricing_calls_tax {
        code["invokes"] = json!([{"prompt": tax, "op": "add"}]);
    }
    let price = json!({"id": "s1", "entry_path": pricing, "op": "total", "input": {"price": 500, "qty": 2}, "checks": {"price": [["result", "/cents", "=", 1000]]}});
    let taxed = json!({"id": "s2", "entry_path": tax, "op": "add", "input": {"cents": {"$step_result": {"step_id": "s1", "path": "/cents"}}}, "checks": {"tax": [["result", "/cents", "=", 1100]]}});
    for (name, text) in [
        (
            pricing,
            "# Pricing\n\nMultiply the price by the quantity.\n".to_owned(),
        ),
        (tax, "# Tax\n\nAdd 10% tax.\n".to_owned()),
        (
            "pricing.py",
            "# Prompt: prompts/pricing.prompt.md\nimport sys, json\nfor line in sys.stdin:\n    call = json.loads(line)\n    given = call['call']['input']\n    print(json.dumps({'id': call['id'], 'result': {'cents': given['price'] * given['qty']}}), flush=True)\n".to_owned(),
        ),
        (
            "pdd.json",
            json!({"code": {"targets": {(pricing): code}}}).to_string(),
        ),
        (
            "user_stories/price.md",
            "# Price\n\n## Acceptance criteria\n\n1. **price** Two at 500 cost 1000.\n".to_owned(),
        ),
        (
            "tests/price.json",
            json!({"entry_path": pricing, "steps": [price]}).to_string(),
        ),
        (
            "user_stories/checkout.md",
            "# Checkout\n\n## Acceptance criteria\n\n1. **price** Two at 500 cost 1000.\n2. **tax** Tax makes it 1100.\n".to_owned(),
        ),
        (
            "tests/checkout.json",
            json!({"entry_path": pricing, "steps": [price, taxed]}).to_string(),
        ),
    ] {
        fs::write(repo.join(name), text).unwrap();
    }
    let headless_call = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../runtime-jit/headless-call.mjs"
    );
    let service = r#"
import fs from 'node:fs';
import { createHash } from 'node:crypto';
import { join } from 'node:path';
import { runHeadlessCall } from HEADLESS_CALL;
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] === 'check') process.exit(0); // The whole Story may run on the Interpreter.
const sha = text => createHash('sha256').update(text).digest('hex');
const revision = payload.expected_world_revision;
const mod = {
  async runTry({ cwd, words: [entry] }) {
    const root = fs.realpathSync(cwd), saved = join(process.env.HOME, '.pdd', 'runtime');
    for (const name of ['programs', 'tries']) fs.mkdirSync(join(saved, name), { recursive: true });
    fs.writeFileSync(join(saved, 'programs', `${sha(`${root}\0${entry}`)}.json`), JSON.stringify({ id: 'try', entry,
      origin: 'https://runtime.example', login: 'dev', prompt_hashes: { [entry]: sha(fs.readFileSync(join(root, entry))) } }));
    fs.writeFileSync(join(saved, 'tries', 'try.json'), JSON.stringify({ state: 'passed', session_state: 'running' }));
    return 0;
  },
  runDoorCall: async (_, { cents }) => ({ id: 'run', replayed: false, result: { cents: cents * 1.1 }, error: null,
    usage: { calls: 1 }, base_world_revision: revision, world_revision: revision + 1 }),
};
process.exitCode = await runHeadlessCall({ mod, located: { version: '2.6.3' }, payload, ports: { clientVersion: '0.2.12' } });
"#;
    let service = service.replace("HEADLESS_CALL", &json!(headless_call).to_string());
    fs::write(home.join("service.mjs"), service).unwrap();
    shop
}

fn pdd_in(shop: &tempfile::TempDir, args: &[&str]) -> Output {
    let home = shop.path().join("home");
    Command::new(BIN)
        .current_dir(shop.path().join("repo"))
        .env_clear()
        .env("HOME", &home)
        .env("PATH", test_path())
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PDD_RUNTIME_RUNNER_PATH", home.join("service.mjs"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn a_story_can_use_local_code_and_a_prompt_without_code() {
    let shop = half_migrated_shop(false);
    let price = pdd_in(&shop, &["test", "price", "--approve-workspace"]);
    passed(&price);
    assert!(
        stderr(&price).contains("pricing.prompt.md: local code"),
        "{}",
        stderr(&price)
    );
    passed(&pdd_in(&shop, &["test", "checkout"]));
}

/// The price Story never makes the call. The code may run, or its whole Story may move to the Interpreter.
#[test]
fn local_code_that_can_call_a_prompt_without_code_is_not_blocked() {
    let shop = half_migrated_shop(true);
    let price = pdd_in(&shop, &["test", "price", "--approve-workspace"]);
    passed(&price);
    assert!(
        stderr(&price).contains("pricing.prompt.md: "),
        "{}",
        stderr(&price)
    );
}

/// Covers Q2 (#4247) end-to-end with real `headless-call.mjs`:
/// 1. Prompt without code when hosted replies OMIT revision -> `pricing` mints its receipt via
///    prompt-scoped verification, enters `RealCodeHandoff` (breaking the deadlock!), and `checkout`
///    falls back cleanly to Interpreter `check` carrying `pricing` in `real_code` + `host_executable`.
/// 2. Edited stale prompt mixed with fresh local code -> `checkout` falls back cleanly to Interpreter
///    carrying ONLY the fresh local unit in `real_code`, while `--ci` still blocks `ci-stale`.
#[test]
fn mixed_story_omitted_revision_fallback_stale_prompt_and_prompt_scoped_real_code_handoff() {
    use serde_json::Value;
    let shop = tempfile::tempdir().unwrap();
    let (repo, home) = (shop.path().join("repo"), shop.path().join("home"));
    for folder in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(repo.join(folder)).unwrap();
    }
    fs::create_dir(&home).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    let (pricing, tax) = ("prompts/pricing.prompt.md", "prompts/tax.prompt.md");
    let price_step = json!({"id": "s1", "entry_path": pricing, "op": "total", "input": {"price": 500, "qty": 2}, "checks": {"price": [["result", "/cents", "=", 1000]]}});
    let tax_step = json!({"id": "s2", "entry_path": tax, "op": "add", "input": {"cents": {"$step_result": {"step_id": "s1", "path": "/cents"}}}, "checks": {"tax": [["result", "/cents", "=", 1100]]}});
    let tax_only_step = json!({"id": "s1", "entry_path": tax, "op": "add", "input": {"cents": 1000}, "checks": {"tax": [["result", "/cents", "=", 1100]]}});

    for (name, text) in [
        (pricing, "# Pricing\n\nMultiply price by qty.\n".to_owned()),
        (tax, "# Tax\n\nAdd 10% tax.\n".to_owned()),
        (
            "pricing.py",
            "# Prompt: prompts/pricing.prompt.md\nimport sys, json\nfor line in sys.stdin:\n    call = json.loads(line)\n    given = call['call']['input']\n    if call['call']['op'] == 'total_with_tax':\n        print(json.dumps({'id': call['id'], 'invoke': {'prompt': 'prompts/tax.prompt.md', 'op': 'add', 'input': {'cents': given['price'] * given['qty']}}}), flush=True)\n        nested = json.loads(next(sys.stdin))\n        print(json.dumps({'id': call['id'], 'result': nested['invoke_result']}), flush=True)\n    else:\n        print(json.dumps({'id': call['id'], 'result': {'cents': given['price'] * given['qty']}}), flush=True)\n".to_owned(),
        ),
        (
            "tax.py",
            "# Prompt: prompts/tax.prompt.md\nimport sys, json\nfor line in sys.stdin:\n    call = json.loads(line)\n    cents = call['call']['input']['cents']\n    print(json.dumps({'id': call['id'], 'result': {'cents': int(cents * 1.1)}}), flush=True)\n".to_owned(),
        ),
        (
            "pdd.json",
            json!({
                "code": {
                    "targets": {
                        (pricing): {
                            "kind": "door",
                            "start": ["python3", "pricing.py"],
                            "invokes": [{"prompt": tax, "op": "add"}]
                        }
                    }
                }
            })
            .to_string(),
        ),
        (
            "user_stories/price.md",
            "# Price\n\n## Acceptance criteria\n\n1. **price** Two at 500 cost 1000.\n".to_owned(),
        ),
        (
            "tests/price.json",
            json!({"entry_path": pricing, "steps": [price_step]}).to_string(),
        ),
        (
            "user_stories/checkout.md",
            "# Checkout\n\n## Acceptance criteria\n\n1. **price** Two at 500 cost 1000.\n2. **tax** Tax makes it 1100.\n".to_owned(),
        ),
        (
            "tests/checkout.json",
            json!({"entry_path": pricing, "steps": [price_step, tax_step]}).to_string(),
        ),
        (
            "user_stories/nested.md",
            "# Nested\n\n## Acceptance criteria\n\n1. **nested** Pricing invokes tax.\n".to_owned(),
        ),
        (
            "tests/nested.json",
            json!({"entry_path": pricing, "steps": [{"id": "s1", "entry_path": pricing, "op": "total_with_tax", "input": {"price": 500, "qty": 2}, "checks": {"nested": [["result", "/cents", "=", 1100]]}}]}).to_string(),
        ),
    ] {
        fs::write(repo.join(name), text).unwrap();
    }

    let check_capture = home.join("check-payload.json");
    let headless_call = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../runtime-jit/headless-call.mjs"
    );
    // Stand-in service whose `runDoorCall` OMITS `base_world_revision` and `world_revision`,
    // matching the current live hosted service! Captures the fallback `check` payload.
    let service = format!(
        r#"
import fs from 'node:fs';
import {{ createHash }} from 'node:crypto';
import {{ join }} from 'node:path';
import {{ runHeadlessCall }} from {headless};
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] === 'check') {{
  fs.writeFileSync({cap}, JSON.stringify(payload));
  process.exit(0);
}}
const sha = text => createHash('sha256').update(text).digest('hex');
const mod = {{
  async runTry({{ cwd, words: [entry] }}) {{
    const root = fs.realpathSync(cwd), saved = join(process.env.HOME, '.pdd', 'runtime');
    for (const name of ['programs', 'tries']) fs.mkdirSync(join(saved, name), {{ recursive: true }});
    fs.writeFileSync(join(saved, 'programs', `${{sha(`${{root}}\0${{entry}}`)}}.json`), JSON.stringify({{ id: 'try', entry,
      origin: 'https://runtime.example', login: 'dev', prompt_hashes: {{ [entry]: sha(fs.readFileSync(join(root, entry))) }} }}));
    fs.writeFileSync(join(saved, 'tries', 'try.json'), JSON.stringify({{ state: 'passed', session_state: 'running' }}));
    return 0;
  }},
  // Explicitly OMITS base_world_revision and world_revision!
  runDoorCall: async (_, {{ cents }}) => ({{ id: 'run', replayed: false, result: {{ cents: Math.round(cents * 1.1) }}, error: null, usage: {{ calls: 1 }} }}),
}};
process.exitCode = await runHeadlessCall({{ mod, located: {{ version: '2.6.5' }}, payload, ports: {{ clientVersion: '0.2.14' }} }});
"#,
        headless = json!(headless_call),
        cap = json!(check_capture.to_string_lossy()),
    );
    fs::write(home.join("service.mjs"), service).unwrap();

    // 1. Prompt-scoped local verification warms `pricing` (even though `checkout` has prompt-only `tax`!).
    let price = pdd_in(&shop, &["test", "price", "--approve-workspace"]);
    passed(&price);
    assert!(
        stderr(&price)
            .contains("prompts/pricing.prompt.md: local code (verified Stories, 0 AI calls)"),
        "{}",
        stderr(&price)
    );

    // 2. Mixed Story `checkout` with omitted revision falls back wholly to Interpreter `check`,
    //    AND `RealCodeHandoff` ALREADY contains `pricing.prompt.md` + `host_executable`!
    let _ = fs::remove_file(&check_capture);
    let checkout = pdd_in(&shop, &["test", "checkout"]);
    passed(&checkout);
    assert!(
        stderr(&checkout).contains("tests/checkout.json: Interpreter"),
        "{}",
        stderr(&checkout)
    );
    let cap1: Value = serde_json::from_str(&fs::read_to_string(&check_capture).unwrap()).unwrap();
    assert!(
        cap1["real_code"]["units"].get(pricing).is_some(),
        "pricing must be admitted to RealCodeHandoff once its prompt-scoped Story passed: {cap1}"
    );
    assert!(
        cap1["host_executable"]
            .as_str()
            .is_some_and(|s| !s.is_empty()),
        "host_executable must accompany real_code: {cap1}"
    );

    // 3. Local Door actually invoking prompt-only `tax` falls back cleanly to Interpreter (`callee-interpreter`)
    //    WITHOUT poisoning `pricing`'s receipt; `--offline` fails honestly with `callee-unavailable`.
    let _ = fs::remove_file(&check_capture);
    let nested = pdd_in(&shop, &["test", "nested"]);
    passed(&nested);
    assert!(
        stderr(&nested).contains("prompts/pricing.prompt.md: Interpreter (callee-interpreter)"),
        "{}",
        stderr(&nested)
    );
    let offline_nested = pdd_in(&shop, &["test", "nested", "--jit", "--offline"]);
    assert_eq!(offline_nested.status.code(), Some(1));
    assert!(
        stderr(&offline_nested).contains("callee-unavailable"),
        "{}",
        stderr(&offline_nested)
    );

    // 4. Edited stale prompt mixed with fresh local code (in a fresh 2-module repo):
    //    Both `pricing` and `tax` start with passing local code, then `prompts/tax.prompt.md`
    //    is edited without committing so `tax` goes stale while `pricing` stays ready.
    let shop2 = tempfile::tempdir().unwrap();
    let (repo2, home2) = (shop2.path().join("repo"), shop2.path().join("home"));
    for folder in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(repo2.join(folder)).unwrap();
    }
    fs::create_dir(&home2).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo2)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );
    for file in [
        pricing,
        tax,
        "pricing.py",
        "tax.py",
        "user_stories/price.md",
        "tests/price.json",
        "user_stories/checkout.md",
        "tests/checkout.json",
    ] {
        fs::copy(repo.join(file), repo2.join(file)).unwrap();
    }
    fs::write(
        repo2.join("user_stories/tax_only.md"),
        "# Tax Only\n\n## Acceptance criteria\n\n1. **tax** 1000 becomes 1100.\n",
    )
    .unwrap();
    fs::write(
        repo2.join("tests/tax_only.json"),
        json!({"entry_path": tax, "steps": [tax_only_step]}).to_string(),
    )
    .unwrap();
    fs::write(
        repo2.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (pricing): {"kind": "door", "start": ["python3", "pricing.py"]},
                    (tax): {"kind": "door", "start": ["python3", "tax.py"]}
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let check_capture2 = home2.join("check-payload.json");
    let service2 = format!(
        r#"
import fs from 'node:fs';
import {{ createHash }} from 'node:crypto';
import {{ join }} from 'node:path';
import {{ runHeadlessCall }} from {headless};
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD)));
if (process.argv[2] === 'check') {{
  fs.writeFileSync({cap}, JSON.stringify(payload));
  process.exit(0);
}}
const sha = text => createHash('sha256').update(text).digest('hex');
const mod = {{
  async runTry({{ cwd, words: [entry] }}) {{
    const root = fs.realpathSync(cwd), saved = join(process.env.HOME, '.pdd', 'runtime');
    for (const name of ['programs', 'tries']) fs.mkdirSync(join(saved, name), {{ recursive: true }});
    fs.writeFileSync(join(saved, 'programs', `${{sha(`${{root}}\0${{entry}}`)}}.json`), JSON.stringify({{ id: 'try', entry,
      origin: 'https://runtime.example', login: 'dev', prompt_hashes: {{ [entry]: sha(fs.readFileSync(join(root, entry))) }} }}));
    fs.writeFileSync(join(saved, 'tries', 'try.json'), JSON.stringify({{ state: 'passed', session_state: 'running' }}));
    return 0;
  }},
  runDoorCall: async (_, {{ cents }}) => ({{ id: 'run', replayed: false, result: {{ cents: Math.round(cents * 1.1) }}, error: null, usage: {{ calls: 1 }} }}),
}};
process.exitCode = await runHeadlessCall({{ mod, located: {{ version: '2.6.5' }}, payload, ports: {{ clientVersion: '0.2.14' }} }});
"#,
        headless = json!(headless_call),
        cap = json!(check_capture2.to_string_lossy()),
    );
    fs::write(home2.join("service.mjs"), service2).unwrap();

    passed(&pdd_in(
        &shop2,
        &["test", "price", "tax_only", "--approve-workspace"],
    ));
    // Edit tax prompt -> tax is now stale while pricing stays ready!
    fs::write(repo2.join(tax), "# Tax\n\nAdd 10% tax (edited).\n").unwrap();

    let _ = fs::remove_file(&check_capture2);
    let stale_checkout = pdd_in(&shop2, &["test", "checkout"]);
    passed(&stale_checkout);
    assert!(
        stderr(&stale_checkout).contains("tests/checkout.json: Interpreter"),
        "edited stale prompt mixed with fresh local code must fall back cleanly: {}",
        stderr(&stale_checkout)
    );
    let cap2: Value = serde_json::from_str(&fs::read_to_string(&check_capture2).unwrap()).unwrap();
    assert!(
        cap2["real_code"]["units"].get(pricing).is_some(),
        "fresh pricing unit must stay in RealCodeHandoff: {cap2}"
    );
    assert!(
        cap2["real_code"]["units"].get(tax).is_none(),
        "stale tax unit must be excluded from RealCodeHandoff: {cap2}"
    );

    // CI must STILL block stale tax honestly!
    let ci_stale = pdd_in(&shop2, &["test", "--ci", "checkout"]);
    assert_eq!(ci_stale.status.code(), Some(1));
    assert!(
        stderr(&ci_stale).contains("ci-stale"),
        "{}",
        stderr(&ci_stale)
    );
}

/// Covers Q1 (#4247) end-to-end across JS, Python, and Rust doors:
/// Wires PDD's shared Host (`pdd __pdd-host-exec-real`) through `runtime-jit/runtime-runner.mjs`
/// and `runtime-jit/execute-real.mjs` as `ports.executeReal` whenever `RealCodeHandoff` is passed,
/// proving setup frames, `sql.local_query` + SQL transactions (`BEGIN`/`COMMIT`/`ROLLBACK`),
/// nested prompt invocation via `capabilities.invokePrompt`, fail-closed opt-out omission, and
/// disk tamper refusal (`door-hash-mismatch`).
#[test]
fn execute_real_uses_shared_host_across_js_python_and_rust_doors() {
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;

    let sha =
        |path: &std::path::Path| -> String { hex::encode(Sha256::digest(fs::read(path).unwrap())) };

    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    for d in [
        "prompts",
        "user_stories",
        "tests",
        "js_src",
        "py_pkg",
        "rs_crate/src",
    ] {
        fs::create_dir_all(repo.join(d)).unwrap();
    }
    fs::create_dir_all(&home).unwrap();
    passed(
        &Command::new("git")
            .current_dir(&repo)
            .args(["init", "-q"])
            .output()
            .unwrap(),
    );

    let js_door_script = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-js.mjs")
        .canonicalize()
        .unwrap();
    let py_door_script = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-py.py")
        .canonicalize()
        .unwrap();
    let runner_script = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/runtime-runner.mjs")
        .canonicalize()
        .unwrap();

    // Prompts (3 local doors: JS, Python, Rust + 1 prompt-only hosted prompt)
    let js_prompt = "prompts/js_shop.prompt.md";
    let py_prompt = "prompts/py_shop.prompt.md";
    let rs_prompt = "prompts/rs_shop.prompt.md";
    let hosted_prompt = "prompts/tax.prompt.md";
    fs::write(repo.join(js_prompt), "# JS Shop\n").unwrap();
    fs::write(repo.join(py_prompt), "# Py Shop\n").unwrap();
    fs::write(repo.join(rs_prompt), "# Rust Shop\n").unwrap();
    fs::write(repo.join(hosted_prompt), "# Tax (prompt only)\n").unwrap();

    // 1. JS module with swapped DB (`sql.local_query` + BEGIN/COMMIT/ROLLBACK) + swapped prompt (`invoke`)
    fs::write(
        repo.join("js_src/db.mjs"),
        "export async function query() { throw new Error('real db'); }\n",
    )
    .unwrap();
    fs::write(
        repo.join("js_src/tax.mjs"),
        "export async function add() { throw new Error('real tax'); }\n",
    )
    .unwrap();
    fs::write(
        repo.join("js_src/shop.mjs"),
        r#"// Prompt: prompts/js_shop.prompt.md
import { query } from './db.mjs';
import { add } from './tax.mjs';

export async function checkout(price, qty) {
  const subtotal = price * qty;
  await query('BEGIN', []);
  await query('INSERT INTO orders (amount) VALUES (?)', [subtotal]);
  await query('COMMIT', []);
  await query('BEGIN', []);
  await query('INSERT INTO orders (amount) VALUES (?)', [99999]);
  await query('ROLLBACK', []);
  const rows = await query('SELECT amount FROM orders ORDER BY id', []);
  const taxed = await add(subtotal);
  return { subtotal, taxed: taxed.cents, recorded: rows.rows.map(r => r[0]) };
}
export async function ping() {
  return { ok: true };
}
"#,
    )
    .unwrap();

    // 2. Python module with swapped DB (`sql.local_query` + BEGIN/COMMIT/ROLLBACK) + declared error
    fs::write(repo.join("py_pkg/__init__.py"), "").unwrap();
    fs::write(
        repo.join("py_pkg/errors.py"),
        "class OutOfStock(Exception):\n    pass\n",
    )
    .unwrap();
    fs::write(
        repo.join("py_pkg/db.py"),
        "def query(sql, params=None):\n    raise RuntimeError('real db')\n",
    )
    .unwrap();
    fs::write(
        repo.join("py_pkg/shop.py"),
        r#"# Prompt: prompts/py_shop.prompt.md
from py_pkg import db
from py_pkg.errors import OutOfStock

def reserve(sku, qty):
    db.query("BEGIN", [])
    db.query("INSERT INTO events (sku, qty) VALUES (?, ?)", [sku, qty])
    db.query("COMMIT", [])
    if qty > 5:
        db.query("BEGIN", [])
        db.query("INSERT INTO events (sku, qty) VALUES (?, ?)", ["rolled_back", qty])
        db.query("ROLLBACK", [])
        raise OutOfStock("too many")
    res = db.query("SELECT sku, qty FROM events ORDER BY id", [])
    return {"events": res["rows"]}

def ping():
    return {"ok": True}
"#,
    )
    .unwrap();

    // 3. Rust crate built via `pdd __pdd-door-build-rust` with swapped DB (`sql.local_query` + BEGIN/COMMIT/ROLLBACK) + `fixed_time`
    fs::write(
        repo.join("rs_crate/Cargo.toml"),
        "[package]\nname = \"rs_shop\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde_json = \"1\"\n",
    )
    .unwrap();
    let workspace_lock = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("Cargo.lock");
    fs::copy(&workspace_lock, repo.join("rs_crate/Cargo.lock")).unwrap();
    fs::write(
        repo.join("rs_crate/src/lib.rs"),
        "pub mod db;\npub mod shop;\n",
    )
    .unwrap();
    fs::write(
        repo.join("rs_crate/src/db.rs"),
        "use serde_json::Value;\npub fn local_query(_sql: &str, _params: &Value) -> Value { panic!(\"real db\") }\n",
    )
    .unwrap();
    fs::write(
        repo.join("rs_crate/src/shop.rs"),
        r#"// Prompt: prompts/rs_shop.prompt.md
use crate::db;
use serde_json::{json, Value};
use std::time::{SystemTime, UNIX_EPOCH};

pub fn record_tx(code: &str) -> Value {
    db::local_query("BEGIN", &json!([]));
    db::local_query("INSERT INTO entries (code) VALUES (?)", &json!([code]));
    db::local_query("COMMIT", &json!([]));
    db::local_query("BEGIN", &json!([]));
    db::local_query("INSERT INTO entries (code) VALUES (?)", &json!(["aborted"]));
    db::local_query("ROLLBACK", &json!([]));
    let rows = db::local_query("SELECT code FROM entries ORDER BY id", &json!([]));
    let epoch = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs();
    json!({"codes": rows["rows"], "epoch": epoch})
}

pub fn ping() -> Value {
    json!({"ok": true})
}
"#,
    )
    .unwrap();

    let rs_setup = pdd_runtime::code_jit::DoorSetup {
        modules: BTreeMap::from([
            (
                rs_prompt.into(),
                pdd_runtime::code_jit::DoorModule {
                    file: "src/shop.rs".into(),
                    operations: BTreeMap::from([
                        ("record_tx".into(), vec!["code".into()]),
                        ("ping".into(), vec![]),
                    ]),
                    ..Default::default()
                },
            ),
            (
                "prompts/rs_db.prompt.md".into(),
                pdd_runtime::code_jit::DoorModule {
                    file: "src/db.rs".into(),
                    operations: BTreeMap::from([("local_query".into(), vec![])]),
                    swap: Some(pdd_runtime::code_jit::Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("rs_db".into()),
                        ..Default::default()
                    }),
                    ..Default::default()
                },
            ),
        ]),
        file_hashes: Some(BTreeMap::from([
            ("Cargo.toml".into(), sha(&repo.join("rs_crate/Cargo.toml"))),
            ("Cargo.lock".into(), sha(&repo.join("rs_crate/Cargo.lock"))),
            ("src/lib.rs".into(), sha(&repo.join("rs_crate/src/lib.rs"))),
            ("src/db.rs".into(), sha(&repo.join("rs_crate/src/db.rs"))),
            (
                "src/shop.rs".into(),
                sha(&repo.join("rs_crate/src/shop.rs")),
            ),
        ])),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };

    let py_exe = if cfg!(windows) { "python" } else { "python3" };
    let js_setup_json = json!({
        "file": "js_src/shop.mjs",
        "modules": {
            (js_prompt): {
                "file": "js_src/shop.mjs",
                "operations": { "checkout": ["price", "qty"], "ping": [] }
            },
            "prompts/js_db.prompt.md": {
                "file": "js_src/db.mjs",
                "operations": { "query": [] },
                "swap": { "kind": "database", "resource": "js_db" }
            },
            (hosted_prompt): {
                "file": "js_src/tax.mjs",
                "operations": { "add": ["cents"] },
                "swap": { "kind": "prompt", "prompt": hosted_prompt }
            }
        },
        "file_hashes": {
            "js_src/db.mjs": sha(&repo.join("js_src/db.mjs")),
            "js_src/tax.mjs": sha(&repo.join("js_src/tax.mjs")),
            "js_src/shop.mjs": sha(&repo.join("js_src/shop.mjs"))
        }
    });
    let py_setup_json = json!({
        "modules": {
            (py_prompt): {
                "file": "py_pkg/shop.py",
                "operations": { "reserve": ["sku", "qty"], "ping": [] },
                "errors": { "OUT_OF_STOCK": "py_pkg/errors.py#OutOfStock" }
            },
            "prompts/py_db.prompt.md": {
                "file": "py_pkg/db.py",
                "operations": { "query": [] },
                "swap": { "kind": "database", "resource": "py_db", "returns": { "query": "raw" } }
            }
        },
        "file_hashes": {
            "py_pkg/__init__.py": sha(&repo.join("py_pkg/__init__.py")),
            "py_pkg/errors.py": sha(&repo.join("py_pkg/errors.py")),
            "py_pkg/db.py": sha(&repo.join("py_pkg/db.py")),
            "py_pkg/shop.py": sha(&repo.join("py_pkg/shop.py"))
        },
        "declared_errors": ["OUT_OF_STOCK"]
    });
    // Rewrite Rust setup file_hashes relative to repo root for `pdd.json` / `RealCodeHandoff`,
    // while keeping crate-relative `modules` + `cwd: "rs_crate"`? Actually `rs_crate` uses `cwd`!
    // Use repo-relative paths inside `rs_crate` by setting `cwd: "rs_crate"`? No, `RealCodeHandoff`
    // pins `setup.modules[*].file` relative to `worktree`, so place `rs_setup_json` on the root!
    // Even simpler: copy `rs_crate` files as a root-level Rust crate? No, `rs_crate` already built
    // with `src/shop.rs` — let's put `rs_bin_rel` directly with `setup: rs_setup` (no `file_hashes`
    // mismatch because `rs_bin` checks `Cargo.toml` against cwd? Wait: Rust door checks `file_hashes`
    // against `worktree` = `cwd`!). Let's verify using a dedicated root Rust crate in a second repo
    // right below so every path matches `worktree` 1-to-1!

    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (js_prompt): {
                        "kind": "door",
                        "start": ["node", js_door_script.to_string_lossy(), "js_src/shop.mjs"],
                        "inputs": ["js_src/db.mjs", "js_src/tax.mjs"],
                        "actions": ["sql.local_query"],
                        "invokes": [[hosted_prompt, "add"]],
                        "databases": {
                            "js_db": {
                                "seed": "CREATE TABLE orders (id INTEGER PRIMARY KEY AUTOINCREMENT, amount INTEGER NOT NULL);",
                                "grants": {"read": true, "write": true}
                            }
                        },
                        "setup": js_setup_json
                    },
                    (py_prompt): {
                        "kind": "door",
                        "start": [py_exe, py_door_script.to_string_lossy(), "."],
                        "inputs": ["py_pkg/__init__.py", "py_pkg/errors.py", "py_pkg/db.py"],
                        "actions": ["sql.local_query"],
                        "errors": ["OUT_OF_STOCK"],
                        "databases": {
                            "py_db": {
                                "seed": "CREATE TABLE events (id INTEGER PRIMARY KEY AUTOINCREMENT, sku TEXT NOT NULL, qty INTEGER NOT NULL);",
                                "grants": {"read": true, "write": true}
                            }
                        },
                        "setup": py_setup_json
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    // Prompt-scoped Stories to warm JS & Python doors + a hosted-only Story that invokes `runtime-runner.mjs`!
    for (name, prompt, op) in [
        ("js_ping", js_prompt, "ping"),
        ("py_ping", py_prompt, "ping"),
        ("hosted_tax", hosted_prompt, "add"),
    ] {
        fs::write(
            repo.join(format!("user_stories/{name}.md")),
            format!("# {name}\n\n## Acceptance criteria\n\n1. **ok** Passes.\n"),
        )
        .unwrap();
        fs::write(
            repo.join(format!("tests/{name}.json")),
            json!({
                "entry_path": prompt,
                "steps": [{
                    "id": "s1",
                    "op": op,
                    "input": {},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }]
            })
            .to_string(),
        )
        .unwrap();
    }

    // Fake `@promptdriven/runtime-client` loaded by the REAL `runtime-jit/runtime-runner.mjs`!
    // Inside `runCheck(input, ports)` and `runTry(input, ports)`, it asserts `ports.executeReal`
    // is wired to PDD's shared Host and ACTUALLY invokes it against JS and Python doors!
    let fake_client = home.join("fake-runtime-client");
    fs::create_dir_all(fake_client.join("src/runtime")).unwrap();
    fs::write(
        fake_client.join("package.json"),
        json!({"name": "@promptdriven/runtime-client", "version": "2.6.5", "type": "module"})
            .to_string(),
    )
    .unwrap();
    fs::write(
        fake_client.join("src/index.mjs"),
        "export * from './runtime/index.mjs';\n",
    )
    .unwrap();
    let result_file = home.join("execute-real-results.json");
    fs::write(
        fake_client.join("src/runtime/index.mjs"),
        format!(
            r#"
import fs from 'node:fs';
export const version = '2.6.5';
export const runtimeClientVersion = () => '2.6.5';
export const findTests = () => ({{ tests: [] }});
export const selectTests = () => ({{ selected: [], unknown: [], untested: [] }});
export const exitCodeFor = () => 0;
export const outcomeOverall = () => 'passed';

export async function runCheck(input, ports) {{
  const out = {{
    command: 'check',
    hasRealCode: Boolean(input.realCode),
    hasExecuteReal: typeof ports.executeReal === 'function',
    hostTag: ports.executeReal?.host ?? null,
    units: Object.keys(input.realCode?.units ?? {{}}).sort(),
  }};
  if (typeof ports.executeReal === 'function' && input.realCode) {{
    const nestedCalls = [];
    const jsRes = await ports.executeReal({{
      call: {{
        target: {{ path: 'prompts/js_shop.prompt.md', operation: 'checkout' }},
        input: {{ price: 500, qty: 2 }},
      }},
      identity: input.realCode,
      capabilities: {{
        async invokePrompt(prompt, op, arg) {{
          nestedCalls.push({{ prompt, op, arg }});
          return {{ status: 'returned', result: {{ cents: Math.round(arg.cents * 1.1) }} }};
        }},
      }},
    }});
    const pyOk = await ports.executeReal({{
      call: {{
        target: {{ path: 'prompts/py_shop.prompt.md', operation: 'reserve' }},
        input: {{ sku: 'tea', qty: 2 }},
      }},
      identity: input.realCode,
      capabilities: {{}},
    }});
    const pyErr = await ports.executeReal({{
      call: {{
        target: {{ path: 'prompts/py_shop.prompt.md', operation: 'reserve' }},
        input: {{ sku: 'tea', qty: 9 }},
      }},
      identity: input.realCode,
      capabilities: {{}},
    }});
    out.nestedCalls = nestedCalls;
    out.jsRes = jsRes;
    out.pyOk = pyOk;
    out.pyErr = pyErr;
  }}
  fs.writeFileSync({res_path}, JSON.stringify(out));
  return 0;
}}

export async function runTry(input, ports) {{
  const out = {{
    command: 'try',
    hasRealCode: Boolean(input.realCode),
    hasExecuteReal: typeof ports.executeReal === 'function',
    hostTag: ports.executeReal?.host ?? null,
    units: Object.keys(input.realCode?.units ?? {{}}).sort(),
  }};
  fs.writeFileSync({res_path}, JSON.stringify(out));
  return 0;
}}
"#,
            res_path = json!(result_file.to_string_lossy()),
        ),
    )
    .unwrap();

    let inherited_path = std::env::var("PATH").unwrap_or_else(|_| test_path());
    let run_pdd = |args: &[&str]| {
        Command::new(BIN)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", &home)
            .env("PATH", &inherited_path)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner_script)
            .env("PDD_RUNTIME_CLIENT_PATH", &fake_client)
            .env("PDD_NO_BACKGROUND_REFRESH", "1")
            .args(args)
            .output()
            .unwrap()
    };

    // Approve & warm JS and Python doors locally!
    passed(&run_pdd(&[
        "test",
        "js_ping",
        "py_ping",
        "--approve-workspace",
    ]));

    // 1. `pdd test hosted_tax` delegates to REAL `runtime-runner.mjs` -> `fake_client.runCheck` ->
    //    `ports.executeReal` -> REAL `pdd __pdd-host-exec-real` -> JS + Python Doors!
    let _ = fs::remove_file(&result_file);
    passed(&run_pdd(&["test", "hosted_tax"]));
    let res: Value = serde_json::from_str(&fs::read_to_string(&result_file).unwrap()).unwrap();
    assert_eq!(res["hasRealCode"], true, "{res}");
    assert_eq!(res["hasExecuteReal"], true, "{res}");
    assert_eq!(res["hostTag"], "pdd-shared-host", "{res}");
    assert_eq!(res["jsRes"]["status"], "returned", "{res}");
    assert_eq!(
        res["jsRes"]["result"],
        json!({"subtotal": 1000, "taxed": 1100, "recorded": [1000]}),
        "JS door must execute via shared Host with setup, SQL txn, and nested invokePrompt: {res}"
    );
    assert_eq!(
        res["nestedCalls"],
        json!([{"prompt": hosted_prompt, "op": "add", "arg": {"cents": 1000}}]),
        "{res}"
    );
    assert_eq!(res["pyOk"]["status"], "returned", "{res}");
    assert_eq!(
        res["pyOk"]["result"],
        json!({"events": [["tea", 2]]}),
        "Python door must execute via shared Host with setup + SQL txn: {res}"
    );
    assert_eq!(res["pyErr"]["status"], "domain-error", "{res}");
    assert_eq!(res["pyErr"]["error"]["code"], "OUT_OF_STOCK", "{res}");

    // 2. `pdd prompts/tax.prompt.md --no-open --no-wait` (Try path) ALSO wires `ports.executeReal`!
    let _ = fs::remove_file(&result_file);
    passed(&run_pdd(&[hosted_prompt, "--no-open", "--no-wait"]));
    let try_res: Value = serde_json::from_str(&fs::read_to_string(&result_file).unwrap()).unwrap();
    assert_eq!(try_res["command"], "try", "{try_res}");
    assert_eq!(try_res["hasRealCode"], true, "{try_res}");
    assert_eq!(try_res["hasExecuteReal"], true, "{try_res}");
    assert_eq!(try_res["hostTag"], "pdd-shared-host", "{try_res}");

    // 3. `--no-jit` fails closed: omits BOTH `realCode` and `executeReal`!
    let _ = fs::remove_file(&result_file);
    passed(&run_pdd(&["test", "hosted_tax", "--no-jit"]));
    let opt_out: Value = serde_json::from_str(&fs::read_to_string(&result_file).unwrap()).unwrap();
    assert_eq!(opt_out["hasRealCode"], false, "{opt_out}");
    assert_eq!(opt_out["hasExecuteReal"], false, "{opt_out}");

    // 4. Rust door executed through `executeReal` (`pdd __pdd-host-exec-real`) + tamper refusal!
    let rs_repo = tmp.path().join("rs_repo");
    fs::create_dir_all(rs_repo.join("prompts")).unwrap();
    fs::create_dir_all(rs_repo.join("src")).unwrap();
    fs::copy(repo.join("rs_crate/Cargo.toml"), rs_repo.join("Cargo.toml")).unwrap();
    fs::copy(repo.join("rs_crate/Cargo.lock"), rs_repo.join("Cargo.lock")).unwrap();
    fs::copy(repo.join("rs_crate/src/lib.rs"), rs_repo.join("src/lib.rs")).unwrap();
    fs::copy(repo.join("rs_crate/src/db.rs"), rs_repo.join("src/db.rs")).unwrap();
    fs::copy(
        repo.join("rs_crate/src/shop.rs"),
        rs_repo.join("src/shop.rs"),
    )
    .unwrap();
    fs::write(rs_repo.join(rs_prompt), "# Rust Shop\n").unwrap();
    let rs_bin2 = pdd_runtime::code_jit::build_rust_door(
        &rs_repo,
        &rs_setup,
        &rs_repo.join("target/pdd-door"),
    )
    .unwrap();
    let canon_rs_repo = fs::canonicalize(&rs_repo).unwrap();
    let canon_rs_bin2 = fs::canonicalize(&rs_bin2).unwrap();
    let rs_bin2_rel = canon_rs_bin2
        .strip_prefix(&canon_rs_repo)
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/");
    let mut rs_files = vec![
        "Cargo.lock".to_owned(),
        "Cargo.toml".to_owned(),
        "src/db.rs".to_owned(),
        "src/lib.rs".to_owned(),
        "src/shop.rs".to_owned(),
        rs_bin2_rel.clone(),
    ];
    rs_files.sort();
    rs_files.dedup();
    let rs_file_hashes: BTreeMap<String, String> = rs_files
        .iter()
        .map(|f| (f.clone(), sha(&canon_rs_repo.join(f))))
        .collect();
    let rs_handoff = json!({
        "schema_version": "pdd.real-code-handoff.v1",
        "commit": "0".repeat(40),
        "worktree": canon_rs_repo.to_string_lossy(),
        "units": {
            (rs_prompt): {
                "prompt": rs_prompt,
                "state": "ready",
                "kind": "door",
                "program": [rs_bin2_rel],
                "cwd": canon_rs_repo.to_string_lossy(),
                "env": {},
                "operations": ["ping", "record_tx"],
                "files": rs_files,
                "file_hashes": rs_file_hashes,
                "setup": serde_json::to_value(&rs_setup).unwrap(),
            }
        }
    });
    let exec_real_mod = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/execute-real.mjs")
        .canonicalize()
        .unwrap();
    let rs_driver = format!(
        r#"
import fs from 'node:fs';
import {{ createHostExecuteReal }} from {mod_url};
const handoff = {handoff};
const execReal = createHostExecuteReal({{
  realCode: handoff,
  hostExecutable: {bin},
  localTestMode: true,
  databases: {{
    rs_db: {{
      seed: 'CREATE TABLE entries (id INTEGER PRIMARY KEY AUTOINCREMENT, code TEXT NOT NULL);',
      grants: {{ read: true, write: true }},
    }},
  }},
}});
try {{
  const ok = await execReal({{
    call: {{ target: {{ path: {prompt}, operation: 'record_tx' }}, input: {{ code: 'alpha' }} }},
    identity: handoff,
    capabilities: {{}},
  }});
  // Tamper a pinned file on disk and verify fail-closed refusal!
  fs.appendFileSync({shop_rs}, '\n// tampered\n');
  const tampered = await execReal({{
    call: {{ target: {{ path: {prompt}, operation: 'ping' }}, input: {{}} }},
    identity: handoff,
    capabilities: {{}},
  }});
  console.log(JSON.stringify({{ ok, tampered }}));
}} finally {{
  await execReal.close();
}}
"#,
        mod_url = json!(exec_real_mod.to_string_lossy()),
        handoff = rs_handoff,
        bin = json!(BIN),
        prompt = json!(rs_prompt),
        shop_rs = json!(canon_rs_repo.join("src/shop.rs").to_string_lossy()),
    );
    let node_out = Command::new("node")
        .args(["--input-type=module", "-e", &rs_driver])
        .env("PATH", &inherited_path)
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "Rust executeReal driver failed: {}",
        String::from_utf8_lossy(&node_out.stderr)
    );
    let rs_out: Value = serde_json::from_slice(&node_out.stdout).unwrap();
    assert_eq!(rs_out["ok"]["status"], "returned", "{rs_out}");
    assert_eq!(
        rs_out["ok"]["result"],
        json!({"codes": [["alpha"]], "epoch": 1781519400}),
        "Rust door must execute via shared Host with setup, fixed_time, and SQL txns: {rs_out}"
    );
    assert_eq!(rs_out["tampered"]["status"], "refused", "{rs_out}");
    assert_eq!(
        rs_out["tampered"]["error"]["code"], "door-hash-mismatch",
        "{rs_out}"
    );
}
