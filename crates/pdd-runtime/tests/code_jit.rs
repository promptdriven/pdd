// Prompt: prompts/cli/code-space-jit.prompt.md

use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs, net::TcpListener, path::Path, process::Command};
use tempfile::{tempdir, TempDir};

fn words(args: &[&str]) -> Vec<String> {
    args.iter().map(|s| s.to_string()).collect()
}
fn binding(kind: &str, args: &[&str]) -> Binding {
    Binding {
        kind: kind.into(),
        start: words(args),
        build: vec![],
        env: vec![],
    }
}
fn app_unit(inputs: &[&str]) -> Unit {
    Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        words(inputs).into_iter().collect(),
    )
}
struct Project {
    root: TempDir,
    _state: TempDir,
    ws: Workspace,
    required: Required,
}
impl Project {
    fn new(binding: Binding) -> Self {
        let root = tempdir().unwrap();
        let state = tempdir().unwrap();
        fs::write(root.path().join("app.prompt.md"), "price").unwrap();
        fs::write(root.path().join("source"), "v1").unwrap();
        fs::write(
            root.path().join("pdd.json"),
            serde_json::to_vec(&binding).unwrap(),
        )
        .unwrap();
        fs::write(root.path().join(".env"), "SECRET_TEST_KEY=do-not-leak\n").unwrap();
        let ws = Workspace::at(
            root.path(),
            state.path(),
            BTreeMap::from([("cart".into(), binding)]),
        )
        .unwrap();
        let unit = app_unit(&["pdd.json"]);
        let snapshot = unit.capture(root.path()).unwrap();
        let required = Required {
            stem: "cart".into(),
            snapshot,
            policy: Policy::default(),
        };
        Self {
            root,
            _state: state,
            ws,
            required,
        }
    }
    fn pass(&self) {
        self.ws
            .record_pass("cart", &self.required.snapshot, Origin::LocalPddBuild)
            .unwrap()
    }
    fn exec(&self) -> Executor {
        Executor::verified(self.ws.clone(), vec![self.required.clone()]).unwrap()
    }
}
#[test]
fn cli_build_and_recheck() {
    let mut b=binding("cli",&["python3","-c","import sys,os;print(os.getpid(),sys.argv[1],input());print('hello',file=sys.stderr);sys.exit(7)"]);
    b.build = words(&["python3", "-c", "open('builds','a').write('x')"]);
    let p = Project::new(b);
    let builds = p.root.path().join("builds");
    assert!(Executor::verified(p.ws.clone(), vec![p.required.clone()]).is_err());
    assert!(!builds.exists());
    p.ws.approve().unwrap();
    let stories = Executor::stories(p.ws.clone(), p.required.clone()).unwrap();
    assert!(!stories.fast_path());
    let result = stories.cli(&words(&["arg"]), b"input").unwrap();
    assert_eq!(result.status.code(), Some(7));
    assert!(result.stdout.ends_with(b"arg input\n"));
    assert_eq!(result.stderr, b"hello\n");
    p.ws.record_pass("cart", &p.required.snapshot, Origin::LocalStoryRun)
        .unwrap();
    let host = p.exec();
    assert!(host.fast_path());
    assert_ne!(
        result.stdout,
        host.cli(&words(&["arg"]), b"input").unwrap().stdout
    );
    assert_eq!(fs::read_to_string(builds).unwrap(), "x");
    fs::write(p.root.path().join("source"), "v2").unwrap();
    assert!(host.cli(&[], b"").is_err());
}

#[test]
fn clean_environment() {
    if std::env::var_os("CS_ENV_CHILD").is_none() {
        assert!(Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "clean_environment"])
            .env("CS_ENV_CHILD", "1")
            .env("SECRET_TEST_KEY", "do-not-leak")
            .output()
            .unwrap()
            .status
            .success());
        return;
    }
    for allow in [false, true] {
        let mut b=binding("cli",&["python3","-c","import os,json;print(json.dumps([os.getenv('SECRET_TEST_KEY'),os.getenv('PDD_SCRATCH_DB'),os.path.exists('.env'),os.getenv('CS_ENV_CHILD')]))"]);
        if allow {
            b.env.push("SECRET_TEST_KEY".into())
        }
        let p = Project::new(b);
        p.pass();
        let host = p.exec();
        let data: Value = serde_json::from_slice(&host.cli(&[], b"").unwrap().stdout).unwrap();
        assert_eq!(
            data[0],
            if allow {
                json!("do-not-leak")
            } else {
                Value::Null
            }
        );
        assert!(!Path::new(data[1].as_str().unwrap()).starts_with(p.root.path()));
        assert_eq!(data[2], false);
        assert_eq!(data[3], Value::Null);
    }
}

#[test]
#[cfg(unix)]
fn allowlisted_toolchain_builds_and_starts() {
    use std::os::unix::fs::PermissionsExt;

    // Isolate the test PATH and HOME from other tests running in parallel.
    if std::env::var_os("CS_TOOLCHAIN_CHILD").is_none() {
        let home = tempdir().unwrap();
        let bin = home.path().join("bin");
        fs::create_dir(&bin).unwrap();
        let tool = bin.join("cart-compiler");
        fs::write(
            &tool,
            r#"#!/bin/sh
set -eu
test "$PATH" = "$HOME/bin"
test -z "${SECRET_TEST_KEY+x}${CS_TOOLCHAIN_CHILD+x}"
case "$0" in
    */app) echo started ;;
    *) printf x >> builds; /bin/cp "$0" ./app ;;
esac
"#,
        )
        .unwrap();
        fs::set_permissions(&tool, fs::Permissions::from_mode(0o700)).unwrap();
        assert!(Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "allowlisted_toolchain_builds_and_starts"])
            .env("CS_TOOLCHAIN_CHILD", "ambient-secret")
            .env_remove("SECRET_TEST_KEY")
            .env("HOME", home.path())
            .env("PATH", bin)
            .status()
            .unwrap()
            .success());
        return;
    }
    let mut b = binding("cli", &["./app"]);
    b.build = words(&["cart-compiler"]);
    b.env = words(&["PATH", "HOME"]);
    let p = Project::new(b);
    p.pass();
    for _ in 0..2 {
        let result = p.exec().cli(&[], b"").unwrap();
        assert!(result.status.success());
        assert_eq!(result.stdout, b"started\n");
    }
    assert_eq!(fs::read(p.root.path().join("builds")).unwrap(), b"x");
}

#[test]
fn refuse_launchers_and_failed_builds() {
    for kind in ["cli", "door", "mcp", "http"] {
        for tool in ["cargo", "go", "npm", "gradle", "/usr/bin/cargo"] {
            for warm in [false, true] {
                let b = binding(kind, &[tool, "run", "start"]);
                let plan = plan_execute_real_dispatch(&[State::Ready], &b, warm, false);
                assert_eq!(plan.reason.as_deref(), Some("indirect-start"));
                assert!(!plan.execute && !plan.fast_path && plan.commands.is_empty());
            }
        }
    }
    let mut b = binding("cli", &["python3", "-c", "pass"]);
    b.build = words(&["python3", "-c", "exit(1)"]);
    let p = Project::new(b);
    p.pass();
    assert_eq!(
        Executor::verified(p.ws.clone(), vec![p.required.clone()])
            .err()
            .unwrap()
            .to_string(),
        "build-failed"
    );
    assert_eq!(
        plan_execute_real_dispatch(&[State::Ready], &binding("page", &["browser"]), true, false)
            .reason
            .as_deref(),
        Some("reserved-page")
    );
}

#[test]
fn stdio_json_rpc() {
    let p = Project::new(binding(
        "mcp",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json,sys,os
for line in sys.stdin:
    m=json.loads(line)
    assert m["jsonrpc"]=="2.0"
    if "id" in m:
        print(json.dumps(dict(jsonrpc="2.0",id=m["id"],result=[os.getpid(),m["method"]])))
"#,
        ],
    ));
    p.pass();
    let mut rpc = p.exec().mcp().unwrap();
    let first = rpc.request("initialize", json!({})).unwrap();
    rpc.notify("notifications/initialized", json!({})).unwrap();
    let second = rpc.request("tools/list", json!({})).unwrap();
    assert_eq!(first["result"][0], second["result"][0]);
    assert_eq!(second["result"][1], "tools/list");
    assert_eq!(second["id"], 2);
}

#[test]
fn http_probe_state_and_restart() {
    let p = Project::new(binding(
        "http",
        &[
            "python3",
            "-c",
            r#"
import os,json,http.server
class App(http.server.BaseHTTPRequestHandler):
    state=None
    def do_GET(self):
        self.send_response(200 if self.path in ['/ready','/state.dump','/state.load'] else 404)
        self.end_headers()
        self.wfile.write(json.dumps([os.getpid(),App.state]).encode())
    def do_POST(self):
        assert self.path=='/state.load'
        App.state=json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        self.do_GET()
http.server.HTTPServer(('127.0.0.1',int(os.environ['PORT'])),App).serve_forever()
"#,
        ],
    ));
    p.pass();
    let port = TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    let server = p.exec().http(port, "/ready").unwrap();
    let first = server.load(&json!({"price":1000})).unwrap();
    assert_eq!(server.dump().unwrap(), first);
    let next = server.restart(p.exec(), port, "/ready").unwrap();
    let second = next.dump().unwrap();
    assert_ne!(first[0], second[0]);
    assert!(second[1].is_null());
    fs::write(p.root.path().join("source"), "changed").unwrap();
    assert!(next.dump().is_err())
}

fn call(op: &str, input: Value) -> Call {
    Call {
        prompt: "cart.prompt.md".into(),
        op: op.into(),
        input,
    }
}
fn config() -> DoorConfig {
    let mut config = DoorConfig::default();
    let route = DoorRoute {
        door: "cart".into(),
        actions: words(&[
            "key-value.set",
            "key-value.get",
            "key-value.delete",
            "collection.list",
            "collection.append",
            "collection.put",
            "collection.delete",
            "clock.now",
            "compute",
            "sql.execute",
        ])
        .into_iter()
        .collect(),
        invokes: [("tax.prompt.md".into(), "apply".into())].into(),
        ..Default::default()
    };
    for op in ["save", "read", "bad", "cycle", "denied", "all", "probe"] {
        config
            .routes
            .insert(("cart.prompt.md".into(), op.into()), route.clone());
    }
    config.routes.insert(
        ("tax.prompt.md".into(), "apply".into()),
        DoorRoute {
            door: "tax".into(),
            actions: ["sql.execute".into()].into(),
            ..Default::default()
        },
    );
    config
        .statements
        .insert("insert".into(), "insert into cart values (:amount)".into());
    config.statements.insert(
        "list".into(),
        "select amount from cart order by rowid".into(),
    );
    config
        .compute
        .insert("double".into(), |v| Ok(json!(v.as_i64().unwrap() * 2)));
    config
}
fn pool() -> DoorPool {
    DoorPool::new(config(), "create table cart(amount integer)").unwrap()
}
fn js(module: &Path) -> Project {
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
    let name = module.file_name().unwrap().to_str().unwrap().to_owned();
    let p = Project::new(binding("door", &["node", runner.to_str().unwrap(), &name]));
    fs::copy(module, p.root.path().join(&name)).unwrap();
    p.pass();
    p
}

#[test]
fn nested_js_python_sqlite_transaction() {
    let tmp = tempdir().unwrap();
    let path = tmp.path().join("cart.mjs");
    fs::write(&path,r#"
let count=0;
export async function save(input,p){
  console.error('diagnostic');
  await p.call('key-value.set',{key:'price',value:input});
  await p.call('collection.append',{collection:'items',value:input});
  const answer=await p.invoke('tax.prompt.md','apply',input);
  if(input===900)throw Error('regression');
  return [++count,answer];
}
export async function read(_,p){
  return [await p.call('sql.execute',{statement:'list',params:[]}),
    await p.call('key-value.get',{key:'price'}),await p.call('collection.list',{collection:'items'})];
}
export async function all(_,p){
  await p.call('collection.put',{collection:'other',key:'a',value:3});
  return [await p.call('key-value.delete',{key:'price'}),
    await p.call('collection.delete',{collection:'other',key:'a'}),
    await p.call('clock.now',{}),await p.call('compute',{name:'double',input:3})];
}
"#).unwrap();
    let cart = js(&path);
    let tax = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import sys,json
setup=json.loads(next(sys.stdin))
assert setup["v"]=="pdd.door.v2" and "setup" in setup
print(json.dumps(dict(v="pdd.door.v2",setup_ok=True)),flush=True)
for n,line in enumerate(sys.stdin,1):
    frame=json.loads(line)
    print("python noise",file=sys.stderr)
    assert frame["v"]=="pdd.door.v2"
    i=frame["id"]
    print(json.dumps(dict(id=i,port=dict(op="sql.execute",args=dict(statement="insert",params={"amount":frame["call"]["input"]})))))
    reply=json.loads(next(sys.stdin))
    assert reply=={"id":i,"reply":{"affectedRows":1}}
    if frame["call"]["input"]==700:
        print(json.dumps(dict(id=i,error={"code":"failure"})))
    else:
        print(json.dumps(dict(id=i,result=n)))
"#,
        ],
    ));
    tax.pass();
    let mut doors = pool();
    doors.bind("cart".into(), cart.exec()).unwrap();
    doors.bind("tax".into(), tax.exec()).unwrap();
    let first = doors.run(call("save", json!(1000)), false).unwrap();
    assert_eq!(first.result, json!([1, 1]));
    assert_eq!(first.transaction, "retain");
    assert_eq!(
        first.actions,
        ["key-value.set", "collection.append", "sql.execute"]
    );
    assert_eq!(
        doors
            .run(call("save", json!(900)), false)
            .unwrap_err()
            .to_string(),
        "door-application-error"
    );
    let compared = doors.door_check(call("save", json!(800))).unwrap();
    assert_eq!(compared.transaction, "rollback");
    assert_eq!(compared.result, json!([2, 3]));
    assert_eq!(
        doors.run(call("read", Value::Null), false).unwrap().result,
        json!([[{"amount":1000}],1000,[1000]])
    );
    assert_eq!(
        doors
            .run(call("save", json!(700)), false)
            .unwrap_err()
            .to_string(),
        "door-application-error"
    );
    assert_eq!(
        doors.run(call("read", Value::Null), false).unwrap().result,
        json!([[{"amount":1000}],1000,[1000]])
    );
    let other = doors.run(call("all", Value::Null), false).unwrap().result;
    assert_eq!(other[0], true);
    assert_eq!(other[1], true);
    assert!(other[2].is_string());
    assert_eq!(other[3], 6);
}

#[test]
fn hostile_door_frames() {
    for (frame, expected) in [
        (json!({"id":"1","result":1}), "door-invalid-frame"),
        (json!({"id":2,"result":1}), "door-invalid-frame"),
        (json!({"id":1.5,"result":1}), "door-invalid-frame"),
        (json!({"id":1,"result":1,"error":{}}), "door-invalid-frame"),
        (
            json!({"id":1,"port":{"op":"sql.execute","args":{"statement":"insert"}}}),
            "door-invalid-action",
        ),
        (
            json!({"id":1,"port":{"op":"sql.execute","args":{"statement":"drop table cart","params":[]}}}),
            "door-invalid-action",
        ),
        (
            json!({"id":1,"port":{"op":"sql.execute","args":{"statement":"other","params":[]}}}),
            "door-statement-denied",
        ),
        (
            json!({"id":1,"invoke":{"prompt":"cart.prompt.md","op":"bad","input":null}}),
            "door-cycle",
        ),
        (
            json!({"id":1,"invoke":{"prompt":"unknown.prompt.md","op":"bad","input":null}}),
            "door-invoke-denied",
        ),
    ] {
        let p = Project::new(binding(
            "door",
            &[
                "python3",
                "-c",
                "import sys;input();print('{\"setup_ok\":true}',flush=True);input();print(sys.argv[1])",
                &frame.to_string(),
            ],
        ));
        p.pass();
        let mut doors = pool();
        doors.bind("cart".into(), p.exec()).unwrap();
        assert_eq!(
            doors
                .door_check(call("bad", Value::Null))
                .unwrap_err()
                .to_string(),
            expected
        )
    }
}

#[test]
fn running_development_session_loses_permission_on_regression() {
    let mut p = Project::new(binding("cli", &["python3", "-c", "print(900)"]));
    p.pass();
    let prior = json!({"unit":"cart","callers":["checkout"],"code":p.required.snapshot.code_revision(),
        "prompt":p.required.snapshot.prompt_hash,"phase":"idle","state":"ready","charges":0,"regular":1000});
    fs::write(p.root.path().join("source"), "regression").unwrap();
    p.required.snapshot = p.required.snapshot.unit().capture(p.root.path()).unwrap();
    let code = &p.required.snapshot.code_revision();
    let dispatch =
        p.ws.reconcile(
            serde_json::from_value(json!({"prior":prior,"event":"dispatch","code":code,
        "bound":true,"granted":true}))
            .unwrap(),
            || panic!(),
        )
        .unwrap();
    let dev = Executor::development(p.ws.clone(), p.required.clone(), &dispatch).unwrap();
    assert_eq!(dev.usage(), Use::Development);
    assert!(!dev.fast_path());
    let output = dev.cli(&[], b"").unwrap();
    let observed: i64 = serde_json::from_slice(&output.stdout).unwrap();
    let active =
        p.ws.reconcile(
            serde_json::from_value(
                json!({"event":"capture","prior":dispatch.snapshot,"worker_code":code}),
            )
            .unwrap(),
            || true,
        )
        .unwrap();
    let rejected =
        p.ws.reconcile(
            serde_json::from_value(json!({"event":"compare","prior":active.snapshot,
        "worker_code":code,"cart":"regular","observed":observed}))
            .unwrap(),
            || panic!(),
        )
        .unwrap();
    assert_eq!(rejected.reason, "intent-required");
    let wider = app_unit(&["pdd.json", "helper"]);
    fs::write(p.root.path().join("helper"), "changed").unwrap();
    let after = wider.capture(p.root.path()).unwrap();
    assert_ne!(after.proof_hash, p.required.snapshot.proof_hash);
    let saved: reverse_sync::Edit =
        serde_json::from_value(json!({"event":"save","prior":rejected.snapshot})).unwrap();
    let drift =
        p.ws.reconcile(
            saved.observed_files(&p.required.snapshot, &after),
            || panic!(),
        )
        .unwrap();
    assert_eq!(drift.snapshot.phase, reverse_sync::Phase::Blocked);
    assert!(drift.jobs.is_empty());
    assert!(dev.cli(&[], b"").is_err());
    assert!(Executor::development(p.ws.clone(), p.required.clone(), &dispatch).is_err());
    assert!(p
        .ws
        .record_pass("cart", &p.required.snapshot, Origin::LocalStoryRun)
        .is_err());
}

#[test]
fn replay_dispatch_plans() {
    let story: Value = serde_json::from_str(include_str!(
        "../../../test/runtime/code-space-jit-freshness.boundaries.json"
    ))
    .unwrap();
    for step in story["steps"].as_array().unwrap() {
        let i = &step["input"];
        let args = |v: &Value| {
            v.as_str()
                .unwrap_or_default()
                .split_whitespace()
                .map(String::from)
                .collect()
        };
        let binding = Binding {
            kind: i["kind"].as_str().unwrap().into(),
            build: args(&i["build"]),
            start: args(&i["start"]),
            env: vec![],
        };
        let states: Vec<State> = serde_json::from_value(i["states"].clone()).unwrap();
        let plan =
            plan_execute_real_dispatch(&states, &binding, i["warm"] == true, i["shell"] == true);
        let mut actual = json!(plan);
        actual["commands"] = json!(plan
            .commands
            .iter()
            .map(|cmd| cmd.join(" "))
            .collect::<Vec<_>>());
        for check in step["checks"]["start-artifact"].as_array().unwrap() {
            assert_eq!(
                actual.pointer(check[1].as_str().unwrap()),
                Some(&check[3]),
                "{check}"
            );
        }
    }
}

#[test]
fn warm_start_rechecks_the_built_script() {
    let mut b = binding("cli", &["python3", "-u", "output.py"]);
    b.build = words(&[
        "python3",
        "-c",
        r#"open('output.py','w').write('print(1000)');open('count','a').write('x')"#,
    ]);
    let p = Project::new(b);
    p.pass();
    let host = p.exec();
    assert_eq!(host.cli(&[], b"").unwrap().stdout, b"1000\n");
    assert_eq!(p.exec().cli(&[], b"").unwrap().stdout, b"1000\n");
    assert_eq!(
        fs::read_to_string(p.root.path().join("count")).unwrap(),
        "x"
    );
    let output = p.root.path().join("output.py");
    fs::write(&output, "print(900)").unwrap();
    assert_eq!(
        host.cli(&[], b"").unwrap_err().to_string(),
        "artifact-changed"
    );
    assert_eq!(p.exec().cli(&[], b"").unwrap().stdout, b"1000\n");
    fs::remove_file(output).unwrap();
    assert_eq!(p.exec().cli(&[], b"").unwrap().stdout, b"1000\n");
    assert_eq!(
        fs::read_to_string(p.root.path().join("count")).unwrap(),
        "xxx"
    );
}

#[test]
fn duplicate_id_and_undeclared_action_are_refused() {
    for (raw, reason) in [
        (r#"{"id":2,"id":1,"result":true}"#, "door-invalid-frame"),
        (
            r#"{"id":1,"port":{"op":"clock.now","args":{}}}"#,
            "door-action-denied",
        ),
    ] {
        let p = Project::new(binding(
            "door",
            &[
                "python3",
                "-c",
                "import sys;input();print('{\"setup_ok\":true}',flush=True);input();print(sys.argv[1])",
                raw,
            ],
        ));
        p.pass();
        let mut cfg = config();
        for route in cfg.routes.values_mut() {
            route.actions.clear()
        }
        let mut doors = DoorPool::new(cfg, "").unwrap();
        doors.bind("cart".into(), p.exec()).unwrap();
        assert_eq!(
            doors
                .door_check(call("bad", Value::Null))
                .unwrap_err()
                .to_string(),
            reason
        );
    }
}

#[test]
fn lost_sql_reply_halts_the_pool_at_the_last_committed_revision() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-c",
            r#"
import json,sys
setup=json.loads(next(sys.stdin))
assert setup["v"]=="pdd.door.v2" and "setup" in setup
print(json.dumps(dict(v="pdd.door.v2",setup_ok=True)),flush=True)
for line in sys.stdin:
    req=json.loads(line)
    i=req["id"]
    if req["call"]["op"]=="read":
        print(json.dumps(dict(id=i,result=7)),flush=True)
        continue
    print(json.dumps(dict(id=i,port={"op":"sql.execute","args":{"statement":"insert","params":{"amount":4}}})),flush=True)
    input()
    break
"#,
        ],
    ));
    project.pass();
    let mut doors = pool();
    doors.bind("cart".into(), project.exec()).unwrap();
    assert_eq!(
        doors
            .run_at(call("read", Value::Null), false, 0)
            .unwrap()
            .result,
        7
    );
    assert_eq!(doors.revision(), 1);
    assert_eq!(
        doors
            .run_at(call("save", Value::Null), false, 0)
            .unwrap_err()
            .to_string(),
        "revision-mismatch"
    );
    assert_eq!(
        doors
            .run_at(call("save", Value::Null), false, 1)
            .unwrap_err()
            .to_string(),
        "uncertain-effect"
    );
    assert_eq!(
        doors
            .run(call("read", Value::Null), false)
            .unwrap_err()
            .to_string(),
        "uncertain-effect"
    );
    assert_eq!(doors.revision(), 1);
}

#[test]
fn timeout_after_write_returns_uncertain_effect_on_run_step_and_halts_pool() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json, sys, time
setup = json.loads(next(sys.stdin))
assert setup["v"] == "pdd.door.v2" and "setup" in setup
print(json.dumps(dict(v="pdd.door.v2", setup_ok=True)), flush=True)
req = json.loads(next(sys.stdin))
i = req["id"]
print(json.dumps(dict(id=i, port={"op":"sql.execute","args":{"statement":"insert","params":{"amount":9}}})), flush=True)
next(sys.stdin)
time.sleep(5)
"#,
        ],
    ));
    project.pass();
    let mut cfg = DoorConfig {
        timeout: Some(std::time::Duration::from_millis(400)),
        ..Default::default()
    };
    cfg.statements.insert(
        "insert".into(),
        "INSERT INTO items(amount) VALUES(:amount)".into(),
    );
    cfg.routes.insert(
        ("cart.prompt.md".into(), "save".into()),
        DoorRoute {
            door: "cart".into(),
            actions: std::collections::BTreeSet::from(["sql.execute".into()]),
            ..Default::default()
        },
    );
    let mut doors = DoorPool::new(cfg, "CREATE TABLE items(amount INTEGER)").unwrap();
    doors.bind("cart".into(), project.exec()).unwrap();
    assert_eq!(
        doors
            .run_step_at(call("save", Value::Null), false, 0)
            .unwrap_err()
            .to_string(),
        "uncertain-effect"
    );
    assert_eq!(
        doors
            .run_step_at(call("save", Value::Null), false, 0)
            .unwrap_err()
            .to_string(),
        "uncertain-effect"
    );
    assert_eq!(doors.revision(), 0);
}

#[test]
fn hosted_sync_preserves_triggers_and_rolls_back_atomically_on_sql_error() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "init":
        print(json.dumps({"id": i, "port": {"op": "key-value.set", "args": {"key": "k", "value": "v1"}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins", "params": {"id": 1}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
    elif op == "check":
        print(json.dumps({"id": i, "port": {"op": "key-value.get", "args": {"key": "k"}}}), flush=True)
        kv = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "counts", "params": {}}}}), flush=True)
        row = json.loads(next(sys.stdin))["reply"][0]
        print(json.dumps({"id": i, "result": {"kv": kv, "blobs": row["b"], "logs": row["l"]}}), flush=True)
"#,
        ],
    ));
    project.pass();
    let mut cfg = DoorConfig::default();
    cfg.statements.insert(
        "ins".into(),
        "INSERT INTO blobs (id, raw) VALUES (:id, X'AA')".into(),
    );
    cfg.statements.insert(
        "counts".into(),
        "SELECT (SELECT COUNT(*) FROM blobs) AS b, (SELECT COUNT(*) FROM trig_log) AS l".into(),
    );
    for op in ["init", "check"] {
        cfg.routes.insert(
            ("cart.prompt.md".into(), op.into()),
            DoorRoute {
                door: "cart".into(),
                actions: std::collections::BTreeSet::from([
                    "key-value.set".into(),
                    "key-value.get".into(),
                    "sql.execute".into(),
                ]),
                ..Default::default()
            },
        );
    }
    let mut pool = DoorPool::new(
        cfg,
        "CREATE TABLE blobs (id INTEGER PRIMARY KEY, raw BLOB NOT NULL); CREATE TABLE trig_log (n INTEGER NOT NULL); CREATE TRIGGER tr_ins AFTER INSERT ON blobs BEGIN INSERT INTO trig_log (n) VALUES (1); END;",
    )
    .unwrap();
    pool.bind("cart".into(), project.exec()).unwrap();

    pool.run_step_at(call("init", Value::Null), false, 0)
        .unwrap();
    assert_eq!(pool.revision(), 1);

    // R3 P1 #3: Failed SQL sync (duplicate PK) must NOT mutate in-memory KV or revision!
    let bad_world = json!({
        "values": {"k": "corrupted"},
        "blobs": [
            {"id": 1, "raw": [170]},
            {"id": 1, "raw": [187]}
        ]
    });
    assert!(pool.sync_hosted_state(Some(&bad_world), 2).is_err());
    assert_eq!(pool.revision(), 1);
    let after_fail = pool.current_world().unwrap();
    assert_eq!(after_fail["values"]["k"], "v1");

    // R3 P1 #2: Valid hosted sync adding row 2 while keeping 1 trig_log row must NOT re-fire `tr_ins`!
    let good_world = json!({
        "values": {"k": "v2"},
        "blobs": [
            {"id": 1, "raw": [170]},
            {"id": 2, "raw": [187]}
        ],
        "trig_log": [{"n": 1}]
    });
    pool.sync_hosted_state(Some(&good_world), 2).unwrap();
    assert_eq!(pool.revision(), 2);
    let res = pool
        .run_step_at(call("check", Value::Null), false, 2)
        .unwrap()
        .result
        .unwrap();
    assert_eq!(res["kv"], "v2");
    assert_eq!(res["blobs"], 2);
    assert_eq!(
        res["logs"], 1,
        "triggers must not re-fire during hosted world import"
    );
}

#[test]
fn hosted_sync_preserves_on_delete_cascade_children_and_arbitrary_hosted_world_fields() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "seed":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins_p", "params": {"id": 1, "label": "old"}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins_c", "params": {"id": 10, "pid": 1}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
    elif op == "pure":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "counts", "params": {}}}}), flush=True)
        row = json.loads(next(sys.stdin))["reply"][0]
        print(json.dumps({"id": i, "result": row}), flush=True)
"#,
        ],
    ));
    project.pass();
    let mut cfg = DoorConfig::default();
    cfg.statements.insert(
        "ins_p".into(),
        "INSERT INTO parents (id, label) VALUES (:id, :label)".into(),
    );
    cfg.statements.insert(
        "ins_c".into(),
        "INSERT INTO children (id, pid) VALUES (:id, :pid)".into(),
    );
    cfg.statements.insert(
        "counts".into(),
        "SELECT (SELECT label FROM parents WHERE id = 1) AS label, (SELECT COUNT(*) FROM children) AS kids".into(),
    );
    for op in ["seed", "pure"] {
        cfg.routes.insert(
            ("cart.prompt.md".into(), op.into()),
            DoorRoute {
                door: "cart".into(),
                actions: std::collections::BTreeSet::from(["sql.execute".into()]),
                ..Default::default()
            },
        );
    }
    let mut pool = DoorPool::new(
        cfg,
        "CREATE TABLE parents (id INTEGER PRIMARY KEY, label TEXT NOT NULL); CREATE TABLE children (id INTEGER PRIMARY KEY, pid INTEGER NOT NULL REFERENCES parents(id) ON DELETE CASCADE);",
    )
    .unwrap();
    pool.bind("cart".into(), project.exec()).unwrap();

    pool.run_step_at(call("seed", Value::Null), false, 0)
        .unwrap();
    assert_eq!(pool.revision(), 1);

    let hosted_world = json!({
        "disk": "B",
        "db": {"moves": 0},
        "parents": [{"id": 1, "label": "updated"}],
        "children": [{"id": 10, "pid": 1}]
    });
    pool.sync_hosted_state(Some(&hosted_world), 2).unwrap();
    let step = pool
        .run_step_at(call("pure", Value::Null), false, 2)
        .unwrap();
    assert_eq!(step.result.as_ref().unwrap()["label"], "updated");
    assert_eq!(
        step.result.as_ref().unwrap()["kids"],
        1,
        "ON DELETE CASCADE must not delete unchanged child rows during hosted sync"
    );
    assert_eq!(
        step.world["disk"], "B",
        "arbitrary hosted top-level fields must survive pure local Door turns"
    );
    assert_eq!(step.world["db"]["moves"], 0);

    let broken_fk = json!({
        "disk": "BROKEN",
        "parents": [],
        "children": [{"id": 10, "pid": 1}]
    });
    assert!(pool.sync_hosted_state(Some(&broken_fk), 3).is_err());
    assert_eq!(pool.revision(), 3);
    assert_eq!(pool.current_world().unwrap()["disk"], "B");
}

#[test]
fn hosted_sync_reconciles_alias_mutation_and_rejects_malformed_row_columns() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "seed":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins", "params": {"id": 1, "val": "one"}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
    elif op == "list":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "all", "params": {}}}}), flush=True)
        rows = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"rows": rows}}), flush=True)
"#,
        ],
    ));
    project.pass();
    let mut cfg = DoorConfig::default();
    cfg.statements.insert(
        "ins".into(),
        "INSERT INTO items (id, val) VALUES (:id, :val)".into(),
    );
    cfg.statements
        .insert("all".into(), "SELECT id, val FROM items ORDER BY id".into());
    for op in ["seed", "list"] {
        cfg.routes.insert(
            ("cart.prompt.md".into(), op.into()),
            DoorRoute {
                door: "cart".into(),
                actions: std::collections::BTreeSet::from(["sql.execute".into()]),
                ..Default::default()
            },
        );
    }
    let mut pool = DoorPool::new(
        cfg,
        "CREATE TABLE items (id INTEGER PRIMARY KEY, val TEXT NOT NULL);",
    )
    .unwrap();
    pool.bind("cart".into(), project.exec()).unwrap();
    pool.run_step_at(call("seed", Value::Null), false, 0)
        .unwrap();
    let snap = pool.current_world().unwrap();

    let mut alias_mut = snap.clone();
    alias_mut["items"] = json!([{"id": 1, "val": "one"}, {"id": 2, "val": "two"}]);
    pool.sync_hosted_state(Some(&alias_mut), 2).unwrap();
    let res = pool
        .run_step_at(call("list", Value::Null), false, 2)
        .unwrap();
    assert_eq!(
        res.result.as_ref().unwrap()["rows"]
            .as_array()
            .unwrap()
            .len(),
        2
    );

    let bad = json!({"items": [{"wrong": 1}]});
    assert!(pool.sync_hosted_state(Some(&bad), 4).is_err());
    assert_eq!(pool.revision(), 3);
    let after = pool
        .run_step_at(call("list", Value::Null), false, 3)
        .unwrap();
    assert_eq!(
        after.result.as_ref().unwrap()["rows"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
}

#[test]
fn hosted_sync_reconciles_collections_alias_and_rejects_null_table_value() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "seed":
        print(json.dumps({"id": i, "port": {"op": "collection.put", "args": {"collection": "bag", "key": "alpha", "value": {"v": 1}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins", "params": {"id": 1}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
    elif op == "del":
        print(json.dumps({"id": i, "port": {"op": "collection.delete", "args": {"collection": "bag", "key": "alpha"}}}), flush=True)
        existed = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"existed": existed}}), flush=True)
"#,
        ],
    ));
    project.pass();
    let mut cfg = DoorConfig::default();
    cfg.statements
        .insert("ins".into(), "INSERT INTO items (id) VALUES (:id)".into());
    for op in ["seed", "del"] {
        cfg.routes.insert(
            ("cart.prompt.md".into(), op.into()),
            DoorRoute {
                door: "cart".into(),
                actions: std::collections::BTreeSet::from([
                    "collection.put".into(),
                    "collection.delete".into(),
                    "sql.execute".into(),
                ]),
                ..Default::default()
            },
        );
    }
    let mut pool = DoorPool::new(cfg, "CREATE TABLE items (id INTEGER PRIMARY KEY);").unwrap();
    pool.bind("cart".into(), project.exec()).unwrap();
    pool.run_step_at(call("seed", Value::Null), false, 0)
        .unwrap();
    let snap = pool.current_world().unwrap();

    let bad = json!({"items": null});
    assert!(pool.sync_hosted_state(Some(&bad), 2).is_err());
    assert_eq!(pool.revision(), 1);

    let mut emptied = snap.clone();
    emptied["collections"]["bag"] = json!([]);
    pool.sync_hosted_state(Some(&emptied), 2).unwrap();
    let res = pool
        .run_step_at(call("del", Value::Null), false, 2)
        .unwrap();
    assert_eq!(res.result.as_ref().unwrap()["existed"], false);
}

#[test]
fn round8_world_sync_generated_columns_kv_top_level_and_collection_keys() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "seed":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins", "params": {"id": 1, "val": "abc"}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "port": {"op": "key-value.set", "args": {"key": "disk", "value": "A"}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "port": {"op": "collection.put", "args": {"collection": "bag", "key": "alpha", "value": {"v": 1}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
    elif op == "read_sql":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "sel", "params": {}}}}), flush=True)
        rows = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"rows": rows}}), flush=True)
    elif op == "get_kv":
        print(json.dumps({"id": i, "port": {"op": "key-value.get", "args": {"key": "disk"}}}), flush=True)
        val = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"disk": val}}), flush=True)
    elif op == "del_alpha":
        print(json.dumps({"id": i, "port": {"op": "collection.delete", "args": {"collection": "bag", "key": "alpha"}}}), flush=True)
        existed = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"existed": existed}}), flush=True)
"#,
        ],
    ));
    project.pass();
    let mut cfg = DoorConfig::default();
    cfg.statements.insert(
        "ins".into(),
        "INSERT INTO gen_items (id, val) VALUES (:id, :val)".into(),
    );
    cfg.statements.insert(
        "sel".into(),
        "SELECT id, val, size, v_size FROM gen_items ORDER BY id".into(),
    );
    for op in ["seed", "read_sql", "get_kv", "del_alpha"] {
        cfg.routes.insert(
            ("cart.prompt.md".into(), op.into()),
            DoorRoute {
                door: "cart".into(),
                actions: std::collections::BTreeSet::from([
                    "sql.execute".into(),
                    "key-value.set".into(),
                    "key-value.get".into(),
                    "collection.put".into(),
                    "collection.delete".into(),
                ]),
                ..Default::default()
            },
        );
    }
    let mut pool = DoorPool::new(
        cfg,
        "CREATE TABLE gen_items (id INTEGER PRIMARY KEY, val TEXT NOT NULL, size INT GENERATED ALWAYS AS (length(val)) STORED, v_size INT GENERATED ALWAYS AS (length(val) * 2) VIRTUAL);",
    )
    .unwrap();
    pool.bind("cart".into(), project.exec()).unwrap();
    // R10 P1 #2: Initial extra_world key overwritten by local `key-value.set` publishes new value at top level too.
    pool.sync_hosted_state(Some(&json!({"disk": "OLD"})), 0)
        .unwrap();
    assert_eq!(pool.current_world().unwrap()["disk"], json!("OLD"));
    pool.run_step_at(call("seed", Value::Null), false, 0)
        .unwrap();
    let snap = pool.current_world().unwrap();
    assert_eq!(snap["disk"], json!("A"));
    assert_eq!(snap["values"]["disk"], json!("A"));

    // 1. R7 P1 #5: SQLite snapshots with STORED & VIRTUAL generated columns round-trip cleanly.
    let mut gen_mut = snap.clone();
    gen_mut["gen_items"] = json!([{"id": 1, "val": "hello", "size": 5, "v_size": 10}]);
    pool.sync_hosted_state(Some(&gen_mut), 2).unwrap();
    let rows = pool
        .run_step_at(call("read_sql", Value::Null), false, 2)
        .unwrap();
    assert_eq!(
        rows.result.as_ref().unwrap()["rows"],
        json!([{"id": 1, "val": "hello", "size": 5, "v_size": 10}])
    );
    // Unknown columns still fail closed.
    let bad_col = json!({"gen_items": [{"id": 1, "val": "x", "bogus": 1}]});
    assert!(pool.sync_hosted_state(Some(&bad_col), 4).is_err());
    assert_eq!(pool.revision(), 3);

    // 2. R7 P1 #3: Hosted update to top-level KV field (`world.disk = "B"`) is honored
    // even when echoed `world.values.disk` stays `"A"`, and conflicting updates fail closed.
    let snap2 = pool.current_world().unwrap();
    let mut kv_top = snap2.clone();
    kv_top["disk"] = json!("B");
    pool.sync_hosted_state(Some(&kv_top), 4).unwrap();
    let kv_res = pool
        .run_step_at(call("get_kv", Value::Null), false, 4)
        .unwrap();
    assert_eq!(kv_res.result.as_ref().unwrap()["disk"], json!("B"));
    let snap3 = pool.current_world().unwrap();
    assert_eq!(snap3["disk"], json!("B"));
    assert_eq!(snap3["values"]["disk"], json!("B"));
    // Omitted `values` with top-level KV update also works.
    pool.sync_hosted_state(Some(&json!({"disk": "C"})), 6)
        .unwrap();
    let kv_res2 = pool
        .run_step_at(call("get_kv", Value::Null), false, 6)
        .unwrap();
    assert_eq!(kv_res2.result.as_ref().unwrap()["disk"], json!("C"));
    // Contradictory mutation of both `values.disk` and top-level `disk` fails closed.
    let mut kv_conflict = pool.current_world().unwrap();
    kv_conflict["disk"] = json!("D");
    kv_conflict["values"]["disk"] = json!("E");
    assert!(pool.sync_hosted_state(Some(&kv_conflict), 8).is_err());

    // 3. R7 P1 #4 + R11 #2: Updating `collections.bag` via array preserves existing key `"alpha"`
    // AND preserves list order [{"v": 1}, {"v": 2}].
    let mut coll_mut = pool.current_world().unwrap();
    coll_mut["collections"]["bag"] = json!([{"v": 1}, {"v": 2}]);
    pool.sync_hosted_state(Some(&coll_mut), 8).unwrap();
    assert_eq!(
        pool.current_world().unwrap()["collections"]["bag"],
        json!([{"v": 1}, {"v": 2}])
    );
    let del_res = pool
        .run_step_at(call("del_alpha", Value::Null), false, 8)
        .unwrap();
    assert_eq!(del_res.result.as_ref().unwrap()["existed"], json!(true));
    let final_world = pool.current_world().unwrap();
    assert_eq!(final_world["collections"]["bag"], json!([{"v": 2}]));
    // R11 #3: u64::MAX collection key must fail cleanly on overflow instead of looping forever.
    pool.sync_hosted_state(
        Some(&json!({"collection_entries": {"bag": {"18446744073709551615": {"v": 1}}}})),
        10,
    )
    .unwrap();
    assert!(pool
        .sync_hosted_state(
            Some(&json!({"collections": {"bag": [{"v": 1}, {"v": 2}]}})),
            11
        )
        .is_err());
}

#[test]
fn round9_collection_append_order_and_main_table_temp_shadow() {
    let project = Project::new(binding(
        "door",
        &[
            "python3",
            "-u",
            "-c",
            r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    i = req["id"]
    op = req["call"]["op"]
    if op == "append":
        print(json.dumps({"id": i, "port": {"op": "collection.append", "args": {"collection": "bag", "value": req["call"]["input"]["v"]}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "port": {"op": "collection.list", "args": {"collection": "bag"}}}), flush=True)
        items = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"items": items}}), flush=True)
    elif op == "seed_sql":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "ins", "params": {"id": 1}}}}), flush=True)
        json.loads(next(sys.stdin))
        print(json.dumps({"id": i, "result": {"ok": True}}), flush=True)
    elif op == "read_main":
        print(json.dumps({"id": i, "port": {"op": "sql.execute", "args": {"statement": "sel", "params": {}}}}), flush=True)
        rows = json.loads(next(sys.stdin))["reply"]
        print(json.dumps({"id": i, "result": {"rows": rows}}), flush=True)
"#,
        ],
    ));
    project.pass();
    let mut cfg = DoorConfig::default();
    cfg.statements.insert(
        "ins".into(),
        "INSERT INTO main.sqlitefoo (id) VALUES (:id)".into(),
    );
    cfg.statements.insert(
        "sel".into(),
        "SELECT id FROM main.sqlitefoo ORDER BY id".into(),
    );
    for op in ["append", "seed_sql", "read_main"] {
        cfg.routes.insert(
            ("cart.prompt.md".into(), op.into()),
            DoorRoute {
                door: "cart".into(),
                actions: std::collections::BTreeSet::from([
                    "collection.append".into(),
                    "collection.list".into(),
                    "sql.execute".into(),
                ]),
                ..Default::default()
            },
        );
    }
    // Seed creates both `main.sqlitefoo` AND a shadowing `TEMP TABLE sqlitefoo`.
    let mut pool = DoorPool::new(
        cfg,
        "CREATE TABLE sqlitefoo (id INTEGER PRIMARY KEY); CREATE TEMP TABLE sqlitefoo (id INTEGER PRIMARY KEY); INSERT INTO temp.sqlitefoo (id) VALUES (99);",
    )
    .unwrap();
    pool.bind("cart".into(), project.exec()).unwrap();

    // 1. R8 P1 #2: Local append "A", hosted array append "B", local append "C" -> ["A","B","C"].
    pool.run_step_at(call("append", json!({"v": "A"})), false, 0)
        .unwrap();
    let mut snap = pool.current_world().unwrap();
    snap["collections"]["bag"] = json!(["A", "B"]);
    pool.sync_hosted_state(Some(&snap), 2).unwrap();
    let after_c = pool
        .run_step_at(call("append", json!({"v": "C"})), false, 2)
        .unwrap();
    assert_eq!(
        after_c.result.as_ref().unwrap()["items"],
        json!(["A", "B", "C"])
    );
    // R9 P1 #3: Hosted array reordering ["C","A","B"] is preserved across sync and subsequent append.
    let mut snap_reord = pool.current_world().unwrap();
    snap_reord["collections"]["bag"] = json!(["C", "A", "B"]);
    pool.sync_hosted_state(Some(&snap_reord), 4).unwrap();
    assert_eq!(
        pool.current_world().unwrap()["collections"]["bag"],
        json!(["C", "A", "B"])
    );
    // R10 P1 #1: Hosted array prepend ["X","C","A","B"] preserves insertion order.
    let mut snap_pre = pool.current_world().unwrap();
    snap_pre["collections"]["bag"] = json!(["X", "C", "A", "B"]);
    pool.sync_hosted_state(Some(&snap_pre), 5).unwrap();
    assert_eq!(
        pool.current_world().unwrap()["collections"]["bag"],
        json!(["X", "C", "A", "B"])
    );

    // 2. R8 P1 #3 + R9 P1 #1 verification: Hosted SQLite sync targets `main.sqlitefoo` even when `temp.sqlitefoo` exists,
    // and honors `world.tables` updates too.
    pool.run_step_at(call("seed_sql", Value::Null), false, 5)
        .unwrap();
    let mut snap2 = pool.current_world().unwrap();
    snap2["tables"]["sqlitefoo"] = json!([{"id": 2}]);
    pool.sync_hosted_state(Some(&snap2), 7).unwrap();
    let rows = pool
        .run_step_at(call("read_main", Value::Null), false, 7)
        .unwrap();
    assert_eq!(rows.result.as_ref().unwrap()["rows"], json!([{"id": 2}]));
}
