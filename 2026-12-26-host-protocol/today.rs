// What the host at 8cf49610ab does today. It prints and never fails. Run it without the patches:
// cp today.rs crates/pdd-runtime/tests/ && cargo test -q -p pdd-runtime --test today -- --nocapture
use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use rusqlite::Connection;
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs};
use tempfile::{tempdir, TempDir};

struct Project { root: TempDir, _state: TempDir, ws: Workspace, unit: Required }
fn project(start: &[&str], build: &[&str]) -> Project {
    let words = |line: &[&str]| line.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let (root, state) = (tempdir().unwrap(), tempdir().unwrap());
    let binding = Binding { kind: "door".into(), start: words(start), build: words(build), env: vec![] };
    for (name, text) in [("app.prompt.md", "shop".into()), ("source", "v1".into()), ("pdd.json", serde_json::to_string(&binding).unwrap())] {
        fs::write(root.path().join(name), text).unwrap();
    }
    let ws = Workspace::at(root.path(), state.path(), BTreeMap::from([("shop".into(), binding)])).unwrap();
    let unit = Unit::new(Some("app.prompt.md".into()), Default::default(), ["source".into()].into(), ["pdd.json".into()].into());
    let snapshot = unit.capture(root.path()).unwrap();
    ws.record_pass("shop", &snapshot, Origin::LocalPddBuild).unwrap();
    Project { root, _state: state, ws, unit: Required { stem: "shop".into(), snapshot, policy: Policy::default() } }
}
impl Project { fn open(&self) -> Executor { Executor::verified(self.ws.clone(), vec![self.unit.clone()]).unwrap() } }
fn call(op: &str, input: Value) -> Call { Call { prompt: "app.prompt.md".into(), op: op.into(), input } }
fn host(database: DatabaseResource, fixed_time: Option<&str>) -> DoorPool {
    let grants = DbGrants { read: true, write: true };
    let mut config = DoorConfig { local_test_mode: true, record: true, fixed_time: fixed_time.map(String::from), ..Default::default() };
    config.databases.insert("shop".into(), DatabaseResource { grants, ..database });
    for (op, invokes) in [("reserve", None), ("sql", None), ("total", Some("quote")), ("redeem", None)] {
        config.routes.insert(("app.prompt.md".into(), op.into()), DoorRoute {
            door: "app".into(),
            invokes: invokes.map(|op| ("prompt.prompt.md".to_string(), op.to_string())).into_iter().collect(),
            actions: ["sql.local_query".to_string()].into(),
            errors: ["OUT_OF_STOCK".to_string()].into(),
            db_grants: BTreeMap::from([("shop".into(), grants)]),
        });
    }
    config.routes.insert(("prompt.prompt.md".into(), "quote".into()), DoorRoute {
        door: "prompt".into(), invokes: [("app.prompt.md".to_string(), "redeem".to_string())].into(), ..Default::default()
    });
    DoorPool::new(config, "").unwrap()
}
const APP: &str = r#"
import sys, json
def read(): return json.loads(next(sys.stdin))
def send(**f): print(json.dumps(f), flush=True)
frame = read()
if "setup" in frame: send(setup_ok=True); frame = read()
def ask(kind, payload):
    send(id=i, **{kind: payload}); answer = read()
    return answer.get("reply", answer.get("invoke_result"))
def sql(text, params=[]): return ask("port", dict(op="sql.local_query", args=dict(resource="shop", sql=text, params=params)))
while True:
    i, op, given = frame["id"], frame["call"]["op"], frame["call"]["input"]
    if op == "sql": send(id=i, result=sql(*given))
    elif op == "redeem": send(id=i, result=3)
    elif op == "total": send(id=i, result=ask("invoke", dict(prompt="prompt.prompt.md", op="quote", input=given)))
    else:
        for sku, qty in given:
            if not sql("update items set stock = stock - ? where sku = ? and stock >= ?", [qty, sku, qty])["affectedRows"]:
                send(id=i, error=dict(code="OUT_OF_STOCK")); break
        else: send(id=i, result="reserved")
    frame = read()
"#;
const PROMPT: &str = r#"
import sys, json
def read(): return json.loads(next(sys.stdin))
def send(**f): print(json.dumps(f), flush=True)
read(); send(setup_ok=True); frame = read(); i = frame["id"]
send(id=i, invoke=dict(prompt="app.prompt.md", op="redeem", input=None))
send(id=i, result=frame["call"]["input"] - read()["invoke_result"])
"#;
const STOCK: &str = "create table items(sku text primary key, stock integer); insert into items values('tea',3),('milk',0);";

#[test]
fn today() {
    let (app, prompt) = (project(&["python3", "-c", APP], &[]), project(&["python3", "-c", PROMPT], &[]));
    let stock = || DatabaseResource { seed: STOCK.into(), ..Default::default() };
    let open = |mut pool: DoorPool| { pool.bind("app".into(), app.open()).unwrap(); pool };

    let mut pool = open(host(stock(), None));
    pool.bind("prompt".into(), prompt.open()).unwrap();
    println!("1. Code calls a prompt that calls the same program: {:?}", pool.run(call("total", json!(14)), false).map(|c| c.result).map_err(|e| e.to_string()));

    let old = project(&["python3", "-c", "import sys, json\nfor line in sys.stdin:\n    f = json.loads(line)\n    assert 'call' in f\n    print(json.dumps(dict(id=f['id'], result='ok')), flush=True)"], &[]);
    let mut pool = host(stock(), None);
    pool.bind("app".into(), old.open()).unwrap();
    println!("2a. A program that knows only calls, with no setup configured: {:?}", pool.run(call("redeem", Value::Null), false).map(|c| c.result).map_err(|e| e.to_string()));
    let rust = project(&["python3", "door.py"], &["sh", "build.sh"]);
    fs::write(rust.root.path().join("build.sh"), "touch door.py; env | grep -c -i setup >> build.log; true").unwrap();
    for pricing in ["code", "prompt"] {
        let program = rust.open();
        let mut setup = DoorSetup::default();
        if pricing == "prompt" {
            setup.substitutions.insert("crate::pricing".into(), Substitution { kind: "prompt".into(), prompt: Some("prompts/pricing.prompt.md".into()), resource: None });
        }
        host(stock(), None).bind_with_setup("app".into(), program, setup).unwrap();
        let log = fs::read_to_string(rust.root.path().join("build.log")).unwrap();
        println!("2b. Pricing is {pricing}: {} build so far, and it saw {} setup variables", log.lines().count(), log.lines().last().unwrap());
    }

    let mut pool = open(host(stock(), None));
    let refused = pool.run(call("reserve", json!([["tea", 2], ["milk", 1]])), false);
    println!("3a. Take two teas, then find no milk: {:?}", refused.map(|c| c.recording.is_some()).map_err(|e| e.to_string()));
    println!("3b. Stock afterwards. On its own, the code leaves one tea: {}", pool.run(call("sql", json!(["select sku, stock from items where sku = 'tea'"])), false).unwrap().result["rows"]);
    let case = open(host(stock(), None)).run_case(vec![call("reserve", json!([["milk", 1]])), call("reserve", json!([["tea", 1]]))], false);
    println!("3c. A case whose first step expects OUT_OF_STOCK: {:?}", case.map(|c| c.steps.len()).map_err(|e| e.to_string()));

    let dir = tempdir().unwrap();
    let source = dir.path().join("shop.sqlite");
    let live = Connection::open(&source).unwrap();
    live.execute_batch("pragma journal_mode = wal; create table orders(id integer primary key, state text, created_at text default current_timestamp); pragma wal_checkpoint; insert into orders(state) values('old');").unwrap();
    let mut pool = open(host(DatabaseResource { source_path: Some(source), ..Default::default() }, Some("2026-01-15T12:00:00Z")));
    let mut sql = |text: &str| pool.run(call("sql", json!([text])), false).unwrap().result;
    println!("4a. A copied database with one order: {}", sql("select count(*) as orders from orders")["rows"]);
    sql("insert into orders(state) values('new')");
    println!("4b. The time of a new order. The fixed time is 2026-01-15 12:00:00: {}", sql("select created_at from orders where state = 'new'")["rows"]);
    sql("insert into orders(state) values('newer')");
    println!("5. Orders 1 and 2, read as `select a.id, b.id`: {}", sql("select a.id, b.id from orders a join orders b on b.id = a.id + 1")["rows"]);
}
