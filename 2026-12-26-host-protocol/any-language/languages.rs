// The same shop in three languages through one host. Only `start` and `build` depend on the language.
use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs, path::{Path, PathBuf}};
use tempfile::{tempdir, TempDir};

struct Project { root: TempDir, _state: TempDir, ws: Workspace, unit: Required }
/// A real workspace: the shop's own files, a prompt, and a door binding with a passing receipt.
fn project(files: Option<&Path>, start: Vec<String>, build: Vec<String>) -> Project {
    fn copy(from: &Path, to: &Path, names: &mut Vec<PathBuf>, top: &Path) {
        for entry in fs::read_dir(from).unwrap().flatten() {
            let target = to.join(entry.file_name());
            if entry.path().is_dir() {
                fs::create_dir_all(&target).unwrap();
                copy(&entry.path(), &target, names, top);
            } else {
                fs::copy(entry.path(), &target).unwrap();
                names.push(target.strip_prefix(top).unwrap().to_owned());
            }
        }
    }
    let (root, state) = (tempdir().unwrap(), tempdir().unwrap());
    let mut owned = vec![];
    if let Some(files) = files { copy(files, root.path(), &mut owned, root.path()); }
    let start = start.into_iter().map(|s| s.replace("{project}", root.path().to_str().unwrap())).collect();
    let binding = Binding { kind: "door".into(), start, build, env: ["PATH", "HOME", "CARGO_HOME", "RUSTUP_HOME"].map(String::from).to_vec() };
    for (name, text) in [("app.prompt.md", "shop".into()), ("source", "v1".into()), ("pdd.json", serde_json::to_string(&binding).unwrap())] {
        fs::write(root.path().join(name), text).unwrap();
    }
    owned.push("source".into());
    let ws = Workspace::at(root.path(), state.path(), BTreeMap::from([("shop".into(), binding)])).unwrap();
    let owned = owned.into_iter().map(|p| p.to_str().unwrap().to_owned().into()).collect();
    let unit = Unit::new(Some("app.prompt.md".into()), Default::default(), owned, ["pdd.json".into()].into());
    let snapshot = unit.capture(root.path()).unwrap();
    ws.record_pass("shop", &snapshot, Origin::LocalPddBuild).unwrap();
    Project { root, _state: state, ws, unit: Required { stem: "shop".into(), snapshot, policy: Policy::default() } }
}
impl Project {
    /// The host builds with the setup, starts the program, and sends the same setup as the first frame.
    fn open(&self, setup: Option<&DoorSetup>) -> std::io::Result<Executor> {
        match setup {
            Some(setup) => Executor::verified((self.ws.clone(), setup.clone()), vec![self.unit.clone()]),
            None => Executor::verified(self.ws.clone(), vec![self.unit.clone()]),
        }
    }
}
fn prompt(module: &str) -> String {
    format!("prompts/{module}.prompt.md")
}
/// Module, operation, the program that answers it, and what it may call.
type Route<'a> = (&'a str, &'a str, &'a str, &'a [(&'a str, &'a str)]);
fn host(doors: Vec<(&str, Executor)>, routes: &[Route], tea: i64) -> DoorPool {
    let grants = DbGrants { read: true, write: true };
    let mut config = DoorConfig { local_test_mode: true, record: true, ..Default::default() };
    for (module, op, door, invokes) in routes {
        config.routes.insert((prompt(module), op.to_string()), DoorRoute {
            door: door.to_string(),
            invokes: invokes.iter().map(|(m, o)| (prompt(m), o.to_string())).collect(),
            actions: ["sql.local_query".to_string()].into(),
            errors: ["OUT_OF_STOCK".to_string()].into(),
            db_grants: BTreeMap::from([("shop".into(), grants)]),
        });
    }
    let seed = format!("create table items(sku text primary key, stock integer); insert into items values('tea',{tea}),('milk',0);");
    config.databases.insert("shop".into(), DatabaseResource { seed, grants, ..Default::default() });
    let mut pool = DoorPool::new(config, "").unwrap();
    for (name, door) in doors { pool.bind(name.into(), door).unwrap(); }
    pool
}
/// The answer or the expected error, and the tea that is left.
fn ask(pool: &mut DoorPool, module: &str, op: &str, input: Value) -> String {
    match pool.turn(Call { prompt: prompt(module), op: op.into(), input }, false) {
        Err(stopped) => format!("stops: {stopped}"),
        Ok(check) => {
            let answer = check.error.map_or_else(|| check.result.get("total").unwrap_or(&check.result).to_string(), |e| e.code);
            let tables = check.recording.unwrap().after_tables;
            let tea = tables["shop"]["items"].iter().find(|row| row["sku"] == "tea").unwrap()["stock"].clone();
            format!("{}, {tea} left", answer.trim_end_matches(".0"))
        }
    }
}

fn shop_in(language: &str) {
    let here = PathBuf::from(std::env::var("TRIAL").unwrap());
    let setups: Value = serde_json::from_slice(&fs::read(std::env::var("SETUPS").unwrap()).unwrap()).unwrap();
    let setup = |name: &str| -> DoorSetup { serde_json::from_value(setups[language][name].clone()).unwrap() };
    let words = |line: String| line.split(' ').map(String::from).collect::<Vec<_>>();
    let here = here.display();
    let (start, build) = match language {
        "javascript" => (format!("node {here}/adapters/javascript.mjs {{project}}"), vec![]),
        "python" => (format!("python3 {here}/adapters/python.py {{project}}"), vec![]),
        _ => ("target/pdd-door/target/debug/pdd_door".into(), vec![std::env::var("RUST_ADAPTER").unwrap()]),
    };
    let shop = project(Some(&PathBuf::from(format!("{here}/shops/{language}"))), words(start), build);
    let hosted = |mode: &str| project(None, words(format!("python3 {here}/hosted_stand_in.py {mode}")), vec![]);
    let (plain, tax, coupon, stockroom) = (hosted("plain"), hosted("tax"), hosted("coupon"), hosted("stockroom"));

    let mut failed = 0;
    let mut show = |name: &str, got: String, want: &str| {
        failed += usize::from(got != want);
        println!("{} {language:10} {name}: {got}{}", if got == want { "ok  " } else { "FAIL" }, if got == want { String::new() } else { format!("   wanted {want}") });
    };
    let line = |sku: &str, qty: i64| json!({"sku": sku, "qty": qty, "price": 7});
    let cart = |lines: Vec<Value>| json!({"cart": {"lines": lines}});

    // Everything is ordinary code. A checkout prompt calls it.
    let code = setup("code");
    for (stock, want) in [(3, "14, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = host(vec![("prompt", plain.open(None).unwrap()), ("shop", shop.open(Some(&code)).unwrap())], &[
            ("checkout", "checkout", "prompt", &[("inventory", "reserve"), ("pricing", "quote")]),
            ("inventory", "reserve", "shop", &[]), ("pricing", "quote", "shop", &[])], stock);
        show(&format!("a prompt calls code, {stock} in stock"), ask(&mut pool, "checkout", "checkout", cart(vec![line("tea", 2)])), want);
    }
    let mut pool = host(vec![("prompt", stockroom.open(None).unwrap()), ("shop", shop.open(Some(&code)).unwrap())], &[
        ("checkout", "checkout", "prompt", &[("stockroom", "take")]), ("stockroom", "take", "shop", &[])], 1);
    show("code raises its own OutOfStock to a prompt", ask(&mut pool, "checkout", "checkout", cart(vec![line("tea", 2)])), "OUT_OF_STOCK, 1 left");
    let mut pool = host(vec![("shop", shop.open(Some(&code)).unwrap())], &[("checkout", "checkout", "shop", &[])], 3);
    show("code takes tea, then finds no milk", ask(&mut pool, "checkout", "checkout", cart(vec![line("tea", 2), line("milk", 1)])), "OUT_OF_STOCK, 1 left");

    // Nothing in the project changes. Only pricing and the stockroom are prompts now.
    let mixed = setup("mixed");
    for (stock, want) in [(3, "12.6, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = host(vec![("prompt", plain.open(None).unwrap()), ("shop", shop.open(Some(&mixed)).unwrap())], &[
            ("checkout", "checkout", "shop", &[("pricing", "quote")]), ("pricing", "quote", "prompt", &[])], stock);
        show(&format!("code calls a prompt, {stock} in stock"), ask(&mut pool, "checkout", "checkout", cart(vec![line("tea", 2)])), want);
    }
    let mut pool = host(vec![("prompt", tax.open(None).unwrap()), ("shop", shop.open(Some(&mixed)).unwrap())], &[
        ("checkout", "checkout", "shop", &[("pricing", "quote")]), ("pricing", "quote", "prompt", &[("tax", "rate")]), ("tax", "rate", "shop", &[])], 3);
    show("code calls a prompt that calls the same program", ask(&mut pool, "checkout", "checkout", cart(vec![line("tea", 2)])), "21, 1 left");
    // The shop and the prompt both redeem one coupon, which the module remembers. 14 less 3 is 11.
    for (name, coupon_door, want) in [("one program per case", "shop", "11, 3 left"), ("one program per module, which is wrong", "other", "8, 3 left")] {
        let mut pool = host(vec![("prompt", coupon.open(None).unwrap()), ("shop", shop.open(Some(&mixed)).unwrap()), ("other", shop.open(Some(&mixed)).unwrap())], &[
            ("basket", "discounted", "shop", &[("pricing", "quote")]), ("pricing", "quote", "prompt", &[("coupon", "redeem")]), ("coupon", "redeem", coupon_door, &[])], 3);
        show(&format!("both sides redeem one coupon, {name}"), ask(&mut pool, "basket", "discounted", json!({"lines": [line("tea", 2)]})), want);
    }
    let lines = json!({"lines": [line("tea", 1), line("coffee", 1)]});
    let fill: &[Route] = &[("basket", "fill", "shop", &[("stockroom", "take")]), ("stockroom", "take", "prompt", &[])];
    let mut pool = host(vec![("prompt", plain.open(None).unwrap()), ("shop", shop.open(Some(&mixed)).unwrap())], fill, 3);
    show("code catches OutOfStock from a prompt", ask(&mut pool, "basket", "fill", lines.clone()), "[\"coffee\"], 3 left");
    // The same without the error's type in the setup.
    let got = match shop.open(Some(&setup("untyped"))) {
        Err(stopped) => format!("stops: {stopped}"),
        Ok(program) => ask(&mut host(vec![("prompt", plain.open(None).unwrap()), ("shop", program)], fill, 3), "basket", "fill", lines),
    };
    show("the same with only the error's code, which stops", got, if language == "rust" { "stops: build-failed" } else { "OUT_OF_STOCK, 3 left" });
    assert!(shop.root.path().join("source").exists());
    assert_eq!(failed, 0);
}
#[test]
fn javascript() { shop_in("javascript") }
#[test]
fn python() { shop_in("python") }
#[test]
fn rust() { shop_in("rust") }
