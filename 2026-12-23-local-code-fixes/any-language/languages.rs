// The same shop in three languages through the unchanged host. Nothing here depends on the language.
use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs};
use tempfile::tempdir;

fn open(start: &Value) -> Executor {
    let binding = Binding {
        kind: "door".into(),
        start: serde_json::from_value(start.clone()).unwrap(),
        build: vec![],
        env: vec![],
    };
    let root = Box::leak(Box::new(tempdir().unwrap()));
    let state = Box::leak(Box::new(tempdir().unwrap()));
    fs::write(root.path().join("app.prompt.md"), "shop").unwrap();
    fs::write(root.path().join("source"), "v1").unwrap();
    fs::write(root.path().join("pdd.json"), serde_json::to_vec(&binding).unwrap()).unwrap();
    let ws = Workspace::at(root.path(), state.path(), BTreeMap::from([("shop".into(), binding)])).unwrap();
    let unit = Unit::new(Some("app.prompt.md".into()), Default::default(), ["source".into()].into(), ["pdd.json".into()].into());
    let snapshot = unit.capture(root.path()).unwrap();
    ws.record_pass("shop", &snapshot, Origin::LocalPddBuild).unwrap();
    Executor::verified(ws, vec![Required { stem: "shop".into(), snapshot, policy: Policy::default() }]).unwrap()
}
fn prompt(module: &str) -> String {
    format!("prompts/{module}.prompt.md")
}
/// `routes` says which side answers each module: `local` is the project's code, `hosted` is a prompt.
fn host(doors: &[(&str, &Value)], routes: &[(&str, &str, &str, &[(&str, &str)])], stock: i64) -> DoorPool {
    let mut config = DoorConfig::default();
    for (module, op, door, invokes) in routes {
        config.routes.insert((prompt(module), op.to_string()), DoorRoute {
            door: door.to_string(),
            invokes: invokes.iter().map(|(m, o)| (prompt(m), o.to_string())).collect(),
            actions: ["sql.execute".to_string()].into(),
            errors: ["OUT_OF_STOCK".to_string()].into(),
        });
    }
    for sql in ["select stock from items where sku = ?", "update items set stock = stock - ? where sku = ?"] {
        config.statements.insert(format!("sql-{}", &hex::encode(Sha256::digest(sql))[..16]), sql.into());
    }
    config.statements.insert("stock".into(), "select stock from items".into());
    let seed = format!("create table items(sku text primary key, stock integer); insert into items values('tea',{stock});");
    let mut pool = DoorPool::new(config, &seed).unwrap();
    for (name, start) in doors {
        pool.bind(name.to_string(), open(start)).unwrap();
    }
    pool
}
fn ask(pool: &mut DoorPool, module: &str, op: &str, input: Value) -> Result<Value, String> {
    pool.run(Call { prompt: prompt(module), op: op.into(), input }, false).map(|c| c.result).map_err(|e| e.to_string())
}

#[test]
fn one_host_for_every_language() {
    let trial: Value = serde_json::from_slice(&fs::read(std::env::var("TRIAL").unwrap()).unwrap()).unwrap();
    let cart = json!({"cart": {"lines": [{"sku": "tea", "qty": 2, "price": 7}]}});
    let hosted = &trial["hosted"];
    let mut failed = 0;
    let mut show = |name: String, got: String, want: &str| {
        let ok = got == want;
        failed += usize::from(!ok);
        println!("{} {name}: {got}{}", if ok { "ok  " } else { "FAIL" }, if ok { String::new() } else { format!("   wanted {want}") });
    };
    let sum = |r: Result<Value, String>| match r {
        Ok(v) => format!("total {}", v["total"].as_f64().unwrap()),
        Err(e) => e,
    };
    for lang in ["javascript", "python", "rust"] {
        let (code, mixed) = (&trial[lang]["code"], &trial[lang]["mixed"]);
        for stock in [3, 1] {
            // The checkout prompt calls inventory and pricing, which are still ordinary code.
            let mut pool = host(&[("hosted", hosted), ("local", code)], &[
                ("checkout", "checkout", "hosted", &[("inventory", "reserve"), ("pricing", "quote")]),
                ("inventory", "reserve", "local", &[]), ("pricing", "quote", "local", &[]), ("stock", "stock", "hosted", &[]),
            ], stock);
            let total = sum(ask(&mut pool, "checkout", "checkout", cart.clone()));
            let left = ask(&mut pool, "stock", "stock", json!({})).unwrap();
            show(format!("{lang:10} prompt calls code, {stock} in stock"), format!("{total}, {left} left"),
                if stock == 3 { "total 14, 1 left" } else { "OUT_OF_STOCK, 1 left" });

            // The unmodified checkout code calls pricing, which is now a prompt that gives 10% off.
            let mut pool = host(&[("hosted", hosted), ("local", mixed)], &[
                ("checkout", "checkout", "local", &[("pricing", "quote")]),
                ("pricing", "quote", "hosted", &[]), ("stock", "stock", "hosted", &[]),
            ], stock);
            let total = sum(ask(&mut pool, "checkout", "checkout", cart.clone()));
            let left = ask(&mut pool, "stock", "stock", json!({})).unwrap();
            show(format!("{lang:10} code calls prompt, {stock} in stock"), format!("{total}, {left} left"),
                if stock == 3 { "total 12.6, 1 left" } else { "OUT_OF_STOCK, 1 left" });
        }
        // Code calls a prompt that calls code. First with one local program, then with one per module.
        for (label, tax_door, want) in [("one program", "local", ""), ("one program per module", "tax", "total 21, 1 left")] {
            let mut pool = host(&[("hosted", &trial["hosted_tax"]), ("local", mixed), ("tax", mixed)], &[
                ("checkout", "checkout", "local", &[("pricing", "quote")]),
                ("pricing", "quote", "hosted", &[("tax", "rate")]), ("tax", "rate", tax_door, &[]), ("stock", "stock", "hosted", &[]),
            ], 3);
            let total = sum(ask(&mut pool, "checkout", "checkout", cart.clone()));
            let left = ask(&mut pool, "stock", "stock", json!({})).map_or_else(|e| e, |v| format!("{v} left"));
            let got = format!("{total}, {left}");
            if want.is_empty() { println!("info {lang:10} code calls prompt calls code, {label}: {got}"); }
            else { show(format!("{lang:10} code calls prompt calls code, {label}"), got, want); }
        }
    }
    assert_eq!(failed, 0);
}
