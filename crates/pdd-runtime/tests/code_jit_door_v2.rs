// Prompt: prompts/cli/code-space-jit.prompt.md

use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use rusqlite::Connection;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    time::Duration,
};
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

struct DoorProject {
    _root: TempDir,
    _state: TempDir,
    ws: Workspace,
    required: Required,
}

impl DoorProject {
    fn new(args: &[&str]) -> Self {
        let root = tempdir().unwrap();
        let state = tempdir().unwrap();
        fs::write(root.path().join("app.prompt.md"), "door v2").unwrap();
        fs::write(root.path().join("source"), "v1").unwrap();
        let b = binding("door", args);
        fs::write(
            root.path().join("pdd.json"),
            serde_json::to_vec(&b).unwrap(),
        )
        .unwrap();
        let ws = Workspace::at(
            root.path(),
            state.path(),
            BTreeMap::from([("unit".into(), b)]),
        )
        .unwrap();
        let unit = Unit::new(
            Some("app.prompt.md".into()),
            Default::default(),
            ["source".into()].into(),
            ["pdd.json".into()].into(),
        );
        let snapshot = unit.capture(root.path()).unwrap();
        ws.record_pass("unit", &snapshot, Origin::LocalPddBuild)
            .unwrap();
        let required = Required {
            stem: "unit".into(),
            snapshot,
            policy: Policy::default(),
        };
        Self {
            _root: root,
            _state: state,
            ws,
            required,
        }
    }

    fn rebind(&mut self, b: Binding) {
        let bytes = serde_json::to_vec(&b).unwrap();
        fs::write(self._root.path().join("pdd.json"), bytes).unwrap();
        let bindings = BTreeMap::from([("unit".into(), b)]);
        self.ws = Workspace::at(self._root.path(), self._state.path(), bindings).unwrap();
        self.required.snapshot = self
            .required
            .snapshot
            .unit()
            .capture(self._root.path())
            .unwrap();
        self.ws
            .record_pass("unit", &self.required.snapshot, Origin::LocalPddBuild)
            .unwrap();
    }

    fn exec(&self) -> Executor {
        Executor::verified(self.ws.clone(), vec![self.required.clone()]).unwrap()
    }
}

fn js_door(module: &Path) -> DoorProject {
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
    let file_name = module.file_name().unwrap().to_str().unwrap().to_owned();
    let proj = DoorProject::new(&["node", runner.to_str().unwrap(), &file_name]);
    fs::copy(module, proj._root.path().join(&file_name)).unwrap();
    proj
}

fn copy_tree(src: &Path, dst: &Path) {
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        let target = dst.join(entry.file_name());
        if path.is_dir() {
            fs::create_dir_all(&target).unwrap();
            copy_tree(&path, &target);
        } else {
            fs::copy(&path, &target).unwrap();
        }
    }
}

fn js_door_tree(tree_root: &Path, rel_entry: &str) -> DoorProject {
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
    let proj = DoorProject::new(&["node", runner.to_str().unwrap(), rel_entry]);
    copy_tree(tree_root, proj._root.path());
    proj
}

fn sha256_file(path: &Path) -> String {
    let bytes = fs::read(path).unwrap();
    hex::encode(Sha256::digest(&bytes))
}

#[test]
fn setup_frame_metadata_file_hashes_and_ack_validation() {
    let tmp = tempdir().unwrap();
    let src_dir = tmp.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();
    let cart_path = src_dir.join("cart.mjs");
    let tax_path = src_dir.join("tax.mjs");
    fs::write(
        &cart_path,
        r#"
export async function checkout(input, ports) {
  return {
    input,
    file: ports.setup?.file,
    exportName: ports.setup?.export,
    params: ports.setup?.params,
    imports: ports.setup?.imports,
    substitutions: ports.setup?.substitutions,
    fixedTime: ports.setup?.fixed_time,
    record: ports.setup?.record,
  };
}
"#,
    )
    .unwrap();
    fs::write(&tax_path, "export const rate = 0.1;\n").unwrap();

    let mut cfg = DoorConfig {
        fixed_time: Some("2026-01-15T12:00:00Z".into()),
        record: false,
        ..Default::default()
    };
    cfg.routes.insert(
        ("cart.prompt.md".into(), "checkout".into()),
        DoorRoute {
            door: "cart".into(),
            ..Default::default()
        },
    );

    let setup = DoorSetup {
        file: Some("src/cart.mjs".into()),
        export: Some("checkout".into()),
        params: words(&["cart", "coupon"]),
        imports: BTreeMap::from([("./tax".into(), "src/tax.mjs".into())]),
        substitutions: BTreeMap::from([
            (
                "./tax".into(),
                Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/tax.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                },
            ),
            (
                "./db".into(),
                Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("orders".into()),
                    ..Default::default()
                },
            ),
        ]),
        file_hashes: Some(BTreeMap::from([
            ("src/cart.mjs".into(), sha256_file(&cart_path)),
            ("src/tax.mjs".into(), sha256_file(&tax_path)),
        ])),
        fixed_time: None, // inherits from DoorConfig
        record: false,
        declared_errors: Vec::new(),
        ..Default::default()
    };

    let proj = js_door_tree(tmp.path(), "src/cart.mjs");
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind_with_setup("cart".into(), proj.exec(), setup.clone())
        .unwrap();

    let check = pool
        .run(
            Call {
                prompt: "cart.prompt.md".into(),
                op: "checkout".into(),
                input: json!({"sku": "latte"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check.result["file"], "src/cart.mjs");
    assert_eq!(check.result["exportName"], "checkout");
    assert_eq!(check.result["params"], json!(["cart", "coupon"]));
    assert_eq!(check.result["imports"]["./tax"], "src/tax.mjs");
    assert_eq!(
        check.result["substitutions"]["./db"],
        json!({"kind": "database", "resource": "orders"})
    );
    assert_eq!(check.result["fixedTime"], "2026-01-15T12:00:00Z");
    assert_eq!(check.result["record"], false);
    assert!(check.recording.is_none());

    // Tampered file hash is rejected cleanly before any call runs.
    let mut bad_setup = setup;
    bad_setup
        .file_hashes
        .as_mut()
        .unwrap()
        .insert("src/tax.mjs".into(), "0".repeat(64));
    let mut cfg2 = DoorConfig::default();
    cfg2.routes.insert(
        ("cart.prompt.md".into(), "checkout".into()),
        DoorRoute {
            door: "cart".into(),
            ..Default::default()
        },
    );
    let mut pool2 = DoorPool::new(cfg2, "").unwrap();
    pool2
        .bind_with_setup("cart".into(), proj.exec(), bad_setup)
        .unwrap();
    assert_eq!(
        pool2
            .run(
                Call {
                    prompt: "cart.prompt.md".into(),
                    op: "checkout".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err()
            .to_string(),
        "door-hash-mismatch"
    );

    // Backwards-compatible {"ready": true} ack is accepted; {"setup_ok": false} is rejected.
    let ready_py = DoorProject::new(&[
        "python3",
        "-u",
        "-c",
        r#"
import sys, json
setup = json.loads(next(sys.stdin))
assert "setup" in setup
print(json.dumps({"ready": True}), flush=True)
call = json.loads(next(sys.stdin))
print(json.dumps({"id": call["id"], "result": "ok"}), flush=True)
"#,
    ]);
    let mut cfg3 = DoorConfig::default();
    cfg3.routes.insert(
        ("cart.prompt.md".into(), "checkout".into()),
        DoorRoute {
            door: "cart".into(),
            ..Default::default()
        },
    );
    let mut pool3 = DoorPool::new(cfg3, "").unwrap();
    pool3
        .bind_with_setup("cart".into(), ready_py.exec(), DoorSetup::default())
        .unwrap();
    assert_eq!(
        pool3
            .run(
                Call {
                    prompt: "cart.prompt.md".into(),
                    op: "checkout".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap()
            .result,
        "ok"
    );

    let bad_ack_py = DoorProject::new(&[
        "python3",
        "-u",
        "-c",
        r#"import sys; next(sys.stdin); print('{"setup_ok":false}', flush=True)"#,
    ]);
    let mut cfg4 = DoorConfig::default();
    cfg4.routes.insert(
        ("cart.prompt.md".into(), "checkout".into()),
        DoorRoute {
            door: "cart".into(),
            ..Default::default()
        },
    );
    let mut pool4 = DoorPool::new(cfg4, "").unwrap();
    pool4
        .bind_with_setup("cart".into(), bad_ack_py.exec(), DoorSetup::default())
        .unwrap();
    assert_eq!(
        pool4
            .run(
                Call {
                    prompt: "cart.prompt.md".into(),
                    op: "checkout".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap_err()
            .to_string(),
        "door-invalid-frame"
    );
}

#[test]
fn multi_db_named_resources_and_local_sql_grants_with_isolated_copy() {
    let tmp = tempdir().unwrap();
    // Create a real source SQLite file on disk to prove the Host copies it and never mutates it.
    let source_db_path = tmp.path().join("orders-source.sqlite");
    {
        let conn = Connection::open(&source_db_path).unwrap();
        conn.execute_batch(
            "CREATE TABLE orders (id INTEGER PRIMARY KEY, sku TEXT NOT NULL, qty INTEGER NOT NULL);
             INSERT INTO orders (id, sku, qty) VALUES (1, 'seed-sku', 2);",
        )
        .unwrap();
    }

    let mod_path = tmp.path().join("store.mjs");
    fs::write(
        &mod_path,
        r#"
export async function run_query(input, ports) {
  return ports.call(input.action, input.args);
}
export async function buy(input, ports) {
  const stock = await ports.call('sql.local_query', {
    resource: 'inventory',
    sql: 'SELECT qty FROM stock WHERE sku = ?',
    params: [input.sku],
  });
  await ports.call('sql.local_query', {
    resource: 'orders',
    sql: 'INSERT INTO orders (id, sku, qty) VALUES (?, ?, ?)',
    params: [input.id, input.sku, input.qty],
  });
  const listed = await ports.call('sql.execute', {
    resource: 'orders',
    statement: 'list_orders',
    params: [],
  });
  return { stock, listed };
}
"#,
    )
    .unwrap();

    let make_config = |local_test_mode: bool| {
        let mut cfg = DoorConfig {
            local_test_mode,
            ..Default::default()
        };
        cfg.databases.insert(
            "orders".into(),
            DatabaseResource {
                seed: String::new(),
                source_path: Some(source_db_path.clone()),
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        cfg.databases.insert(
            "inventory".into(),
            DatabaseResource {
                seed: "CREATE TABLE stock (sku TEXT PRIMARY KEY, qty INTEGER NOT NULL);
                       INSERT INTO stock (sku, qty) VALUES ('latte', 5);"
                    .into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: false,
                },
            },
        );
        cfg.statements.insert(
            "list_orders".into(),
            "SELECT id, sku, qty FROM orders ORDER BY id".into(),
        );
        cfg.statements.insert(
            "mutate_stock".into(),
            "UPDATE stock SET qty = ? WHERE sku = ?".into(),
        );
        let route = DoorRoute {
            door: "store".into(),
            actions: BTreeSet::from(["sql.execute".into(), "sql.local_query".into()]),
            db_grants: BTreeMap::from([
                (
                    "orders".into(),
                    DbGrants {
                        read: true,
                        write: true,
                    },
                ),
                (
                    "inventory".into(),
                    DbGrants {
                        read: true,
                        write: false,
                    },
                ),
            ]),
            ..Default::default()
        };
        cfg.routes
            .insert(("store.prompt.md".into(), "buy".into()), route.clone());
        cfg.routes
            .insert(("store.prompt.md".into(), "run_query".into()), route);
        cfg
    };

    let proj = js_door(&mod_path);
    let mut pool = DoorPool::new(make_config(true), "").unwrap();
    pool.bind("store".into(), proj.exec()).unwrap();

    // Multi-DB read on inventory + write on orders + named sql.execute on orders works!
    let res = pool
        .run(
            Call {
                prompt: "store.prompt.md".into(),
                op: "buy".into(),
                input: json!({"id": 2, "sku": "latte", "qty": 1}),
            },
            false,
        )
        .unwrap();
    assert_eq!(
        res.result["stock"],
        json!({"columns": ["qty"], "rows": [[5]], "rowCount": 1, "affectedRows": 0, "lastInsertId": null})
    );
    assert_eq!(
        res.result["listed"],
        json!([
            {"id": 1, "sku": "seed-sku", "qty": 2},
            {"id": 2, "sku": "latte", "qty": 1}
        ])
    );

    // Original source SQLite file on disk MUST remain completely untouched!
    {
        let orig = Connection::open(&source_db_path).unwrap();
        let count: i64 = orig
            .query_row("SELECT COUNT(*) FROM orders", [], |r| r.get(0))
            .unwrap();
        assert_eq!(count, 1, "source SQLite file must never be mutated");
    }

    // Read-only grant on inventory refuses writes via sql.local_query AND sql.execute.
    for (action, args, expected) in [
        (
            "sql.local_query",
            json!({"resource": "inventory", "sql": "UPDATE stock SET qty = ? WHERE sku = ?", "params": [0, "latte"]}),
            "door-sql-grant-denied",
        ),
        (
            "sql.execute",
            json!({"resource": "inventory", "statement": "mutate_stock", "params": [0, "latte"]}),
            "door-sql-grant-denied",
        ),
        (
            "sql.local_query",
            json!({"resource": "unknown_db", "sql": "SELECT 1", "params": []}),
            "door-resource-denied",
        ),
        (
            "sql.execute",
            json!({"resource": "unknown_db", "statement": "list_orders", "params": []}),
            "door-resource-denied",
        ),
        (
            "sql.local_query",
            json!({"resource": "orders", "sql": "SELECT 1; DROP TABLE orders;", "params": []}),
            "door-invalid-action",
        ),
        (
            "sql.local_query",
            json!({"resource": "orders", "sql": "PRAGMA table_info(orders)", "params": []}),
            "door-invalid-action",
        ),
        (
            "sql.local_query",
            json!({"resource": "orders", "sql": "ATTACH DATABASE ':memory:' AS x", "params": []}),
            "door-invalid-action",
        ),
        (
            "sql.local_query",
            json!({"resource": "inventory", "sql": "UPDATE nonexistent_table SET x = ?", "params": [1]}),
            "door-sql-grant-denied",
        ),
        (
            "sql.local_query",
            json!({"resource": "orders", "sql": "WITH RECURSIVE t(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM t) SELECT x FROM t", "params": []}),
            "door-result-limit",
        ),
    ] {
        let mut p = DoorPool::new(make_config(true), "").unwrap();
        p.bind("store".into(), proj.exec()).unwrap();
        assert_eq!(
            p.run(
                Call {
                    prompt: "store.prompt.md".into(),
                    op: "run_query".into(),
                    input: json!({"action": action, "args": args}),
                },
                false,
            )
            .unwrap_err()
            .to_string(),
            expected,
            "action={action} args={args}"
        );
    }

    // Outside local_test_mode, sql.local_query is strictly refused with door-local-test-only.
    let mut prod_pool = DoorPool::new(make_config(false), "").unwrap();
    prod_pool.bind("store".into(), proj.exec()).unwrap();
    assert_eq!(
        prod_pool
            .run(
                Call {
                    prompt: "store.prompt.md".into(),
                    op: "run_query".into(),
                    input: json!({
                        "action": "sql.local_query",
                        "args": {"resource": "orders", "sql": "SELECT id FROM orders", "params": []}
                    }),
                },
                false,
            )
            .unwrap_err()
            .to_string(),
        "door-local-test-only"
    );
}

#[test]
fn declared_nested_error_caught_by_caller_vs_undeclared_error_fails_run() {
    let tmp = tempdir().unwrap();
    let checkout_path = tmp.path().join("checkout.mjs");
    let inventory_path = tmp.path().join("inventory.mjs");
    fs::write(
        &checkout_path,
        r#"
export async function place_order(input, ports) {
  await ports.call('sql.local_query', {
    resource: 'orders',
    sql: 'INSERT INTO orders (id, status) VALUES (?, ?)',
    params: [input.id, 'started'],
  });
  try {
    const reserved = await ports.invoke('inventory.prompt.md', 'reserve', input);
    return { status: 'confirmed', reserved };
  } catch (err) {
    await ports.call('sql.local_query', {
      resource: 'orders',
      sql: 'UPDATE orders SET status = ? WHERE id = ?',
      params: ['backordered:' + err.code, input.id],
    });
    return {
      status: 'backordered',
      code: err.code,
      declared: err.declared,
      message: err.message,
      details: err.details ?? null,
    };
  }
}
"#,
    )
    .unwrap();
    fs::write(
        &inventory_path,
        r#"
export async function reserve(input, ports) {
  // Speculative write that MUST be rolled back when reserve throws a declared error!
  await ports.call('sql.local_query', {
    resource: 'inventory',
    sql: 'UPDATE stock SET qty = qty - 1 WHERE sku = ?',
    params: [input.sku],
  });
  if (input.mode === 'declared') {
    const err = new Error('No units left for sku');
    err.code = 'OUT_OF_STOCK';
    err.details = { sku: input.sku, available: 0 };
    throw err;
  }
  if (input.mode === 'undeclared') {
    const err = new Error('sensitive internal crash');
    err.code = 'INTERNAL_PANIC';
    throw err;
  }
  return { sku: input.sku, reserved: true };
}
"#,
    )
    .unwrap();

    let checkout_proj = js_door(&checkout_path);
    let inventory_proj = js_door(&inventory_path);
    let make_pool = |record: bool| {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            record,
            ..Default::default()
        };
        cfg.databases.insert(
            "orders".into(),
            DatabaseResource {
                seed: "CREATE TABLE orders (id INTEGER PRIMARY KEY, status TEXT NOT NULL);".into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        cfg.databases.insert(
            "inventory".into(),
            DatabaseResource {
                seed: "CREATE TABLE stock (sku TEXT PRIMARY KEY, qty INTEGER NOT NULL);
                       INSERT INTO stock (sku, qty) VALUES ('espresso', 3);"
                    .into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        cfg.routes.insert(
            ("checkout.prompt.md".into(), "place_order".into()),
            DoorRoute {
                door: "checkout".into(),
                invokes: BTreeSet::from([("inventory.prompt.md".into(), "reserve".into())]),
                actions: BTreeSet::from(["sql.local_query".into()]),
                errors: BTreeSet::new(),
                db_grants: BTreeMap::from([(
                    "orders".into(),
                    DbGrants {
                        read: true,
                        write: true,
                    },
                )]),
            },
        );
        cfg.routes.insert(
            ("inventory.prompt.md".into(), "reserve".into()),
            DoorRoute {
                door: "inventory".into(),
                invokes: BTreeSet::new(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
                db_grants: BTreeMap::from([(
                    "inventory".into(),
                    DbGrants {
                        read: true,
                        write: true,
                    },
                )]),
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("checkout".into(), checkout_proj.exec()).unwrap();
        pool.bind("inventory".into(), inventory_proj.exec())
            .unwrap();
        pool
    };

    // 1) Declared OUT_OF_STOCK: caller catches it, run SUCCEEDS and retains caller's DB write,
    //    while rolling back inventory's speculative decrement! Also verifies Point 5 recording!
    let mut pool_rec = make_pool(true);
    let check = pool_rec
        .run(
            Call {
                prompt: "checkout.prompt.md".into(),
                op: "place_order".into(),
                input: json!({"id": 10, "sku": "espresso", "mode": "declared"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check.transaction, "retain");
    assert_eq!(
        check.result,
        json!({
            "status": "backordered",
            "code": "OUT_OF_STOCK",
            "declared": true,
            "message": "No units left for sku",
            "details": {"sku": "espresso", "available": 0}
        })
    );
    let rec = check.recording.expect("recording enabled");
    assert_eq!(rec.calls.len(), 1);
    assert_eq!(rec.calls[0].prompt, "inventory.prompt.md");
    assert_eq!(rec.calls[0].op, "reserve");
    assert_eq!(
        rec.calls[0].input,
        json!({"id": 10, "sku": "espresso", "mode": "declared"})
    );
    assert!(rec.calls[0].output.is_none());
    assert_eq!(rec.calls[0].error.as_ref().unwrap().code, "OUT_OF_STOCK");
    assert!(rec.calls[0].error.as_ref().unwrap().declared);
    assert_eq!(rec.db_calls.len(), 3);
    // before_tables had empty orders and qty=3 espresso; after_tables has backordered order and qty=2
    // (declared error keeps earlier writes made before the error).
    assert_eq!(rec.before_tables["orders"]["orders"], Vec::<Value>::new());
    assert_eq!(
        rec.after_tables["orders"]["orders"],
        vec![json!({"id": 10, "status": "backordered:OUT_OF_STOCK"})]
    );
    assert_eq!(
        rec.before_tables["inventory"]["stock"],
        vec![json!({"sku": "espresso", "qty": 3})]
    );
    assert_eq!(
        rec.after_tables["inventory"]["stock"],
        vec![json!({"sku": "espresso", "qty": 2})]
    );

    // 2) Default record=false produces lightweight report (recording == None)
    let mut pool_light = make_pool(false);
    let light = pool_light
        .run(
            Call {
                prompt: "checkout.prompt.md".into(),
                op: "place_order".into(),
                input: json!({"id": 11, "sku": "espresso", "mode": "ok"}),
            },
            false,
        )
        .unwrap();
    assert!(light.recording.is_none());
    assert_eq!(light.result["status"], "confirmed");

    // 3) Undeclared INTERNAL_PANIC STILL FAILS THE WHOLE RUN even though checkout has try/catch!
    let mut pool_fail = make_pool(false);
    assert_eq!(
        pool_fail
            .run(
                Call {
                    prompt: "checkout.prompt.md".into(),
                    op: "place_order".into(),
                    input: json!({"id": 12, "sku": "espresso", "mode": "undeclared"}),
                },
                false,
            )
            .unwrap_err()
            .to_string(),
        "door-application-error"
    );
}

#[test]
fn fixed_clock_timeout_error_code_and_persistent_single_process_case() {
    let tmp = tempdir().unwrap();
    let app_path = tmp.path().join("clock_case.mjs");
    fs::write(
        &app_path,
        r#"
let stepCounter = 0;
export async function step(input, ports) {
  stepCounter += 1;
  const hostNow = await ports.call('clock.now', {});
  const dbTime = await ports.call('sql.local_query', {
    resource: 'events',
    sql: "SELECT clock_now() AS cnow, datetime('now') AS dt, CURRENT_TIMESTAMP AS ct, date('now') AS d, time('now') AS t, unixepoch('now') AS u",
    params: [],
  });
  await ports.call('sql.local_query', {
    resource: 'events',
    sql: 'INSERT INTO log (seq, note, ts) VALUES (?, ?, CURRENT_TIMESTAMP)',
    params: [stepCounter, input.note],
  });
  const rows = await ports.call('sql.local_query', {
    resource: 'events',
    sql: 'SELECT seq, note, ts FROM log ORDER BY seq',
    params: [],
  });
  return {
    pid: process.pid,
    stepCounter,
    jsIso: new Date().toISOString(),
    jsMs: Date.now(),
    hostNow,
    dbTime: Object.fromEntries(dbTime.columns.map((name, i) => [name, dbTime.rows[0][i]])),
    logRows: rows.rows,
  };
}
"#,
    )
    .unwrap();

    let fixed = "2026-01-15T12:00:00Z";
    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some(fixed.into()),
        record: true,
        ..Default::default()
    };
    cfg.databases.insert(
        "events".into(),
        DatabaseResource {
            seed:
                "CREATE TABLE log (seq INTEGER PRIMARY KEY, note TEXT NOT NULL, ts TEXT NOT NULL);"
                    .into(),
            source_path: None,
            grants: DbGrants {
                read: true,
                write: true,
            },
        },
    );
    cfg.routes.insert(
        ("case.prompt.md".into(), "step".into()),
        DoorRoute {
            door: "app".into(),
            actions: BTreeSet::from(["clock.now".into(), "sql.local_query".into()]),
            db_grants: BTreeMap::from([(
                "events".into(),
                DbGrants {
                    read: true,
                    write: true,
                },
            )]),
            ..Default::default()
        },
    );

    let proj = js_door(&app_path);
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("app".into(), proj.exec()).unwrap();
    let initial_pid = pool.door_pid("app").expect("door process running");

    let case = pool
        .run_case(
            vec![
                Call {
                    prompt: "case.prompt.md".into(),
                    op: "step".into(),
                    input: json!({"note": "first"}),
                },
                Call {
                    prompt: "case.prompt.md".into(),
                    op: "step".into(),
                    input: json!({"note": "second"}),
                },
                Call {
                    prompt: "case.prompt.md".into(),
                    op: "step".into(),
                    input: json!({"note": "third"}),
                },
            ],
            false,
        )
        .unwrap();

    assert_eq!(case.transaction, "retain");
    assert_eq!(case.steps.len(), 3);
    // Clean process teardown at end of case!
    assert!(pool.door_pid("app").is_none());

    for (idx, step) in case.steps.iter().enumerate() {
        let expected_seq = (idx + 1) as i64;
        assert_eq!(step.result["pid"], json!(initial_pid));
        assert_eq!(step.result["stepCounter"], json!(expected_seq));
        assert_eq!(step.result["jsIso"], "2026-01-15T12:00:00.000Z");
        assert_eq!(step.result["hostNow"], fixed);
        assert_eq!(step.result["dbTime"]["cnow"], fixed);
        assert_eq!(step.result["dbTime"]["dt"], "2026-01-15 12:00:00");
        assert_eq!(step.result["dbTime"]["ct"], "2026-01-15 12:00:00");
        assert_eq!(step.result["dbTime"]["d"], "2026-01-15");
        assert_eq!(step.result["dbTime"]["t"], "12:00:00");
        assert_eq!(step.result["dbTime"]["u"], 1768478400);
        assert_eq!(step.result["logRows"].as_array().unwrap().len(), idx + 1);
    }
    // Step 3 recording shows 2 rows in before_tables and 3 rows in after_tables!
    let step3_rec = case.steps[2].recording.as_ref().unwrap();
    assert_eq!(step3_rec.before_tables["events"]["log"].len(), 2);
    assert_eq!(step3_rec.after_tables["events"]["log"].len(), 3);

    // Distinct timeout error code: `door-timeout` (NOT `door-invalid-frame`!) on read/pure
    // call timeouts and setup timeouts; a timeout AFTER a write signals `uncertain-effect`
    // and halts the pool for reconciliation (prompts/cli/code-space-jit-router.prompt.md:103).
    let slow_read_call = DoorProject::new(&[
        "python3",
        "-u",
        "-c",
        r#"
import sys, json, time
call = json.loads(next(sys.stdin))
print(json.dumps({"id": call["id"], "port": {"op": "sql.local_query", "args": {"resource": "events", "sql": "SELECT COUNT(*) AS n FROM log", "params": []}}}), flush=True)
next(sys.stdin)
time.sleep(5)
"#,
    ]);
    let make_timeout_cfg = || {
        let mut tcfg = DoorConfig {
            local_test_mode: true,
            timeout: Some(Duration::from_millis(400)),
            ..Default::default()
        };
        tcfg.databases.insert(
            "events".into(),
            DatabaseResource {
                seed:
                    "CREATE TABLE log (seq INTEGER PRIMARY KEY, note TEXT NOT NULL, ts TEXT NOT NULL);"
                        .into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        tcfg.routes.insert(
            ("slow.prompt.md".into(), "hang".into()),
            DoorRoute {
                door: "slow".into(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                db_grants: BTreeMap::from([(
                    "events".into(),
                    DbGrants {
                        read: true,
                        write: true,
                    },
                )]),
                ..Default::default()
            },
        );
        tcfg
    };
    let mut rpool = DoorPool::new(make_timeout_cfg(), "").unwrap();
    rpool.bind("slow".into(), slow_read_call.exec()).unwrap();
    let rerr = rpool
        .run(
            Call {
                prompt: "slow.prompt.md".into(),
                op: "hang".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap_err()
        .to_string();
    assert_eq!(rerr, "door-timeout");
    assert_ne!(rerr, "door-invalid-frame");

    let slow_write_call = DoorProject::new(&[
        "python3",
        "-u",
        "-c",
        r#"
import sys, json, time
call = json.loads(next(sys.stdin))
# Perform a write then hang past timeout -> uncertain-effect reconciliation signal!
print(json.dumps({"id": call["id"], "port": {"op": "sql.local_query", "args": {"resource": "events", "sql": "INSERT INTO log (seq, note, ts) VALUES (?, ?, ?)", "params": [99, "hang", "t"]}}}), flush=True)
next(sys.stdin)
time.sleep(5)
"#,
    ]);
    let mut tpool = DoorPool::new(make_timeout_cfg(), "").unwrap();
    tpool.bind("slow".into(), slow_write_call.exec()).unwrap();
    let err = tpool
        .run(
            Call {
                prompt: "slow.prompt.md".into(),
                op: "hang".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap_err()
        .to_string();
    assert_eq!(err, "uncertain-effect");
    // Pool remains halted until reconciliation.
    assert_eq!(
        tpool
            .run(
                Call {
                    prompt: "slow.prompt.md".into(),
                    op: "hang".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap_err()
            .to_string(),
        "uncertain-effect"
    );

    // Timeout during setup ALSO returns door-timeout!
    let slow_setup = DoorProject::new(&[
        "python3",
        "-u",
        "-c",
        "import sys, time; next(sys.stdin); time.sleep(5)",
    ]);
    let mut scfg = DoorConfig {
        timeout: Some(Duration::from_millis(150)),
        ..Default::default()
    };
    scfg.routes.insert(
        ("slow.prompt.md".into(), "hang".into()),
        DoorRoute {
            door: "slow".into(),
            ..Default::default()
        },
    );
    let mut spool = DoorPool::new(scfg, "").unwrap();
    spool
        .bind_with_setup("slow".into(), slow_setup.exec(), DoorSetup::default())
        .unwrap();
    assert_eq!(
        spool
            .run(
                Call {
                    prompt: "slow.prompt.md".into(),
                    op: "hang".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap_err()
            .to_string(),
        "door-timeout"
    );

    // Non-UTC fixed_time or mismatched setup.fixed_time is rejected with door-invalid-setup.
    let bad_tz_cfg = DoorConfig {
        fixed_time: Some("2026-01-15T12:00:00+05:00".into()),
        ..Default::default()
    };
    assert_eq!(
        DoorPool::new(bad_tz_cfg, "").err().unwrap().to_string(),
        "door-invalid-setup"
    );
    let mut mismatch_pool = DoorPool::new(
        DoorConfig {
            fixed_time: Some("2026-01-15T12:00:00Z".into()),
            ..Default::default()
        },
        "",
    )
    .unwrap();
    let mismatch_setup = DoorSetup {
        fixed_time: Some("2026-01-15T13:00:00Z".into()),
        ..Default::default()
    };
    assert_eq!(
        mismatch_pool
            .bind_with_setup("app".into(), proj.exec(), mismatch_setup)
            .unwrap_err()
            .to_string(),
        "door-invalid-setup"
    );
}

#[test]
fn case_colliding_resource_names_mount_isolated_scratch_copies() {
    // P1 #2: Orders and orders must map to distinct, case-insensitive-safe scratch filenames
    // and remain completely isolated when backed by distinct source SQLite files.
    let f1 = scratch_db_filename(0, "Orders");
    let f2 = scratch_db_filename(1, "orders");
    assert_ne!(f1.to_ascii_lowercase(), f2.to_ascii_lowercase());
    assert_ne!(
        scratch_db_filename(0, "Orders").to_ascii_lowercase(),
        scratch_db_filename(0, "orders").to_ascii_lowercase(),
        "hash suffix alone must distinguish case-differing resource names"
    );

    let tmp = tempdir().unwrap();
    let upper_src = tmp.path().join("upper.sqlite");
    let lower_src = tmp.path().join("lower.sqlite");
    {
        let c = Connection::open(&upper_src).unwrap();
        c.execute_batch(
            "CREATE TABLE items (id INTEGER PRIMARY KEY, label TEXT NOT NULL);
             INSERT INTO items (id, label) VALUES (1, 'from-Orders');",
        )
        .unwrap();
    }
    {
        let c = Connection::open(&lower_src).unwrap();
        c.execute_batch(
            "CREATE TABLE items (id INTEGER PRIMARY KEY, label TEXT NOT NULL);
             INSERT INTO items (id, label) VALUES (1, 'from-orders');",
        )
        .unwrap();
    }

    let mod_path = tmp.path().join("case_db.mjs");
    fs::write(
        &mod_path,
        r#"
export async function check(_input, ports) {
  await ports.call('sql.local_query', {
    resource: 'Orders',
    sql: "INSERT INTO items (id, label) VALUES (?, ?)",
    params: [2, 'written-Orders'],
  });
  const upper = await ports.call('sql.local_query', {
    resource: 'Orders',
    sql: 'SELECT id, label FROM items ORDER BY id',
    params: [],
  });
  const lower = await ports.call('sql.local_query', {
    resource: 'orders',
    sql: 'SELECT id, label FROM items ORDER BY id',
    params: [],
  });
  return { upper: upper.rows, lower: lower.rows };
}
"#,
    )
    .unwrap();

    let mut cfg = DoorConfig {
        local_test_mode: true,
        ..Default::default()
    };
    let rw = DbGrants {
        read: true,
        write: true,
    };
    cfg.databases.insert(
        "Orders".into(),
        DatabaseResource {
            seed: String::new(),
            source_path: Some(upper_src.clone()),
            grants: rw,
        },
    );
    cfg.databases.insert(
        "orders".into(),
        DatabaseResource {
            seed: String::new(),
            source_path: Some(lower_src.clone()),
            grants: rw,
        },
    );
    cfg.routes.insert(
        ("case.prompt.md".into(), "check".into()),
        DoorRoute {
            door: "app".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            db_grants: BTreeMap::from([("Orders".into(), rw), ("orders".into(), rw)]),
            ..Default::default()
        },
    );

    let proj = js_door(&mod_path);
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("app".into(), proj.exec()).unwrap();
    let res = pool
        .run(
            Call {
                prompt: "case.prompt.md".into(),
                op: "check".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();
    assert_eq!(
        res.result["upper"],
        json!([[1, "from-Orders"], [2, "written-Orders"]])
    );
    assert_eq!(
        res.result["lower"],
        json!([[1, "from-orders"]]),
        "lower-case 'orders' DB must not be overwritten by 'Orders'"
    );
    // Neither source file was mutated.
    for (path, expected_label) in [(&upper_src, "from-Orders"), (&lower_src, "from-orders")] {
        let orig = Connection::open(path).unwrap();
        let rows: Vec<String> = orig
            .prepare("SELECT label FROM items ORDER BY id")
            .unwrap()
            .query_map([], |r| r.get(0))
            .unwrap()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(rows, vec![expected_label.to_owned()]);
    }
}

#[test]
fn write_only_grant_blocks_returning_clauses_and_named_sql_blocks_admin_statements() {
    // P1 #3 + P2 #9:
    // - Write-only grant rejects INSERT/UPDATE/DELETE ... RETURNING via both sql.local_query and sql.execute.
    // - Named sql.execute enforces single-statement & blocks ATTACH/PRAGMA/SAVEPOINT/pragma_* via authorizer.
    let tmp = tempdir().unwrap();
    let mod_path = tmp.path().join("sql_sec.mjs");
    fs::write(
        &mod_path,
        r#"
export async function run(input, ports) {
  return ports.call(input.action, input.args);
}
"#,
    )
    .unwrap();
    let proj = js_door(&mod_path);

    let make_pool = |write_only: bool| {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        let grants = DbGrants {
            read: !write_only,
            write: true,
        };
        cfg.databases.insert(
            "vault".into(),
            DatabaseResource {
                seed: "CREATE TABLE secrets (id INTEGER PRIMARY KEY, secret TEXT NOT NULL);
                       INSERT INTO secrets (id, secret) VALUES (1, 'top-secret');"
                    .into(),
                source_path: None,
                grants,
            },
        );
        cfg.statements.insert(
            "upd_ret".into(),
            "UPDATE secrets SET secret = ? WHERE id = 1 RETURNING secret".into(),
        );
        cfg.statements.insert(
            "ins_plain".into(),
            "INSERT INTO secrets (id, secret) VALUES (?, ?)".into(),
        );
        cfg.statements.insert(
            "ins_ret".into(),
            "INSERT INTO secrets (id, secret) VALUES (?, ?) RETURNING id, secret".into(),
        );
        cfg.statements.insert(
            "attach_stmt".into(),
            "ATTACH DATABASE ':memory:' AS leak".into(),
        );
        cfg.statements
            .insert("pragma_stmt".into(), "PRAGMA table_info(secrets)".into());
        cfg.statements.insert(
            "pragma_tvf".into(),
            "SELECT name FROM pragma_database_list".into(),
        );
        cfg.statements.insert(
            "multi_stmt".into(),
            "SELECT id FROM secrets; DROP TABLE secrets;".into(),
        );
        cfg.statements
            .insert("savepoint_stmt".into(), "SAVEPOINT evil".into());
        cfg.routes.insert(
            ("sec.prompt.md".into(), "run".into()),
            DoorRoute {
                door: "sec".into(),
                actions: BTreeSet::from(["sql.execute".into(), "sql.local_query".into()]),
                db_grants: BTreeMap::from([("vault".into(), grants)]),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("sec".into(), proj.exec()).unwrap();
        pool
    };

    // Write-only MUST deny RETURNING across INSERT / UPDATE / DELETE (both local_query and execute)
    for (action, args) in [
        (
            "sql.local_query",
            json!({"resource": "vault", "sql": "UPDATE secrets SET secret = ? WHERE id = 1 RETURNING secret", "params": ["changed"]}),
        ),
        (
            "sql.local_query",
            json!({"resource": "vault", "sql": "INSERT INTO secrets (id, secret) VALUES (?, ?) RETURNING secret", "params": [2, "x"]}),
        ),
        (
            "sql.local_query",
            json!({"resource": "vault", "sql": "DELETE FROM secrets WHERE id = ? RETURNING secret", "params": [1]}),
        ),
        (
            "sql.execute",
            json!({"resource": "vault", "statement": "upd_ret", "params": ["changed"]}),
        ),
    ] {
        let mut pool = make_pool(true);
        assert_eq!(
            pool.run(
                Call {
                    prompt: "sec.prompt.md".into(),
                    op: "run".into(),
                    input: json!({"action": action, "args": args}),
                },
                false,
            )
            .unwrap_err()
            .to_string(),
            "door-sql-grant-denied",
            "write-only must deny RETURNING for {action} {args}"
        );
    }

    // Write-only still allows plain INSERT without RETURNING
    {
        let mut pool = make_pool(true);
        let ok = pool
            .run(
                Call {
                    prompt: "sec.prompt.md".into(),
                    op: "run".into(),
                    input: json!({
                        "action": "sql.execute",
                        "args": {"resource": "vault", "statement": "ins_plain", "params": [2, "ok"]}
                    }),
                },
                false,
            )
            .unwrap();
        assert_eq!(ok.result, json!({"affectedRows": 1}));
    }

    // Read+Write grant DOES allow INSERT ... RETURNING
    {
        let mut pool = make_pool(false);
        let ok = pool
            .run(
                Call {
                    prompt: "sec.prompt.md".into(),
                    op: "run".into(),
                    input: json!({
                        "action": "sql.execute",
                        "args": {"resource": "vault", "statement": "ins_ret", "params": [2, "visible"]}
                    }),
                },
                false,
            )
            .unwrap();
        assert_eq!(ok.result, json!([{"id": 2, "secret": "visible"}]));
    }

    // P2 #9: Named sql.execute & authorizer MUST block ATTACH, PRAGMA, pragma_* TVF, multi-stmt, SAVEPOINT
    for stmt_name in [
        "attach_stmt",
        "pragma_stmt",
        "pragma_tvf",
        "multi_stmt",
        "savepoint_stmt",
    ] {
        let mut pool = make_pool(false);
        assert_eq!(
            pool.run(
                Call {
                    prompt: "sec.prompt.md".into(),
                    op: "run".into(),
                    input: json!({
                        "action": "sql.execute",
                        "args": {"resource": "vault", "statement": stmt_name, "params": []}
                    }),
                },
                false,
            )
            .unwrap_err()
            .to_string(),
            "door-invalid-action",
            "named sql.execute must reject {stmt_name}"
        );
    }

    // Also verify local_query rejects SELECT FROM pragma_database_list via SQLite authorizer
    {
        let mut pool = make_pool(false);
        assert_eq!(
            pool.run(
                Call {
                    prompt: "sec.prompt.md".into(),
                    op: "run".into(),
                    input: json!({
                        "action": "sql.local_query",
                        "args": {"resource": "vault", "sql": "SELECT name FROM pragma_database_list", "params": []}
                    }),
                },
                false,
            )
            .unwrap_err()
            .to_string(),
            "door-invalid-action"
        );
    }
}

#[test]
fn huge_blob_text_and_oversized_table_snapshot_fail_closed_without_oom() {
    // P1 #4: Huge zeroblob, large JSON-expanding blob, huge text, and oversized table snapshots
    // all fail closed quickly with `door-result-limit`.
    let tmp = tempdir().unwrap();
    let mod_path = tmp.path().join("limits.mjs");
    fs::write(
        &mod_path,
        r#"
export async function query(input, ports) {
  return ports.call('sql.local_query', {
    resource: 'db',
    sql: input.sql,
    params: [],
  });
}
export async function noop() {
  return 'ok';
}
"#,
    )
    .unwrap();
    let proj = js_door(&mod_path);

    let rw = DbGrants {
        read: true,
        write: true,
    };
    for sql in [
        "SELECT zeroblob(100000000) AS b",
        "SELECT zeroblob(150000) AS b",
        "SELECT hex(zeroblob(130000)) AS s",
    ] {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "db".into(),
            DatabaseResource {
                seed: String::new(),
                source_path: None,
                grants: rw,
            },
        );
        cfg.routes.insert(
            ("lim.prompt.md".into(), "query".into()),
            DoorRoute {
                door: "lim".into(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                db_grants: BTreeMap::from([("db".into(), rw)]),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("lim".into(), proj.exec()).unwrap();
        let started = std::time::Instant::now();
        let err = pool
            .run(
                Call {
                    prompt: "lim.prompt.md".into(),
                    op: "query".into(),
                    input: json!({"sql": sql}),
                },
                false,
            )
            .unwrap_err()
            .to_string();
        assert_eq!(err, "door-result-limit", "sql={sql}");
        assert!(
            started.elapsed() < Duration::from_secs(2),
            "bounded reject must be fast for {sql}"
        );
    }

    // Table snapshot exceeding row cap (>10,000 rows) fails closed with door-result-limit
    {
        let mut cfg = DoorConfig {
            record: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "db".into(),
            DatabaseResource {
                seed: "CREATE TABLE big (id INTEGER PRIMARY KEY);
                       WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < 10050)
                       INSERT INTO big(id) SELECT x FROM c;"
                    .into(),
                source_path: None,
                grants: rw,
            },
        );
        cfg.routes.insert(
            ("lim.prompt.md".into(), "noop".into()),
            DoorRoute {
                door: "lim".into(),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("lim".into(), proj.exec()).unwrap();
        assert_eq!(
            pool.run(
                Call {
                    prompt: "lim.prompt.md".into(),
                    op: "noop".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap_err()
            .to_string(),
            "door-result-limit"
        );
    }

    // Table snapshot exceeding byte cap (>1 MiB total) fails closed with door-result-limit
    {
        let mut cfg = DoorConfig {
            record: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "db".into(),
            DatabaseResource {
                seed: "CREATE TABLE bigtext (id INTEGER PRIMARY KEY, payload TEXT NOT NULL);
                       WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < 10)
                       INSERT INTO bigtext(id, payload) SELECT x, hex(zeroblob(100000)) FROM c;"
                    .into(),
                source_path: None,
                grants: rw,
            },
        );
        cfg.routes.insert(
            ("lim.prompt.md".into(), "noop".into()),
            DoorRoute {
                door: "lim".into(),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("lim".into(), proj.exec()).unwrap();
        assert_eq!(
            pool.run(
                Call {
                    prompt: "lim.prompt.md".into(),
                    op: "noop".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap_err()
            .to_string(),
            "door-result-limit"
        );
    }
}

#[test]
fn wedged_stdin_writer_and_grandchild_holding_stdout_timeout_and_teardown_cleanly() {
    // P1 #5: Child never reads stdin while host sends >128 KiB frame (larger than OS pipe buffer).
    // Must time out with `door-timeout` instead of blocking forever in write_all.
    let never_reads = DoorProject::new(&["python3", "-u", "-c", "import time; time.sleep(30)"]);
    let mut cfg = DoorConfig {
        timeout: Some(Duration::from_millis(150)),
        ..Default::default()
    };
    cfg.routes.insert(
        ("wedge.prompt.md".into(), "go".into()),
        DoorRoute {
            door: "wedge".into(),
            ..Default::default()
        },
    );
    // Pack >160 KiB into setup.imports so the very first write exceeds Linux/macOS pipe capacity.
    let mut big_imports = BTreeMap::new();
    for i in 0..400 {
        big_imports.insert(format!("./mod_{i:04}"), "x".repeat(400));
    }
    let big_setup = DoorSetup {
        imports: big_imports,
        ..Default::default()
    };
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind_with_setup("wedge".into(), never_reads.exec(), big_setup)
        .unwrap();
    let started = std::time::Instant::now();
    let err = pool
        .run(
            Call {
                prompt: "wedge.prompt.md".into(),
                op: "go".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap_err()
        .to_string();
    assert_eq!(err, "door-timeout");
    assert!(
        started.elapsed() < Duration::from_secs(5),
        "wedged stdin write must time out quickly, took {:?}",
        started.elapsed()
    );

    // P1 #6 / #4452: Under OS-enforced DoorPool sandboxing, child Doors cannot spawn
    // grandchildren at all (Process pgid teardown for spawn-capable CLI processes is covered
    // in `round3_late_clock_guard_relative_js_target_bounded_cli_and_nested_sql_timeout` and
    // `round4_blob_nul_fixed_clock_single_dirty_db_ordering_escaped_door_target_and_cli_bg_cleanup`).
    // Verify a Door attempting to spawn a subprocess fails closed immediately without creating
    // any child process, and a hanging Door still times out cleanly with `door-timeout`.
    let script = r#"
import json, subprocess, sys, time
for line in sys.stdin:
    req = json.loads(line)
    op = req["call"]["op"]
    if op == "spawn":
        try:
            subprocess.Popen(["python3", "-c", "import time; time.sleep(30)"])
            print(json.dumps({"id": req["id"], "result": {"spawned": True}}), flush=True)
        except OSError as e:
            print(json.dumps({"id": req["id"], "result": {"spawned": False, "errno": e.errno}}), flush=True)
    else:
        time.sleep(30)
"#;
    let grandchild_door = DoorProject::new(&["python3", "-u", "-c", script]);
    let mut gcfg = DoorConfig {
        timeout: Some(Duration::from_millis(600)),
        ..Default::default()
    };
    gcfg.routes.insert(
        ("gc.prompt.md".into(), "spawn".into()),
        DoorRoute {
            door: "gc".into(),
            ..Default::default()
        },
    );
    gcfg.routes.insert(
        ("gc.prompt.md".into(), "hang".into()),
        DoorRoute {
            door: "gc".into(),
            ..Default::default()
        },
    );
    let mut gpool = DoorPool::new(gcfg, "").unwrap();
    gpool.bind("gc".into(), grandchild_door.exec()).unwrap();
    let spawn_check = gpool
        .run(
            Call {
                prompt: "gc.prompt.md".into(),
                op: "spawn".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();
    assert_eq!(
        spawn_check.result["spawned"], false,
        "DoorPool OS sandbox must block subprocess spawning: {:?}",
        spawn_check.result
    );
    let gstart = std::time::Instant::now();
    let gerr = gpool
        .run_case(
            vec![Call {
                prompt: "gc.prompt.md".into(),
                op: "hang".into(),
                input: Value::Null,
            }],
            false,
        )
        .unwrap_err()
        .to_string();
    assert_eq!(gerr, "door-timeout");
    assert!(
        gstart.elapsed() < Duration::from_secs(5),
        "hanging door must time out promptly, took {:?}",
        gstart.elapsed()
    );
    assert!(gpool.door_pid("gc").is_none());
}

#[test]
fn deferred_fk_failure_on_db2_rolls_back_db1_atomically_and_run_case_shuts_down_children() {
    // P1 #7: Deferred FK violation on DB #2 must NOT leave DB #1 partially committed,
    // must NOT leave dangling savepoints, AND run_case must still shut down all child processes.
    let tmp = tempdir().unwrap();
    let mod_path = tmp.path().join("multi_tx.mjs");
    fs::write(
        &mod_path,
        r#"
export async function write_both(input, ports) {
  await ports.call('sql.local_query', {
    resource: 'db1',
    sql: 'INSERT INTO ledger (id, note) VALUES (?, ?)',
    params: [input.id, input.note],
  });
  await ports.call('sql.local_query', {
    resource: 'db2',
    sql: 'INSERT INTO children (id, parent_id) VALUES (?, ?)',
    params: [input.id, input.parent_id],
  });
  return 'wrote';
}
export async function read_db1(_input, ports) {
  return ports.call('sql.local_query', {
    resource: 'db1',
    sql: 'SELECT id, note FROM ledger ORDER BY id',
    params: [],
  });
}
"#,
    )
    .unwrap();
    let proj = js_door(&mod_path);
    let rw = DbGrants {
        read: true,
        write: true,
    };

    let make_pool = || {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "db1".into(),
            DatabaseResource {
                seed: "CREATE TABLE ledger (id INTEGER PRIMARY KEY, note TEXT NOT NULL);".into(),
                source_path: None,
                grants: rw,
            },
        );
        cfg.databases.insert(
            "db2".into(),
            DatabaseResource {
                seed: "PRAGMA foreign_keys = ON;
                       CREATE TABLE parents (id INTEGER PRIMARY KEY);
                       INSERT INTO parents (id) VALUES (1);
                       CREATE TABLE children (
                         id INTEGER PRIMARY KEY,
                         parent_id INTEGER NOT NULL REFERENCES parents(id) DEFERRABLE INITIALLY DEFERRED
                       );"
                    .into(),
                source_path: None,
                grants: rw,
            },
        );
        let route = DoorRoute {
            door: "app".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            db_grants: BTreeMap::from([("db1".into(), rw), ("db2".into(), rw)]),
            ..Default::default()
        };
        cfg.routes
            .insert(("tx.prompt.md".into(), "write_both".into()), route.clone());
        cfg.routes
            .insert(("tx.prompt.md".into(), "read_db1".into()), route);
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("app".into(), proj.exec()).unwrap();
        pool
    };

    // 1. Standalone run(): deferred FK failure on db2 rolls back db1 cleanly
    let mut pool = make_pool();
    let err = pool
        .run(
            Call {
                prompt: "tx.prompt.md".into(),
                op: "write_both".into(),
                input: json!({"id": 1, "note": "should-rollback", "parent_id": 999}),
            },
            false,
        )
        .unwrap_err()
        .to_string();
    assert_eq!(err, "door-db-operation-failed");

    let after = pool
        .run(
            Call {
                prompt: "tx.prompt.md".into(),
                op: "read_db1".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();
    assert_eq!(
        after.result["rows"],
        json!([]),
        "db1 must have ZERO partial writes after db2 deferred FK failure"
    );

    // Subsequent valid write still works (no dangling savepoints on db1 or db2!)
    pool.run(
        Call {
            prompt: "tx.prompt.md".into(),
            op: "write_both".into(),
            input: json!({"id": 2, "note": "valid", "parent_id": 1}),
        },
        false,
    )
    .unwrap();
    let committed = pool
        .run(
            Call {
                prompt: "tx.prompt.md".into(),
                op: "read_db1".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();
    assert_eq!(committed.result["rows"], json!([[2, "valid"]]));

    // 2. run_case(): deferred FK failure on commit rolls back db1 AND shuts down child processes!
    let mut case_pool = make_pool();
    assert!(case_pool.door_pid("app").is_some());
    let case_err = case_pool
        .run_case(
            vec![Call {
                prompt: "tx.prompt.md".into(),
                op: "write_both".into(),
                input: json!({"id": 10, "note": "case-rollback", "parent_id": 999}),
            }],
            false,
        )
        .unwrap_err()
        .to_string();
    assert_eq!(case_err, "door-db-operation-failed");
    assert!(
        case_pool.door_pid("app").is_none(),
        "run_case MUST shut down child processes even when commit fails"
    );
    // Re-bind to inspect db1 and verify ZERO rows leaked
    case_pool.bind("app".into(), proj.exec()).unwrap();
    let case_after = case_pool
        .run(
            Call {
                prompt: "tx.prompt.md".into(),
                op: "read_db1".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();
    assert_eq!(case_after.result["rows"], json!([]));
}

#[test]
fn setup_only_record_and_fixed_time_plus_sqlite_bound_datetime_julianday_and_sql_timeout() {
    // P1 #8 + P2 #10 + P2 #11 + P1 #1 Rust validate_setup checks
    let tmp = tempdir().unwrap();
    let app_path = tmp.path().join("setup_only.mjs");
    fs::write(
        &app_path,
        r#"
export async function probe(_input, ports) {
  const hostNow = await ports.call('clock.now', {});
  const dbClocks = await ports.call('sql.local_query', {
    resource: 'events',
    sql: `SELECT
            clock_now() AS cnow,
            datetime('now') AS dt_lit,
            datetime() AS dt_zero,
            datetime(?) AS dt_bound_lower,
            datetime(?) AS dt_bound_upper,
            datetime('now', '+1 day') AS dt_plus_day,
            datetime(?) AS dt_other,
            julianday() AS jd_zero,
            julianday('now') AS jd_lit,
            julianday(?) AS jd_bound,
            date() AS d_zero,
            date(?) AS d_bound,
            time() AS t_zero,
            time(?) AS t_bound,
            unixepoch() AS u_zero,
            unixepoch(?) AS u_bound,
            strftime('%Y-%m-%d') AS sf_one,
            strftime('%s', ?) AS sf_bound,
            CURRENT_TIMESTAMP AS ct,
            CURRENT_DATE AS cd,
            CURRENT_TIME AS ctime`,
    params: ['now', 'NOW', '2025-05-01 00:00:00', 'now', 'now', 'now', 'now', 'now'],
  });
  await ports.call('sql.local_query', {
    resource: 'events',
    sql: 'INSERT INTO log (id, ts) VALUES (?, clock_now())',
    params: [1],
  });
  return {
    jsIso: new Date().toISOString(),
    hostNow,
    dbClocks: Object.fromEntries(dbClocks.columns.map((name, i) => [name, dbClocks.rows[0][i]])),
    setupRecord: ports.setup?.record,
    setupFixedTime: ports.setup?.fixed_time,
  };
}
export async function slow_sql(_input, ports) {
  return ports.call('sql.local_query', {
    resource: 'events',
    sql: 'WITH RECURSIVE t(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM t WHERE x < 50000000) SELECT COUNT(*) AS c FROM t',
    params: [],
  });
}
export async function fast_sql(_input, ports) {
  return ports.call('sql.local_query', {
    resource: 'events',
    sql: 'SELECT 1 AS n',
    params: [],
  });
}
"#,
    )
    .unwrap();
    let proj = js_door(&app_path);
    let fixed = "2026-01-15T12:00:00Z";
    let rw = DbGrants {
        read: true,
        write: true,
    };

    // Test BOTH setup-only via bind_with_setup AND setup-only via DoorConfig.setups
    for via_config_setups in [false, true] {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            fixed_time: None, // setup-only!
            record: false,    // setup-only!
            ..Default::default()
        };
        cfg.databases.insert(
            "events".into(),
            DatabaseResource {
                seed: "CREATE TABLE log (id INTEGER PRIMARY KEY, ts TEXT NOT NULL);".into(),
                source_path: None,
                grants: rw,
            },
        );
        cfg.routes.insert(
            ("setup.prompt.md".into(), "probe".into()),
            DoorRoute {
                door: "app".into(),
                actions: BTreeSet::from(["clock.now".into(), "sql.local_query".into()]),
                db_grants: BTreeMap::from([("events".into(), rw)]),
                ..Default::default()
            },
        );
        let setup = DoorSetup {
            file: Some("setup_only.mjs".into()),
            fixed_time: Some(fixed.into()),
            record: true,
            ..Default::default()
        };
        if via_config_setups {
            cfg.setups.insert("app".into(), setup.clone());
        }
        let mut pool = DoorPool::new(cfg, "").unwrap();
        if via_config_setups {
            pool.bind("app".into(), proj.exec()).unwrap();
        } else {
            pool.bind_with_setup("app".into(), proj.exec(), setup)
                .unwrap();
        }
        let check = pool
            .run(
                Call {
                    prompt: "setup.prompt.md".into(),
                    op: "probe".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap();
        assert_eq!(check.result["jsIso"], "2026-01-15T12:00:00.000Z");
        assert_eq!(check.result["hostNow"], fixed);
        assert_eq!(check.result["setupRecord"], true);
        assert_eq!(check.result["setupFixedTime"], fixed);

        let c = &check.result["dbClocks"];
        assert_eq!(c["cnow"], fixed);
        assert_eq!(c["dt_lit"], "2026-01-15 12:00:00");
        assert_eq!(c["dt_zero"], "2026-01-15 12:00:00");
        assert_eq!(c["dt_bound_lower"], "2026-01-15 12:00:00");
        assert_eq!(c["dt_bound_upper"], "2026-01-15 12:00:00");
        assert_eq!(c["dt_plus_day"], "2026-01-16 12:00:00");
        assert_eq!(c["dt_other"], "2025-05-01 00:00:00");
        assert_eq!(c["jd_zero"], c["jd_lit"]);
        assert_eq!(c["jd_bound"], c["jd_lit"]);
        assert_eq!(c["jd_zero"].as_f64().unwrap(), 2461056.0);
        assert_eq!(c["d_zero"], "2026-01-15");
        assert_eq!(c["d_bound"], "2026-01-15");
        assert_eq!(c["t_zero"], "12:00:00");
        assert_eq!(c["t_bound"], "12:00:00");
        assert_eq!(c["u_zero"], 1768478400);
        assert_eq!(c["u_bound"], 1768478400);
        assert_eq!(c["sf_one"], "2026-01-15");
        assert_eq!(c["sf_bound"], "1768478400");
        assert_eq!(c["ct"], "2026-01-15 12:00:00");
        assert_eq!(c["cd"], "2026-01-15");
        assert_eq!(c["ctime"], "12:00:00");

        let rec = check
            .recording
            .expect("setup-only record:true MUST produce full ExecutionRecording");
        assert_eq!(rec.db_calls.len(), 2);
        assert_eq!(rec.before_tables["events"]["log"], Vec::<Value>::new());
        assert_eq!(
            rec.after_tables["events"]["log"],
            vec![json!({"id": 1, "ts": fixed})]
        );
    }

    // P1 #1 Rust validate_setup rejects absolute and .. paths in setup.file and setup.file_hashes
    for bad_setup in [
        DoorSetup {
            file: Some("/etc/passwd".into()),
            ..Default::default()
        },
        DoorSetup {
            file: Some("../escape.mjs".into()),
            ..Default::default()
        },
        DoorSetup {
            file_hashes: Some(BTreeMap::from([("/etc/passwd".into(), "a".repeat(64))])),
            ..Default::default()
        },
        DoorSetup {
            file_hashes: Some(BTreeMap::from([("../secret.mjs".into(), "a".repeat(64))])),
            ..Default::default()
        },
    ] {
        let mut p = DoorPool::new(DoorConfig::default(), "").unwrap();
        assert_eq!(
            p.bind_with_setup("app".into(), proj.exec(), bad_setup)
                .unwrap_err()
                .to_string(),
            "door-invalid-setup"
        );
    }

    // P2 #10: Warm up setup + fast SQL first (proving Node startup succeeded!), then
    // verify the SQL watchdog interrupts a slow recursive CTE with `door-timeout`.
    {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            timeout: Some(Duration::from_millis(800)),
            ..Default::default()
        };
        cfg.databases.insert(
            "events".into(),
            DatabaseResource {
                seed: String::new(),
                source_path: None,
                grants: rw,
            },
        );
        let sql_route = DoorRoute {
            door: "app".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            db_grants: BTreeMap::from([("events".into(), rw)]),
            ..Default::default()
        };
        cfg.routes.insert(
            ("setup.prompt.md".into(), "fast_sql".into()),
            sql_route.clone(),
        );
        cfg.routes
            .insert(("setup.prompt.md".into(), "slow_sql".into()), sql_route);
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("app".into(), proj.exec()).unwrap();
        // Step 1 proves setup and normal SQL execution succeed on this process.
        let warm = pool
            .run(
                Call {
                    prompt: "setup.prompt.md".into(),
                    op: "fast_sql".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap();
        assert_eq!(warm.result["rows"], json!([[1]]));
        // Step 2 runs on the already-set-up process and must be interrupted by the SQL watchdog.
        let started = std::time::Instant::now();
        assert_eq!(
            pool.run(
                Call {
                    prompt: "setup.prompt.md".into(),
                    op: "slow_sql".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap_err()
            .to_string(),
            "door-timeout"
        );
        assert!(started.elapsed() < Duration::from_secs(2));
    }
}

#[test]
fn fixed_clock_covers_schema_defaults_triggers_subsec_modifiers_wal_backup_and_db_page_caps() {
    let tmp = tempdir().unwrap();

    // 1. WAL-mode source DB with an ACTIVE uncheckpointed writer AND schema DEFAULT CURRENT_TIMESTAMP + trigger!
    let wal_src_path = tmp.path().join("wal_schema.sqlite");
    let live_writer = Connection::open(&wal_src_path).unwrap();
    live_writer
        .execute_batch(
            "PRAGMA journal_mode = WAL;
             PRAGMA wal_autocheckpoint = 0;
             CREATE TABLE events (
               id INTEGER PRIMARY KEY,
               label TEXT NOT NULL,
               created_ts TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
               created_d TEXT NOT NULL DEFAULT CURRENT_DATE,
               created_t TEXT NOT NULL DEFAULT CURRENT_TIME
             );
             CREATE TABLE audit (
               event_id INTEGER NOT NULL,
               logged_at TEXT NOT NULL
             );
             CREATE TRIGGER trg_audit AFTER INSERT ON events BEGIN
               INSERT INTO audit (event_id, logged_at) VALUES (NEW.id, CURRENT_TIMESTAMP);
             END;
             INSERT INTO events (id, label, created_ts, created_d, created_t)
               VALUES (1, 'uncheckpointed-wal-row', '2020-01-01 00:00:00', '2020-01-01', '00:00:00');",
        )
        .unwrap();

    let app_path = tmp.path().join("round2.mjs");
    fs::write(
        &app_path,
        r#"
export async function test_schema_and_subsec(_input, ports) {
  await ports.call('sql.local_query', {
    resource: 'waldb',
    sql: 'INSERT INTO events (id, label) VALUES (?, ?)',
    params: [2, 'from-door'],
  });
  const events = await ports.call('sql.local_query', {
    resource: 'waldb',
    sql: 'SELECT id, label, created_ts, created_d, created_t FROM events ORDER BY id',
    params: [],
  });
  const audits = await ports.call('sql.local_query', {
    resource: 'waldb',
    sql: 'SELECT event_id, logged_at FROM audit ORDER BY event_id',
    params: [],
  });
  const subsec = await ports.call('sql.local_query', {
    resource: 'waldb',
    sql: `SELECT
            datetime('subsec') AS dt_sub,
            datetime('subsecond') AS dt_subsecond,
            datetime(?) AS dt_bound_sub,
            unixepoch('subsec') AS u_sub,
            julianday('subsec') AS jd_sub,
            strftime('%Y-%m-%d %H:%M:%f', 'subsec') AS sf_sub`,
    params: ['subsec'],
  });
  const seeded = await ports.call('sql.local_query', {
    resource: 'seeddb',
    sql: 'SELECT id, ts FROM seeded ORDER BY id',
    params: [],
  });
  const toObjs = q => q.rows.map(r => Object.fromEntries(q.columns.map((c, i) => [c, r[i]])));
  return { events: toObjs(events), audits: toObjs(audits), subsec: toObjs(subsec)[0], seeded: toObjs(seeded) };
}
export async function fill_db(_input, ports) {
  return ports.call('sql.local_query', {
    resource: 'waldb',
    sql: 'WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < 500) INSERT INTO dump(id, blob) SELECT x, randomblob(100000) FROM c RETURNING id',
    params: [],
  });
}
"#,
    )
    .unwrap();
    let proj = js_door(&app_path);
    let rw = DbGrants {
        read: true,
        write: true,
    };
    let fixed = "2026-01-15T12:00:00.250Z";

    // Mount WAL source DB + seeded DB, supplying fixed_time ONLY via bind_with_setup!
    let mut cfg = DoorConfig {
        local_test_mode: true,
        ..Default::default()
    };
    cfg.databases.insert(
        "waldb".into(),
        DatabaseResource {
            seed: "CREATE TABLE dump (id INTEGER PRIMARY KEY, blob BLOB);".into(),
            source_path: Some(wal_src_path.clone()),
            grants: rw,
        },
    );
    cfg.databases.insert(
        "seeddb".into(),
        DatabaseResource {
            seed: "CREATE TABLE seeded (id INTEGER PRIMARY KEY, ts TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP);
                   INSERT INTO seeded (id) VALUES (1);"
                .into(),
            source_path: None,
            grants: rw,
        },
    );
    let route = DoorRoute {
        door: "app".into(),
        actions: BTreeSet::from(["sql.local_query".into()]),
        db_grants: BTreeMap::from([("waldb".into(), rw), ("seeddb".into(), rw)]),
        ..Default::default()
    };
    cfg.routes.insert(
        ("r2.prompt.md".into(), "test_schema_and_subsec".into()),
        route.clone(),
    );
    cfg.routes
        .insert(("r2.prompt.md".into(), "fill_db".into()), route);

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind_with_setup(
        "app".into(),
        proj.exec(),
        DoorSetup {
            file: Some("round2.mjs".into()),
            fixed_time: Some(fixed.into()),
            ..Default::default()
        },
    )
    .unwrap();

    let res = pool
        .run(
            Call {
                prompt: "r2.prompt.md".into(),
                op: "test_schema_and_subsec".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();

    // Uncheckpointed WAL row 1 is present, and new row 2 got fixed UTC defaults!
    assert_eq!(
        res.result["events"],
        json!([
            {"id": 1, "label": "uncheckpointed-wal-row", "created_ts": "2020-01-01 00:00:00", "created_d": "2020-01-01", "created_t": "00:00:00"},
            {"id": 2, "label": "from-door", "created_ts": "2026-01-15 12:00:00", "created_d": "2026-01-15", "created_t": "12:00:00"}
        ])
    );
    // Schema trigger firing on INSERT also used fixed UTC clock!
    assert_eq!(
        res.result["audits"][1],
        json!({"event_id": 2, "logged_at": "2026-01-15 12:00:00"})
    );
    // Late-bound bind_with_setup fixed_time also governed seeddb's seeded DEFAULT CURRENT_TIMESTAMP!
    assert_eq!(
        res.result["seeded"],
        json!([{"id": 1, "ts": "2026-01-15 12:00:00"}])
    );
    // Implicit-current-time 'subsec'/'subsecond' forms all return the fixed fractional instant!
    let sub = &res.result["subsec"];
    assert_eq!(sub["dt_sub"], "2026-01-15 12:00:00.250");
    assert_eq!(sub["dt_subsecond"], "2026-01-15 12:00:00.250");
    assert_eq!(sub["dt_bound_sub"], "2026-01-15 12:00:00.250");
    assert_eq!(sub["sf_sub"], "2026-01-15 12:00:00.250");
    assert!((sub["u_sub"].as_f64().unwrap() - 1768478400.25).abs() < 0.01);
    assert!((sub["jd_sub"].as_f64().unwrap() - 2461056.0).abs() < 0.001);

    // Runaway INSERT ... randomblob(...) RETURNING hits DB page/temp cap -> door-result-limit (no OOM!)
    let fill_err = pool
        .run(
            Call {
                prompt: "r2.prompt.md".into(),
                op: "fill_db".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap_err()
        .to_string();
    assert_eq!(fill_err, "door-result-limit");

    // Original WAL source DB still has ONLY row 1!
    let src_count: i64 = live_writer
        .query_row("SELECT COUNT(*) FROM events", [], |r| r.get(0))
        .unwrap();
    assert_eq!(src_count, 1);
    drop(live_writer);

    // Leap-second fixed_time is rejected cleanly.
    let leap_cfg = DoorConfig {
        fixed_time: Some("2026-01-15T23:59:60Z".into()),
        ..Default::default()
    };
    assert_eq!(
        DoorPool::new(leap_cfg, "").err().unwrap().to_string(),
        "door-invalid-setup"
    );

    // Spoofed `door-timeout` or mixed `setup_ok`+`error` ack is rejected as `door-invalid-frame`.
    for raw_ack in [
        r#"{"v":"pdd.door.v2","error":{"code":"door-timeout"}}"#,
        r#"{"v":"pdd.door.v2","setup_ok":true,"error":{"code":"bad"}}"#,
    ] {
        let bad_py = DoorProject::new(&[
            "python3",
            "-u",
            "-c",
            &format!("import sys; next(sys.stdin); print({raw_ack:?}, flush=True)"),
        ]);
        let mut scfg = DoorConfig::default();
        scfg.routes.insert(
            ("ack.prompt.md".into(), "go".into()),
            DoorRoute {
                door: "ack".into(),
                ..Default::default()
            },
        );
        let mut spool = DoorPool::new(scfg, "").unwrap();
        spool
            .bind_with_setup("ack".into(), bad_py.exec(), DoorSetup::default())
            .unwrap();
        assert_eq!(
            spool
                .run(
                    Call {
                        prompt: "ack.prompt.md".into(),
                        op: "go".into(),
                        input: Value::Null,
                    },
                    false,
                )
                .unwrap_err()
                .to_string(),
            "door-invalid-frame",
            "raw_ack={raw_ack}"
        );
    }
}

#[test]
fn round3_late_clock_guard_relative_js_target_bounded_cli_and_nested_sql_timeout() {
    let tmp = tempdir().unwrap();

    // 1. Relative JS module target binding resolves against workspace root (not scratch cwd!)
    {
        let root = tempdir().unwrap();
        let state = tempdir().unwrap();
        let src_dir = root.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        let app_file = src_dir.join("rel_app.mjs");
        fs::write(
            &app_file,
            r#"
export async function ping(input, ports) {
  const row = await ports.call('sql.local_query', {
    resource: 'db',
    sql: "SELECT CURRENT_TIMESTAMP, timediff('now', '2026-01-14 12:00:00') AS td, :CURRENT_TIMESTAMP AS param_val",
    params: { CURRENT_TIMESTAMP: 'param-ok' },
  });
  return { input, row: Object.fromEntries(row.columns.map((name, i) => [name, row.rows[0][i]])) };
}
"#,
        )
        .unwrap();
        fs::write(root.path().join("app.prompt.md"), "rel").unwrap();
        let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
        // Notice: `src/rel_app.mjs` is RELATIVE (not absolute)!
        let b = binding(
            "door",
            &["node", runner.to_str().unwrap(), "src/rel_app.mjs"],
        );
        fs::write(
            root.path().join("pdd.json"),
            serde_json::to_vec(&b).unwrap(),
        )
        .unwrap();
        let ws = Workspace::at(
            root.path(),
            state.path(),
            BTreeMap::from([("unit".into(), b)]),
        )
        .unwrap();
        let unit = Unit::new(
            Some("app.prompt.md".into()),
            Default::default(),
            ["src/rel_app.mjs".into()].into(),
            ["pdd.json".into()].into(),
        );
        let snapshot = unit.capture(root.path()).unwrap();
        ws.record_pass("unit", &snapshot, Origin::LocalPddBuild)
            .unwrap();
        let exec = Executor::verified(
            ws,
            vec![Required {
                stem: "unit".into(),
                snapshot,
                policy: Policy::default(),
            }],
        )
        .unwrap();

        let rw = DbGrants {
            read: true,
            write: true,
        };
        let mut cfg = DoorConfig {
            local_test_mode: true,
            fixed_time: Some("2026-01-15T12:00:00Z".into()),
            ..Default::default()
        };
        cfg.databases.insert(
            "db".into(),
            DatabaseResource {
                seed: String::new(),
                source_path: None,
                grants: rw,
            },
        );
        cfg.routes.insert(
            ("rel.prompt.md".into(), "ping".into()),
            DoorRoute {
                door: "app".into(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                db_grants: BTreeMap::from([("db".into(), rw)]),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind_with_setup(
            "app".into(),
            exec,
            DoorSetup {
                file: Some("src/rel_app.mjs".into()),
                file_hashes: Some(BTreeMap::from([(
                    "src/rel_app.mjs".into(),
                    sha256_file(&app_file),
                )])),
                ..Default::default()
            },
        )
        .unwrap();
        let out = pool
            .run(
                Call {
                    prompt: "rel.prompt.md".into(),
                    op: "ping".into(),
                    input: json!("hi"),
                },
                false,
            )
            .unwrap();
        assert_eq!(out.result["input"], "hi");
        // Verify unaliased CURRENT_TIMESTAMP column name AND :CURRENT_TIMESTAMP named param AND timediff!
        assert_eq!(
            out.result["row"]["CURRENT_TIMESTAMP"],
            "2026-01-15 12:00:00"
        );
        assert_eq!(out.result["row"]["param_val"], "param-ok");
        assert_eq!(out.result["row"]["td"], "+0000-00-01 00:00:00.000");
    }

    // 2. Late bind_with_setup introducing fixed_time AFTER a retained run_case is rejected
    //    and NEVER wipes previously retained database writes!
    {
        let mod_path = tmp.path().join("late_clock.mjs");
        fs::write(
            &mod_path,
            r#"
export async function save(_input, ports) {
  await ports.call('sql.local_query', {
    resource: 'db',
    sql: 'INSERT INTO notes (id, text) VALUES (?, ?)',
    params: [1, 'retained'],
  });
  return 'saved';
}
export async function list(_input, ports) {
  return ports.call('sql.local_query', {
    resource: 'db',
    sql: 'SELECT id, text FROM notes ORDER BY id',
    params: [],
  });
}
"#,
        )
        .unwrap();
        let proj = js_door(&mod_path);
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "db".into(),
            DatabaseResource {
                seed: "CREATE TABLE notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL);".into(),
                source_path: None,
                grants: rw,
            },
        );
        let route = DoorRoute {
            door: "app".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            db_grants: BTreeMap::from([("db".into(), rw)]),
            ..Default::default()
        };
        cfg.routes
            .insert(("n.prompt.md".into(), "save".into()), route.clone());
        cfg.routes
            .insert(("n.prompt.md".into(), "list".into()), route);

        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("app".into(), proj.exec()).unwrap();
        pool.run_case(
            vec![Call {
                prompt: "n.prompt.md".into(),
                op: "save".into(),
                input: Value::Null,
            }],
            false,
        )
        .unwrap();

        // Now all wires were shut down by run_case; trying to inject fixed_time MUST fail!
        assert_eq!(
            pool.bind_with_setup(
                "app".into(),
                proj.exec(),
                DoorSetup {
                    fixed_time: Some("2026-01-15T12:00:00Z".into()),
                    ..Default::default()
                },
            )
            .unwrap_err()
            .to_string(),
            "door-invalid-setup"
        );
        // Retained row is still intact!
        pool.bind("app".into(), proj.exec()).unwrap();
        let listed = pool
            .run(
                Call {
                    prompt: "n.prompt.md".into(),
                    op: "list".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap();
        assert_eq!(listed.result["rows"], json!([[1, "retained"]]));
    }

    // 3. Nested invoke SQL write timeout preserves `door-timeout` (never masked by rollback error).
    {
        let parent_path = tmp.path().join("parent_to.mjs");
        let child_path = tmp.path().join("child_to.mjs");
        fs::write(
            &parent_path,
            r#"
export async function warm(_input, ports) {
  return ports.invoke('child.prompt.md', 'fast', {});
}
export async function run(_input, ports) {
  return ports.invoke('child.prompt.md', 'slow_write', {});
}
"#,
        )
        .unwrap();
        fs::write(
            &child_path,
            r#"
export async function fast(_input, ports) {
  return ports.call('sql.local_query', { resource: 'db', sql: 'SELECT 1 AS ok', params: [] });
}
export async function slow_write(_input, ports) {
  return ports.call('sql.local_query', {
    resource: 'db',
    sql: 'WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < 50000000) INSERT INTO sink(id) SELECT x FROM c',
    params: [],
  });
}
"#,
        )
        .unwrap();
        let p_proj = js_door(&parent_path);
        let c_proj = js_door(&child_path);
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let mut cfg = DoorConfig {
            local_test_mode: true,
            timeout: Some(Duration::from_millis(800)),
            ..Default::default()
        };
        cfg.databases.insert(
            "db".into(),
            DatabaseResource {
                seed: "CREATE TABLE sink (id INTEGER PRIMARY KEY);".into(),
                source_path: None,
                grants: rw,
            },
        );
        cfg.routes.insert(
            ("parent.prompt.md".into(), "warm".into()),
            DoorRoute {
                door: "parent".into(),
                invokes: BTreeSet::from([("child.prompt.md".into(), "fast".into())]),
                ..Default::default()
            },
        );
        cfg.routes.insert(
            ("parent.prompt.md".into(), "run".into()),
            DoorRoute {
                door: "parent".into(),
                invokes: BTreeSet::from([("child.prompt.md".into(), "slow_write".into())]),
                ..Default::default()
            },
        );
        for op in ["fast", "slow_write"] {
            cfg.routes.insert(
                ("child.prompt.md".into(), op.into()),
                DoorRoute {
                    door: "child".into(),
                    actions: BTreeSet::from(["sql.local_query".into()]),
                    db_grants: BTreeMap::from([("db".into(), rw)]),
                    ..Default::default()
                },
            );
        }
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("parent".into(), p_proj.exec()).unwrap();
        pool.bind("child".into(), c_proj.exec()).unwrap();
        // Warm up both doors so setup succeeds first.
        pool.run(
            Call {
                prompt: "parent.prompt.md".into(),
                op: "warm".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();
        // Now nested slow SQL write must return `door-timeout` (or `door-result-limit` if page cap hits first),
        // never masked as `door-db-operation-failed`.
        let nested_err = pool
            .run(
                Call {
                    prompt: "parent.prompt.md".into(),
                    op: "run".into(),
                    input: Value::Null,
                },
                false,
            )
            .unwrap_err()
            .to_string();
        assert!(
            nested_err == "door-timeout" || nested_err == "door-result-limit",
            "expected door-timeout or door-result-limit, got {nested_err}"
        );
    }

    // 4. Executor::cli_with_timeout bounds infinite loops, background grandchildren holding stdout,
    //    and runaway stdout output.
    // Helper keeping TempDirs cleanly dropped at end of scope:
    let run_cli_case =
        |args: &[&str], timeout: Duration| -> std::io::Result<std::process::Output> {
            let root = tempdir().unwrap();
            let state = tempdir().unwrap();
            fs::write(root.path().join("app.prompt.md"), "cli").unwrap();
            fs::write(root.path().join("source"), "v1").unwrap();
            let b = binding("cli", args);
            fs::write(
                root.path().join("pdd.json"),
                serde_json::to_vec(&b).unwrap(),
            )
            .unwrap();
            let ws = Workspace::at(
                root.path(),
                state.path(),
                BTreeMap::from([("unit".into(), b)]),
            )
            .unwrap();
            let unit = Unit::new(
                Some("app.prompt.md".into()),
                Default::default(),
                ["source".into()].into(),
                ["pdd.json".into()].into(),
            );
            let snapshot = unit.capture(root.path()).unwrap();
            ws.record_pass("unit", &snapshot, Origin::LocalPddBuild)
                .unwrap();
            let exec = Executor::verified(
                ws,
                vec![Required {
                    stem: "unit".into(),
                    snapshot,
                    policy: Policy::default(),
                }],
            )
            .unwrap();
            exec.cli_with_timeout(&[], b"", timeout)
        };

    // 4a. Infinite-loop CLI times out cleanly
    let started = std::time::Instant::now();
    assert_eq!(
        run_cli_case(
            &["python3", "-c", "import time; time.sleep(30)"],
            Duration::from_millis(150)
        )
        .unwrap_err()
        .to_string(),
        "cli-timeout"
    );
    assert!(started.elapsed() < Duration::from_secs(2));

    // 4b. CLI spawning a background grandchild holding stdout exits cleanly on timeout AND kills grandchild!
    let gc_pid_file = tmp.path().join("cli_gc.pid");
    let gc_pid_tmp = tmp.path().join("cli_gc.pid.tmp");
    let gc_script = format!(
        r#"import os, subprocess; p = subprocess.Popen(["python3", "-c", "import time; time.sleep(30)"]); f = open({:?}, "w"); f.write(str(p.pid)); f.flush(); f.close(); os.replace({:?}, {:?})"#,
        gc_pid_tmp.to_str().unwrap(),
        gc_pid_tmp.to_str().unwrap(),
        gc_pid_file.to_str().unwrap()
    );
    let started2 = std::time::Instant::now();
    assert_eq!(
        run_cli_case(&["python3", "-c", &gc_script], Duration::from_millis(1_500))
            .unwrap_err()
            .to_string(),
        "cli-timeout"
    );
    assert!(started2.elapsed() < Duration::from_secs(6));
    #[cfg(unix)]
    {
        let raw = fs::read_to_string(&gc_pid_file).expect("cli grandchild pid recorded");
        let gc_pid: libc::pid_t = raw.trim().parse().unwrap();
        let mut alive = true;
        for _ in 0..40 {
            if unsafe { libc::kill(gc_pid, 0) } != 0 {
                alive = false;
                break;
            }
            std::thread::sleep(Duration::from_millis(25));
        }
        assert!(
            !alive,
            "CLI grandchild pid {gc_pid} must be killed by process-group teardown"
        );
    }

    // 4c. CLI flooding >4 MiB stdout aborts with `cli-output-limit`
    assert_eq!(
        run_cli_case(
            &[
                "python3",
                "-c",
                "import sys; sys.stdout.buffer.write(b'x' * (5 * 1024 * 1024))"
            ],
            Duration::from_secs(5),
        )
        .unwrap_err()
        .to_string(),
        "cli-output-limit"
    );
}

#[test]
fn round4_blob_nul_fixed_clock_single_dirty_db_ordering_escaped_door_target_and_cli_bg_cleanup() {
    let tmp = tempdir().unwrap();

    // 1. SQLite BLOB (x'6e6f77') and NUL-terminated char(110,111,119,0) clock inputs use fixed_time!
    let app_path = tmp.path().join("blob_clock.mjs");
    fs::write(
        &app_path,
        r#"
export async function check(_input, ports) {
  const r = await ports.call('sql.local_query', {
    resource: 'db',
    sql: "SELECT datetime(x'6e6f77') AS hex_now, datetime(char(110,111,119,0)) AS nul_now, datetime(CAST(? AS BLOB)) AS cast_blob_now",
    params: ['now'],
  });
  return Object.fromEntries(r.columns.map((name, i) => [name, r.rows[0][i]]));
}
"#,
    )
    .unwrap();
    let proj = js_door(&app_path);
    let rw = DbGrants {
        read: true,
        write: true,
    };
    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-01-15T12:00:00Z".into()),
        ..Default::default()
    };
    cfg.databases.insert(
        "db".into(),
        DatabaseResource {
            seed: String::new(),
            source_path: None,
            grants: rw,
        },
    );
    cfg.routes.insert(
        ("bc.prompt.md".into(), "check".into()),
        DoorRoute {
            door: "app".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            db_grants: BTreeMap::from([("db".into(), rw)]),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("app".into(), proj.exec()).unwrap();
    let out = pool
        .run(
            Call {
                prompt: "bc.prompt.md".into(),
                op: "check".into(),
                input: Value::Null,
            },
            false,
        )
        .unwrap();
    assert_eq!(out.result["hex_now"], "2026-01-15 12:00:00");
    assert_eq!(out.result["nul_now"], "2026-01-15 12:00:00");
    assert_eq!(out.result["cast_blob_now"], "2026-01-15 12:00:00");

    // 2. Host-reserved door-* setup error codes (other than door-hash-mismatch) cannot be spoofed.
    for spoof in [
        r#"{"v":"pdd.door.v2","error":{"code":"door-resource-denied"}}"#,
        r#"{"v":"pdd.door.v2","error":{"code":"door-cycle"}}"#,
    ] {
        let bad_py = DoorProject::new(&[
            "python3",
            "-u",
            "-c",
            &format!("import sys; next(sys.stdin); print({spoof:?}, flush=True)"),
        ]);
        let mut scfg = DoorConfig::default();
        scfg.routes.insert(
            ("ack.prompt.md".into(), "go".into()),
            DoorRoute {
                door: "ack".into(),
                ..Default::default()
            },
        );
        let mut spool = DoorPool::new(scfg, "").unwrap();
        spool
            .bind_with_setup("ack".into(), bad_py.exec(), DoorSetup::default())
            .unwrap();
        assert_eq!(
            spool
                .run(
                    Call {
                        prompt: "ack.prompt.md".into(),
                        op: "go".into(),
                        input: Value::Null,
                    },
                    false,
                )
                .unwrap_err()
                .to_string(),
            "door-invalid-frame",
            "spoof={spoof}"
        );
    }

    // 3. Relative door target containing `..` escaping workspace root is refused with `permission`.
    {
        let outer = tempdir().unwrap();
        let ws_root = outer.path().join("ws");
        fs::create_dir_all(&ws_root).unwrap();
        fs::write(
            outer.path().join("outside.mjs"),
            "export function x() { return 1; }\n",
        )
        .unwrap();
        fs::write(ws_root.join("app.prompt.md"), "esc").unwrap();
        fs::write(ws_root.join("source"), "v1").unwrap();
        let state = tempdir().unwrap();
        let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
        let b = binding(
            "door",
            &["node", runner.to_str().unwrap(), "../outside.mjs"],
        );
        fs::write(ws_root.join("pdd.json"), serde_json::to_vec(&b).unwrap()).unwrap();
        let ws =
            Workspace::at(&ws_root, state.path(), BTreeMap::from([("unit".into(), b)])).unwrap();
        let unit = Unit::new(
            Some("app.prompt.md".into()),
            Default::default(),
            ["source".into()].into(),
            ["pdd.json".into()].into(),
        );
        let snapshot = unit.capture(&ws_root).unwrap();
        ws.record_pass("unit", &snapshot, Origin::LocalPddBuild)
            .unwrap();
        let exec = Executor::verified(
            ws,
            vec![Required {
                stem: "unit".into(),
                snapshot,
                policy: Policy::default(),
            }],
        )
        .unwrap();
        let mut ecfg = DoorConfig::default();
        ecfg.routes.insert(
            ("esc.prompt.md".into(), "x".into()),
            DoorRoute {
                door: "app".into(),
                ..Default::default()
            },
        );
        let mut epool = DoorPool::new(ecfg, "").unwrap();
        assert_eq!(
            epool.bind("app".into(), exec).unwrap_err().to_string(),
            "permission"
        );
    }

    // 4. Successful CLI run (exit 0) that spawns a detached-stdio background grandchild still kills it!
    #[cfg(unix)]
    {
        let bg_pid_file = tmp.path().join("cli_bg_exit0.pid");
        let script = format!(
            r#"import subprocess; p = subprocess.Popen(["python3", "-c", "import time; time.sleep(30)"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); open({:?}, "w").write(str(p.pid)); print("done")"#,
            bg_pid_file.to_str().unwrap()
        );
        let root = tempdir().unwrap();
        let state = tempdir().unwrap();
        fs::write(root.path().join("app.prompt.md"), "cli").unwrap();
        fs::write(root.path().join("source"), "v1").unwrap();
        let b = binding("cli", &["python3", "-c", &script]);
        fs::write(
            root.path().join("pdd.json"),
            serde_json::to_vec(&b).unwrap(),
        )
        .unwrap();
        let ws = Workspace::at(
            root.path(),
            state.path(),
            BTreeMap::from([("unit".into(), b)]),
        )
        .unwrap();
        let unit = Unit::new(
            Some("app.prompt.md".into()),
            Default::default(),
            ["source".into()].into(),
            ["pdd.json".into()].into(),
        );
        let snapshot = unit.capture(root.path()).unwrap();
        ws.record_pass("unit", &snapshot, Origin::LocalPddBuild)
            .unwrap();
        let exec = Executor::verified(
            ws,
            vec![Required {
                stem: "unit".into(),
                snapshot,
                policy: Policy::default(),
            }],
        )
        .unwrap();
        let out = exec
            .cli_with_timeout(&[], b"", Duration::from_secs(5))
            .unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, b"done\n");
        let raw = fs::read_to_string(&bg_pid_file).expect("bg pid recorded");
        let bg_pid: libc::pid_t = raw.trim().parse().unwrap();
        let mut alive = true;
        for _ in 0..40 {
            if unsafe { libc::kill(bg_pid, 0) } != 0 {
                alive = false;
                break;
            }
            std::thread::sleep(Duration::from_millis(25));
        }
        assert!(
            !alive,
            "background grandchild pid {bg_pid} must be killed on CLI exit"
        );
    }
}

#[test]
fn round4_write_only_authorizer_default_fk_shutdown_setup_reset_and_root_flag_guard() {
    let tmp = tempdir().unwrap();

    // 1. Write-only grant blocks SELECT subqueries and INSERT ... SELECT at SQLite authorizer
    //    for BOTH sql.local_query and named sql.execute, while permitting ordinary DML.
    let sql_mod = tmp.path().join("wo_auth.mjs");
    fs::write(
        &sql_mod,
        r#"
export async function execLocal(input, ports) {
  return ports.call('sql.local_query', {
    resource: 'app',
    sql: input.sql,
    params: input.params ?? [],
  });
}
export async function execNamed(input, ports) {
  return ports.call('sql.execute', {
    resource: 'app',
    statement: input.statement,
    params: input.params ?? [],
  });
}
"#,
    )
    .unwrap();
    let proj = js_door(&sql_mod);
    let mut cfg = DoorConfig {
        local_test_mode: true,
        ..Default::default()
    };
    cfg.databases.insert(
        "app".into(),
        DatabaseResource {
            // Deliberately attempt to disable foreign_keys in seed SQL; host must re-enable & verify!
            seed: "PRAGMA foreign_keys = OFF;
                   CREATE TABLE secrets (val TEXT);
                   INSERT INTO secrets VALUES ('top-secret');
                   CREATE TABLE logs (id INTEGER PRIMARY KEY, note TEXT);
                   CREATE TABLE parents (id INTEGER PRIMARY KEY);
                   INSERT INTO parents VALUES (1);
                   CREATE TABLE items (
                     id INTEGER PRIMARY KEY,
                     parent_id INTEGER NOT NULL REFERENCES parents(id) DEFERRABLE INITIALLY DEFERRED,
                     note TEXT
                   );
                   INSERT INTO items VALUES (1, 1, 'init');"
                .into(),
            source_path: None,
            grants: DbGrants {
                read: false,
                write: true,
            },
        },
    );
    cfg.statements.insert(
        "exfil_update".into(),
        "UPDATE items SET note = (SELECT val FROM secrets LIMIT 1) WHERE id = ?".into(),
    );
    cfg.statements.insert(
        "ordinary_update".into(),
        "UPDATE items SET note = ? WHERE id = ?".into(),
    );
    cfg.statements.insert(
        "bad_fk_insert".into(),
        "INSERT INTO items (id, parent_id, note) VALUES (?, ?, ?)".into(),
    );
    for op in ["execLocal", "execNamed"] {
        cfg.routes.insert(
            ("wo.prompt.md".into(), op.into()),
            DoorRoute {
                door: "wo".into(),
                actions: BTreeSet::from(["sql.local_query".into(), "sql.execute".into()]),
                db_grants: BTreeMap::from([(
                    "app".into(),
                    DbGrants {
                        read: false,
                        write: true,
                    },
                )]),
                ..Default::default()
            },
        );
    }
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("wo".into(), proj.exec()).unwrap();

    // Ordinary UPDATE succeeds on write-only resource (both named and local).
    let ok_named = pool
        .run(
            Call {
                prompt: "wo.prompt.md".into(),
                op: "execNamed".into(),
                input: json!({"statement": "ordinary_update", "params": ["updated", 1]}),
            },
            false,
        )
        .unwrap();
    assert_eq!(ok_named.result["affectedRows"], json!(1));

    // Blind INSERT via sql.local_query succeeds on write-only resource.
    let ok_local = pool
        .run(
            Call {
                prompt: "wo.prompt.md".into(),
                op: "execLocal".into(),
                input: json!({"sql": "INSERT INTO logs (id, note) VALUES (?, ?)", "params": [2, "blind-insert"]}),
            },
            false,
        )
        .unwrap();
    assert_eq!(ok_local.result["affectedRows"], json!(1));

    // Conditional WHERE-predicate UPDATE via sql.local_query is denied on write-only resource
    // (prevents 1-bit-per-query exfiltration of hidden columns through affectedRows).
    let err_where_probe = pool
        .run(
            Call {
                prompt: "wo.prompt.md".into(),
                op: "execLocal".into(),
                input: json!({"sql": "UPDATE items SET note = note WHERE note LIKE ?", "params": ["u%"]}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(err_where_probe.to_string(), "door-sql-grant-denied");
    pool.bind("wo".into(), proj.exec()).unwrap();

    // Subquery exfiltration fails at authorizer on BOTH sql.local_query and named sql.execute!
    let err_local_sub = pool
        .run(
            Call {
                prompt: "wo.prompt.md".into(),
                op: "execLocal".into(),
                input: json!({
                    "sql": "UPDATE items SET note = (SELECT val FROM secrets LIMIT 1) WHERE id = ?",
                    "params": [1]
                }),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(err_local_sub.to_string(), "door-sql-grant-denied");
    pool.bind("wo".into(), proj.exec()).unwrap();

    let err_local_ins_sel = pool
        .run(
            Call {
                prompt: "wo.prompt.md".into(),
                op: "execLocal".into(),
                input: json!({
                    "sql": "INSERT INTO items (id, parent_id, note) SELECT 9, 1, val FROM secrets",
                    "params": []
                }),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(err_local_ins_sel.to_string(), "door-sql-grant-denied");
    pool.bind("wo".into(), proj.exec()).unwrap();

    let err_named_sub = pool
        .run(
            Call {
                prompt: "wo.prompt.md".into(),
                op: "execNamed".into(),
                input: json!({"statement": "exfil_update", "params": [1]}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(err_named_sub.to_string(), "door-sql-grant-denied");
    pool.bind("wo".into(), proj.exec()).unwrap();

    // 2. Default foreign_keys=ON enforcement catches deferred FK violation even though seed ran
    //    `PRAGMA foreign_keys = OFF;` and caller never enabled foreign keys manually!
    let fk_err = pool
        .run(
            Call {
                prompt: "wo.prompt.md".into(),
                op: "execNamed".into(),
                input: json!({"statement": "bad_fk_insert", "params": [2, 999, "orphan"]}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(fk_err.to_string(), "door-db-operation-failed");

    // 3. shutdown() clears per-binding setup overrides so a subsequent ordinary bind() does not
    //    inherit stale record: true from a prior bind_with_setup().
    let echo_mod = tmp.path().join("echo_reset.mjs");
    fs::write(
        &echo_mod,
        "export function ping(_input, ports) { return { rec: Boolean(ports.setup?.record) }; }\n",
    )
    .unwrap();
    let echo_proj = js_door(&echo_mod);
    let mut rcfg = DoorConfig::default();
    rcfg.routes.insert(
        ("echo.prompt.md".into(), "ping".into()),
        DoorRoute {
            door: "echo".into(),
            ..Default::default()
        },
    );
    let mut rpool = DoorPool::new(rcfg, "").unwrap();
    rpool
        .bind_with_setup(
            "echo".into(),
            echo_proj.exec(),
            DoorSetup {
                record: true,
                ..Default::default()
            },
        )
        .unwrap();
    let c1 = rpool
        .run(
            Call {
                prompt: "echo.prompt.md".into(),
                op: "ping".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert!(c1.recording.is_some());
    assert_eq!(c1.result["rec"], json!(true));
    rpool.shutdown();
    rpool.bind("echo".into(), echo_proj.exec()).unwrap();
    let c2 = rpool
        .run(
            Call {
                prompt: "echo.prompt.md".into(),
                op: "ping".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert!(c2.recording.is_none());
    assert_eq!(c2.result["rec"], json!(false));

    // 4. Executor rejects forged --root flags in untrusted door bindings.
    let ws_root = tmp.path().join("ws_forged");
    fs::create_dir_all(&ws_root).unwrap();
    let state = tempdir().unwrap();
    fs::write(ws_root.join("app.prompt.md"), "door").unwrap();
    fs::write(ws_root.join("source"), "v1").unwrap();
    fs::write(
        ws_root.join("app.mjs"),
        "export function ok() { return 1; }\n",
    )
    .unwrap();
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
    let b = binding(
        "door",
        &["node", runner.to_str().unwrap(), "--root", "/", "app.mjs"],
    );
    fs::write(ws_root.join("pdd.json"), serde_json::to_vec(&b).unwrap()).unwrap();
    let ws = Workspace::at(&ws_root, state.path(), BTreeMap::from([("unit".into(), b)])).unwrap();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit.capture(&ws_root).unwrap();
    ws.record_pass("unit", &snapshot, Origin::LocalPddBuild)
        .unwrap();
    let exec = Executor::verified(
        ws,
        vec![Required {
            stem: "unit".into(),
            snapshot,
            policy: Policy::default(),
        }],
    )
    .unwrap();
    let mut fcfg = DoorConfig::default();
    fcfg.routes.insert(
        ("f.prompt.md".into(), "ok".into()),
        DoorRoute {
            door: "app".into(),
            ..Default::default()
        },
    );
    let mut fpool = DoorPool::new(fcfg, "").unwrap();
    assert_eq!(
        fpool.bind("app".into(), exec).unwrap_err().to_string(),
        "permission"
    );
}

#[test]
fn round5_live_module_substitutions_cumulative_recording_budget_and_absolute_target_containment() {
    let tmp = tempdir().unwrap();

    // 1. Live end-to-end module substitutions (prompt + database) through DoorPool!
    let cart_mod = tmp.path().join("cart_sub.mjs");
    fs::write(
        &cart_mod,
        r#"
import tax from './tax';
import ordersDb from './orders-db';
export async function checkout(input) {
  const taxCents = await tax.compute({ amount: input.amount });
  const total = input.amount + taxCents;
  await ordersDb.execute('insert_order', [input.id, total]);
  const rows = await ordersDb.localQuery('SELECT id, total FROM orders ORDER BY id', []);
  return { total, rows: rows.rows };
}
"#,
    )
    .unwrap();
    let tax_mod = tmp.path().join("tax_sub.mjs");
    fs::write(
        &tax_mod,
        "export function compute(input) { return Math.round(input.amount * 0.1); }\n",
    )
    .unwrap();

    let cart_proj = js_door(&cart_mod);
    let tax_proj = js_door(&tax_mod);
    let mut cfg = DoorConfig {
        local_test_mode: true,
        ..Default::default()
    };
    let rw = DbGrants {
        read: true,
        write: true,
    };
    cfg.databases.insert(
        "orders".into(),
        DatabaseResource {
            seed: "CREATE TABLE orders (id INTEGER PRIMARY KEY, total INTEGER NOT NULL);".into(),
            source_path: None,
            grants: rw,
        },
    );
    cfg.statements.insert(
        "insert_order".into(),
        "INSERT INTO orders (id, total) VALUES (?, ?)".into(),
    );
    cfg.routes.insert(
        ("cart.prompt.md".into(), "checkout".into()),
        DoorRoute {
            door: "cart".into(),
            invokes: BTreeSet::from([("tax.prompt.md".into(), "compute".into())]),
            actions: BTreeSet::from(["sql.execute".into(), "sql.local_query".into()]),
            db_grants: BTreeMap::from([("orders".into(), rw)]),
            ..Default::default()
        },
    );
    cfg.routes.insert(
        ("tax.prompt.md".into(), "compute".into()),
        DoorRoute {
            door: "tax".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind_with_setup(
        "cart".into(),
        cart_proj.exec(),
        DoorSetup {
            file: Some("cart_sub.mjs".into()),
            file_hashes: Some(BTreeMap::from([(
                "cart_sub.mjs".into(),
                sha256_file(&cart_mod),
            )])),
            substitutions: BTreeMap::from([
                (
                    "./tax".into(),
                    Substitution {
                        kind: "prompt".into(),
                        prompt: Some("tax.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    },
                ),
                (
                    "./orders-db".into(),
                    Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("orders".into()),
                        ..Default::default()
                    },
                ),
            ]),
            ..Default::default()
        },
    )
    .unwrap();
    pool.bind("tax".into(), tax_proj.exec()).unwrap();

    let out = pool
        .run(
            Call {
                prompt: "cart.prompt.md".into(),
                op: "checkout".into(),
                input: json!({"id": 7, "amount": 500}),
            },
            false,
        )
        .unwrap();
    assert_eq!(out.transaction, "retain");
    assert_eq!(out.result["total"], json!(550));
    assert_eq!(out.result["rows"], json!([[7, 550]]));

    // 2. Cumulative per-turn recording byte budget trips `door-result-limit` and rolls back!
    let flood_mod = tmp.path().join("flood_rec.mjs");
    fs::write(
        &flood_mod,
        r#"
export async function flood(_input, ports) {
  await ports.call('sql.local_query', {
    resource: 'db',
    sql: 'INSERT INTO marker VALUES (1)',
    params: [],
  });
  // ~35 queries returning ~150 KiB each (~5.25 MiB > 4 MiB per-turn recording budget).
  for (let i = 0; i < 35; i += 1) {
    await ports.call('sql.local_query', {
      resource: 'db',
      sql: 'SELECT payload FROM blob_row',
      params: [],
    });
  }
  return 'done';
}
export async function countMarker(_input, ports) {
  const res = await ports.call('sql.local_query', {
    resource: 'db',
    sql: 'SELECT COUNT(*) AS c FROM marker',
    params: [],
  });
  return res.rows[0][0];
}
"#,
    )
    .unwrap();
    let flood_proj = js_door(&flood_mod);
    let mut fcfg = DoorConfig {
        local_test_mode: true,
        record: true,
        ..Default::default()
    };
    fcfg.databases.insert(
        "db".into(),
        DatabaseResource {
            seed: "CREATE TABLE marker (id INTEGER PRIMARY KEY);
                   CREATE TABLE blob_row (payload TEXT);
                   INSERT INTO blob_row VALUES (printf('%.*c', 150000, 'a'));"
                .into(),
            source_path: None,
            grants: rw,
        },
    );
    for op in ["flood", "countMarker"] {
        fcfg.routes.insert(
            ("flood.prompt.md".into(), op.into()),
            DoorRoute {
                door: "flood".into(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                db_grants: BTreeMap::from([("db".into(), rw)]),
                ..Default::default()
            },
        );
    }
    let mut fpool = DoorPool::new(fcfg, "").unwrap();
    fpool.bind("flood".into(), flood_proj.exec()).unwrap();
    let rec_err = fpool
        .run(
            Call {
                prompt: "flood.prompt.md".into(),
                op: "flood".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(rec_err.to_string(), "door-result-limit");

    // Rebind and confirm the speculative INSERT into `marker` was rolled back!
    fpool.bind("flood".into(), flood_proj.exec()).unwrap();
    let count = fpool
        .run(
            Call {
                prompt: "flood.prompt.md".into(),
                op: "countMarker".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(count.result, json!(0));

    // 3. Absolute door-v2-js.mjs target outside workspace root is rejected unconditionally!
    let outside_dir = tempdir().unwrap();
    let outside_mod = outside_dir.path().join("outside.mjs");
    fs::write(&outside_mod, "export function hi() { return 1; }\n").unwrap();
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
    let bad_proj = DoorProject::new(&[
        "node",
        runner.to_str().unwrap(),
        outside_mod.to_str().unwrap(),
    ]);
    let mut bcfg = DoorConfig::default();
    bcfg.routes.insert(
        ("out.prompt.md".into(), "hi".into()),
        DoorRoute {
            door: "out".into(),
            ..Default::default()
        },
    );
    let mut bpool = DoorPool::new(bcfg, "").unwrap();
    assert_eq!(
        bpool
            .bind("out".into(), bad_proj.exec())
            .unwrap_err()
            .to_string(),
        "permission"
    );
}

#[test]
fn round6_setup_only_fixed_time_seeds_lazily_and_public_contract_fields_populated() {
    let dir = tempdir().unwrap();

    // 1. Setup-only fixed_time with a clock-dependent seed CHECK constraint MUST succeed
    //    (DoorPool::new must not eagerly seed under the real wall clock before bind_with_setup).
    let clock_mod = dir.path().join("clock_seed.mjs");
    fs::write(
        &clock_mod,
        r#"
        export async function inspect(_input, ports) {
          const rows = await ports.call('sql.execute', {
            resource: 'ledger',
            statement: 'list_events',
            params: [],
          });
          const hostNow = await ports.call('clock.now', {});
          return { rows, hostNow, jsNow: new Date().toISOString() };
        }
        "#,
    )
    .unwrap();
    let proj = js_door(&clock_mod);
    let mut cfg = DoorConfig::default();
    cfg.databases.insert(
        "ledger".into(),
        DatabaseResource {
            seed: "CREATE TABLE events (
                     id INTEGER PRIMARY KEY,
                     ts TEXT NOT NULL DEFAULT (datetime('now')) CHECK (ts = '2026-01-15 12:00:00')
                   );
                   INSERT INTO events (id) VALUES (1);"
                .into(),
            source_path: None,
            grants: DbGrants {
                read: true,
                write: false,
            },
        },
    );
    cfg.statements
        .insert("list_events".into(), "SELECT id, ts FROM events".into());
    cfg.routes.insert(
        ("ledger.prompt.md".into(), "inspect".into()),
        DoorRoute {
            door: "ledger".into(),
            actions: BTreeSet::from(["sql.execute".into(), "clock.now".into()]),
            db_grants: BTreeMap::from([(
                "ledger".into(),
                DbGrants {
                    read: true,
                    write: false,
                },
            )]),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind_with_setup(
        "ledger".into(),
        proj.exec(),
        DoorSetup {
            fixed_time: Some("2026-01-15T12:00:00Z".into()),
            record: true,
            ..Default::default()
        },
    )
    .unwrap();

    let case = pool
        .run_case(
            vec![
                Call {
                    prompt: "ledger.prompt.md".into(),
                    op: "inspect".into(),
                    input: json!({}),
                },
                Call {
                    prompt: "ledger.prompt.md".into(),
                    op: "inspect".into(),
                    input: json!({}),
                },
            ],
            false,
        )
        .unwrap();

    let case_json = serde_json::to_value(&case).unwrap();
    assert_eq!(case_json["persistent_process"], json!(true));
    assert_eq!(case_json["transaction"], json!("retain"));
    assert_eq!(case_json["steps"][0]["setup_sent"], json!(true));
    assert_eq!(case_json["steps"][1]["setup_sent"], json!(false));
    assert_eq!(
        case_json["steps"][0]["clock"],
        json!("2026-01-15T12:00:00Z")
    );
    assert_eq!(case_json["steps"][0]["recorded"], json!(true));
    assert_eq!(case_json["steps"][0]["resource"], json!("ledger"));
    assert_eq!(
        case_json["steps"][0]["result"]["rows"],
        json!([{"id": 1, "ts": "2026-01-15 12:00:00"}])
    );

    // 2. Public `declared_error` contract field is populated when a declared nested error is caught.
    let parent_mod = dir.path().join("parent_decl.mjs");
    let child_mod = dir.path().join("child_decl.mjs");
    fs::write(
        &child_mod,
        r#"
        export function reserve() {
          const err = new Error('empty');
          err.code = 'OUT_OF_STOCK';
          throw err;
        }
        "#,
    )
    .unwrap();
    fs::write(
        &parent_mod,
        r#"
        export async function checkout(_input, ports) {
          try {
            await ports.invoke('inv.prompt.md', 'reserve', {});
            return { ok: true };
          } catch (e) {
            return { caught: e.code, declared: e.declared };
          }
        }
        "#,
    )
    .unwrap();
    let p_proj = js_door(&parent_mod);
    let c_proj = js_door(&child_mod);
    let mut dcfg = DoorConfig::default();
    dcfg.routes.insert(
        ("checkout.prompt.md".into(), "checkout".into()),
        DoorRoute {
            door: "parent".into(),
            invokes: BTreeSet::from([("inv.prompt.md".into(), "reserve".into())]),
            ..Default::default()
        },
    );
    dcfg.routes.insert(
        ("inv.prompt.md".into(), "reserve".into()),
        DoorRoute {
            door: "child".into(),
            errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
            ..Default::default()
        },
    );
    let mut dpool = DoorPool::new(dcfg, "").unwrap();
    dpool.bind("parent".into(), p_proj.exec()).unwrap();
    dpool.bind("child".into(), c_proj.exec()).unwrap();
    let decl_check = dpool
        .run(
            Call {
                prompt: "checkout.prompt.md".into(),
                op: "checkout".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    dpool.shutdown();
    let decl_json = serde_json::to_value(&decl_check).unwrap();
    assert_eq!(decl_json["setup_sent"], json!(true));
    assert_eq!(decl_json["recorded"], json!(false));
    assert_eq!(decl_json["declared_error"], json!("OUT_OF_STOCK"));
    assert_eq!(decl_json["transaction"], json!("retain"));
    assert_eq!(
        decl_json["result"],
        json!({"caught": "OUT_OF_STOCK", "declared": true})
    );

    // 3. Cross-platform Node.js Door subprocess-spawn refusal AND timeout teardown verification (#4452).
    let gc_script = dir.path().join("grandchild_door.mjs");
    fs::write(
        &gc_script,
        r#"
        import { spawn } from 'node:child_process';
        export function trySpawn() {
          spawn(process.execPath, ['-e', 'setTimeout(() => {}, 60000)'], {
            stdio: ['ignore', 'inherit', 'inherit'],
          });
          return 'spawned';
        }
        export function hangForever() {
          return new Promise(() => {});
        }
        "#,
    )
    .unwrap();
    let gc_proj = js_door(&gc_script);
    let mut gcfg = DoorConfig {
        timeout: Some(Duration::from_millis(600)),
        ..Default::default()
    };
    for op in ["trySpawn", "hangForever"] {
        gcfg.routes.insert(
            ("gc.prompt.md".into(), op.into()),
            DoorRoute {
                door: "gc".into(),
                ..Default::default()
            },
        );
    }
    let mut gpool = DoorPool::new(gcfg, "").unwrap();
    gpool.bind("gc".into(), gc_proj.exec()).unwrap();
    let spawn_err = gpool
        .run_case(
            vec![Call {
                prompt: "gc.prompt.md".into(),
                op: "trySpawn".into(),
                input: json!({}),
            }],
            true,
        )
        .unwrap_err();
    assert_eq!(
        spawn_err.to_string(),
        "door-application-error",
        "Node.js Door child_process.spawn must fail closed inside sandbox"
    );
    let mut gcfg2 = DoorConfig {
        timeout: Some(Duration::from_millis(600)),
        ..Default::default()
    };
    gcfg2.routes.insert(
        ("gc.prompt.md".into(), "hangForever".into()),
        DoorRoute {
            door: "gc".into(),
            ..Default::default()
        },
    );
    let mut gpool2 = DoorPool::new(gcfg2, "").unwrap();
    gpool2.bind("gc".into(), gc_proj.exec()).unwrap();
    let start = std::time::Instant::now();
    let err = gpool2
        .run_case(
            vec![Call {
                prompt: "gc.prompt.md".into(),
                op: "hangForever".into(),
                input: json!({}),
            }],
            true,
        )
        .unwrap_err();
    assert_eq!(err.to_string(), "door-timeout");
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "hanging Node door must be killed promptly, took {:?}",
        start.elapsed()
    );

    // 4. Case-level report budget bounds accumulated unrecorded `check.result` payloads (16 MiB cap).
    let big_mod = dir.path().join("big_res.mjs");
    fs::write(
        &big_mod,
        r#"
        const chunk = '\u0001'.repeat(35000); // 35k control chars -> 210 KiB JSON-escaped (< 256 KiB wire limit)
        export function blob() { return chunk; }
        "#,
    )
    .unwrap();
    let big_proj = js_door(&big_mod);
    let mut bcfg = DoorConfig::default();
    bcfg.routes.insert(
        ("big.prompt.md".into(), "blob".into()),
        DoorRoute {
            door: "big".into(),
            ..Default::default()
        },
    );
    let mut bpool = DoorPool::new(bcfg, "").unwrap();
    bpool.bind("big".into(), big_proj.exec()).unwrap();
    let steps = (0..90)
        .map(|_| Call {
            prompt: "big.prompt.md".into(),
            op: "blob".into(),
            input: json!({}),
        })
        .collect();
    let berr = bpool.run_case(steps, false).unwrap_err();
    assert_eq!(berr.to_string(), "door-result-limit");
}

#[test]
fn round7_empty_file_hashes_explicit_undeclared_error_and_http_build_hardening() {
    let dir = tempdir().unwrap();

    // 1. P1-01: Explicitly empty `file_hashes: {}` survives DoorSetup serde and fails closed.
    let parsed: DoorSetup = serde_json::from_str(r#"{"file_hashes":{}}"#).unwrap();
    assert_eq!(parsed.file_hashes, Some(BTreeMap::new()));
    let re_ser = serde_json::to_value(&parsed).unwrap();
    assert_eq!(re_ser["file_hashes"], json!({}));

    let noop_mod = dir.path().join("noop.mjs");
    fs::write(&noop_mod, "export function ok() { return 1; }\n").unwrap();
    let noop_proj = js_door(&noop_mod);
    let mut hcfg = DoorConfig::default();
    hcfg.routes.insert(
        ("noop.prompt.md".into(), "ok".into()),
        DoorRoute {
            door: "noop".into(),
            ..Default::default()
        },
    );
    let mut hpool = DoorPool::new(hcfg, "").unwrap();
    assert_eq!(
        hpool
            .bind_with_setup("noop".into(), noop_proj.exec(), parsed)
            .unwrap_err()
            .to_string(),
        "door-hash-mismatch"
    );

    // 2. P1-04 + Opus P2 #4: Explicit `declared: false` on a route-declared error code stays
    //    terminal (cannot be promoted to recoverable), and an undeclared nested failure cannot
    //    be masked by the parent throwing its own declared error.
    let child_py = dir.path().join("explicit_undecl_child.py");
    fs::write(
        &child_py,
        r#"
import json, sys
for line in sys.stdin:
    f = json.loads(line)
    if "setup" in f:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    print(json.dumps({"id": f["id"], "error": {"code": "OUT_OF_STOCK", "declared": False}}), flush=True)
"#,
    )
    .unwrap();
    let parent_mod = dir.path().join("mask_parent.mjs");
    fs::write(
        &parent_mod,
        r#"
        export async function maskTest(_input, ports) {
          try {
            await ports.invoke('child.prompt.md', 'fail', {});
            return { ok: true };
          } catch {
            const e = new Error('masked');
            e.code = 'PARENT_DECLARED';
            throw e;
          }
        }
        "#,
    )
    .unwrap();
    let p_proj = js_door(&parent_mod);
    let c_proj = DoorProject::new(&["python3", child_py.to_str().unwrap()]);
    let mut ecfg = DoorConfig::default();
    ecfg.routes.insert(
        ("parent.prompt.md".into(), "maskTest".into()),
        DoorRoute {
            door: "parent".into(),
            invokes: BTreeSet::from([("child.prompt.md".into(), "fail".into())]),
            errors: BTreeSet::from(["PARENT_DECLARED".into()]),
            ..Default::default()
        },
    );
    ecfg.routes.insert(
        ("child.prompt.md".into(), "fail".into()),
        DoorRoute {
            door: "child".into(),
            errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
            ..Default::default()
        },
    );
    let mut epool = DoorPool::new(ecfg, "").unwrap();
    epool.bind("parent".into(), p_proj.exec()).unwrap();
    epool.bind("child".into(), c_proj.exec()).unwrap();
    let err = epool
        .run(
            Call {
                prompt: "parent.prompt.md".into(),
                op: "maskTest".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    epool.shutdown();
    assert_eq!(
        err.to_string(),
        "door-application-error",
        "explicit declared:false must remain terminal and not be masked by parent declared error"
    );

    // 3. P1-09: HTTP refuses to adopt a pre-existing unrelated listener already occupying the port.
    let occupied = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let occupied_port = occupied.local_addr().unwrap().port();
    let sleep_script = dir.path().join("sleep_http.mjs");
    fs::write(&sleep_script, "setTimeout(() => {}, 30000);\n").unwrap();
    let http_root = tempdir().unwrap();
    let http_state = tempdir().unwrap();
    fs::write(http_root.path().join("app.prompt.md"), "http").unwrap();
    fs::write(http_root.path().join("source"), "v1").unwrap();
    let hb = Binding {
        kind: "http".into(),
        start: vec!["node".into(), sleep_script.to_str().unwrap().into()],
        build: vec![],
        env: vec![],
    };
    fs::write(
        http_root.path().join("pdd.json"),
        serde_json::to_vec(&hb).unwrap(),
    )
    .unwrap();
    let hws = Workspace::at(
        http_root.path(),
        http_state.path(),
        BTreeMap::from([("unit".into(), hb)]),
    )
    .unwrap();
    let hunit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let hsnap = hunit.capture(http_root.path()).unwrap();
    hws.record_pass("unit", &hsnap, Origin::LocalPddBuild)
        .unwrap();
    let hexec = Executor::verified(
        hws,
        vec![Required {
            stem: "unit".into(),
            snapshot: hsnap,
            policy: Policy::default(),
        }],
    )
    .unwrap();
    assert_eq!(
        hexec
            .http(occupied_port, "/ready")
            .err()
            .unwrap()
            .to_string(),
        "http-port-in-use"
    );
    drop(occupied);

    // 4. P1-10: Oversized HTTP JSON response is rejected with http-response-limit.
    let big_http_script = dir.path().join("big_http.mjs");
    fs::write(
        &big_http_script,
        r#"
        import http from 'node:http';
        const port = Number(process.env.PORT);
        const srv = http.createServer((req, res) => {
          if (req.url === '/ready') {
            res.writeHead(200, { 'content-type': 'application/json' });
            res.end('{"ok":true}');
            return;
          }
          res.writeHead(200, { 'content-type': 'application/json' });
          res.write('{"blob":"');
          const chunk = 'a'.repeat(65536);
          for (let i = 0; i < 80; i++) res.write(chunk); // > 5 MiB > 4 MiB cap
          res.end('"}');
        });
        srv.listen(port, '127.0.0.1');
        "#,
    )
    .unwrap();
    let free_port = {
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        l.local_addr().unwrap().port()
    };
    let big_root = tempdir().unwrap();
    let big_state = tempdir().unwrap();
    fs::write(big_root.path().join("app.prompt.md"), "http").unwrap();
    fs::write(big_root.path().join("source"), "v1").unwrap();
    let bb = Binding {
        kind: "http".into(),
        start: vec!["node".into(), big_http_script.to_str().unwrap().into()],
        build: vec![],
        env: vec![],
    };
    fs::write(
        big_root.path().join("pdd.json"),
        serde_json::to_vec(&bb).unwrap(),
    )
    .unwrap();
    let bws = Workspace::at(
        big_root.path(),
        big_state.path(),
        BTreeMap::from([("unit".into(), bb)]),
    )
    .unwrap();
    let bunit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let bsnap = bunit.capture(big_root.path()).unwrap();
    bws.record_pass("unit", &bsnap, Origin::LocalPddBuild)
        .unwrap();
    let bexec = Executor::verified(
        bws,
        vec![Required {
            stem: "unit".into(),
            snapshot: bsnap,
            policy: Policy::default(),
        }],
    )
    .unwrap();
    let http = bexec.http(free_port, "/ready").unwrap();
    let resp_err = http.request("/big", None).unwrap_err();
    assert_eq!(resp_err.to_string(), "http-response-limit");
    drop(http);

    // 5. P1-08: Stalled build times out via build_with_timeout and cleans up child process.
    let b_root = tempdir().unwrap();
    let b_state = tempdir().unwrap();
    fs::write(b_root.path().join("app.prompt.md"), "cli").unwrap();
    fs::write(b_root.path().join("source"), "v1").unwrap();
    let slow_b = Binding {
        kind: "cli".into(),
        start: vec!["node".into(), "-e".into(), "process.exit(0)".into()],
        build: vec![
            "node".into(),
            "-e".into(),
            "setTimeout(() => {}, 60000)".into(),
        ],
        env: vec![],
    };
    fs::write(
        b_root.path().join("pdd.json"),
        serde_json::to_vec(&slow_b).unwrap(),
    )
    .unwrap();
    let sws = Workspace::at(
        b_root.path(),
        b_state.path(),
        BTreeMap::from([("unit".into(), slow_b)]),
    )
    .unwrap();
    let sunit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let ssnap = sunit.capture(b_root.path()).unwrap();
    sws.record_pass("unit", &ssnap, Origin::LocalPddBuild)
        .unwrap();
    let start_build = std::time::Instant::now();
    let b_err = Executor::verified_with_build_timeout(
        sws,
        vec![Required {
            stem: "unit".into(),
            snapshot: ssnap,
            policy: Policy::default(),
        }],
        Duration::from_millis(400),
    )
    .err()
    .unwrap();
    assert_eq!(b_err.to_string(), "build-timeout");
    assert!(
        start_build.elapsed() < Duration::from_secs(5),
        "stalled build must abort and kill child promptly"
    );

    // 6. Codex R8 P1-01: Comparison-only door_check() and run_case(..., true) MUST reject
    //    unresolved deferred FK violations just like retained commits (never report false pass).
    let fk_mod = dir.path().join("cmp_fk.mjs");
    fs::write(
        &fk_mod,
        r#"
        export async function insertOrphan(_input, ports) {
          return ports.call('sql.local_query', {
            resource: 'app',
            sql: 'INSERT INTO children (id, parent_id) VALUES (?, ?)',
            params: [10, 999],
          });
        }
        "#,
    )
    .unwrap();
    let fk_proj = js_door(&fk_mod);
    let mut fk_cfg = DoorConfig {
        local_test_mode: true,
        ..Default::default()
    };
    fk_cfg.databases.insert(
        "app".into(),
        DatabaseResource {
            seed: "CREATE TABLE parents (id INTEGER PRIMARY KEY);
                   INSERT INTO parents VALUES (1);
                   CREATE TABLE children (
                     id INTEGER PRIMARY KEY,
                     parent_id INTEGER NOT NULL REFERENCES parents(id) DEFERRABLE INITIALLY DEFERRED
                   );"
            .into(),
            source_path: None,
            grants: DbGrants {
                read: true,
                write: true,
            },
        },
    );
    fk_cfg.routes.insert(
        ("fk.prompt.md".into(), "insertOrphan".into()),
        DoorRoute {
            door: "fk".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            db_grants: BTreeMap::from([(
                "app".into(),
                DbGrants {
                    read: true,
                    write: true,
                },
            )]),
            ..Default::default()
        },
    );
    let mut fk_pool = DoorPool::new(fk_cfg, "").unwrap();
    fk_pool.bind("fk".into(), fk_proj.exec()).unwrap();
    let orphan_call = Call {
        prompt: "fk.prompt.md".into(),
        op: "insertOrphan".into(),
        input: json!({}),
    };
    assert_eq!(
        fk_pool
            .door_check(orphan_call.clone())
            .unwrap_err()
            .to_string(),
        "door-db-operation-failed"
    );
    assert_eq!(
        fk_pool
            .run_case(vec![orphan_call], true)
            .unwrap_err()
            .to_string(),
        "door-db-operation-failed"
    );
}

// Shop code calls the pricing prompt, which calls back into the same program. The program remembers its coupon.
#[test]
fn a_waiting_program_takes_another_call() {
    let tmp = tempdir().unwrap();
    let (shop, prompt) = (tmp.path().join("shop.mjs"), tmp.path().join("prompt.mjs"));
    fs::write(
        &shop,
        "let coupons = [3];
export const redeem = () => coupons.pop() ?? 0;
export const total = async (price, ports) => await ports.invoke('pricing.prompt.md', 'quote', price) - redeem();",
    )
    .unwrap();
    fs::write(
        &prompt,
        "export const quote = async (price, ports) => price - await ports.invoke('coupon.prompt.md', 'redeem', null);",
    )
    .unwrap();
    let mut cfg = DoorConfig::default();
    for (prompt, op, door, invokes) in [
        (
            "checkout.prompt.md",
            "total",
            "shop",
            Some(("pricing.prompt.md", "quote")),
        ),
        (
            "pricing.prompt.md",
            "quote",
            "prompt",
            Some(("coupon.prompt.md", "redeem")),
        ),
        ("coupon.prompt.md", "redeem", "shop", None),
    ] {
        cfg.routes.insert(
            (prompt.into(), op.into()),
            DoorRoute {
                door: door.into(),
                invokes: invokes
                    .map(|(p, o)| (p.into(), o.into()))
                    .into_iter()
                    .collect(),
                ..Default::default()
            },
        );
    }
    let (shop, prompt) = (js_door(&shop), js_door(&prompt));
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("shop".into(), shop.exec()).unwrap();
    pool.bind("prompt".into(), prompt.exec()).unwrap();
    let total = || Call {
        prompt: "checkout.prompt.md".into(),
        op: "total".into(),
        input: json!(14),
    };
    let case = pool.run_case(vec![total(), total()], false).unwrap();
    assert_eq!(case.steps[0].result, 11, "one coupon, redeemed once");
    assert_eq!(case.steps[0].invoked.len(), 2);
    assert_eq!(
        case.steps[1].result, 14,
        "the program still knows the coupon is used"
    );
}

// Rust swaps modules when it builds. This build writes the module names it was told to swap into the program.
#[test]
fn a_build_reads_the_setup_and_runs_again_when_it_changes() {
    let mut project = DoorProject::new(&["python3", "door.py"]);
    let root = project._root.path().to_owned();
    fs::write(
        root.join("build.py"),
        r#"
import json, os
setup = json.load(open(os.environ["PDD_DOOR_SETUP"]))
swapped = [m["file"] for m in setup["modules"].values() if "swap" in m]
open("builds.log", "a").write("built\n")
open("door.py", "w").write(f"""
import json, os, sys
assert json.loads(next(sys.stdin))["setup"]["modules"] == json.load(open(os.environ["PDD_DOOR_SETUP"]))["modules"]
print(json.dumps(dict(setup_ok=True)), flush=True)
for line in sys.stdin: print(json.dumps(dict(id=json.loads(line)["id"], result={swapped!r})), flush=True)
""")
"#,
    )
    .unwrap();
    let mut b = binding("door", &["python3", "door.py"]);
    b.build = words(&["python3", "build.py"]);
    project.rebind(b);
    let setup = |pricing_is_a_prompt: bool, time: Option<&str>| DoorSetup {
        modules: BTreeMap::from([(
            "prompts/pricing.prompt.md".into(),
            DoorModule {
                file: "src/pricing.rs".into(),
                operations: BTreeMap::from([("quote".into(), vec!["lines".into()])]),
                swap: pricing_is_a_prompt.then(|| Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/pricing.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                ..Default::default()
            },
        )]),
        fixed_time: time.map(String::from),
        ..Default::default()
    };
    let swapped = |setup: DoorSetup| {
        let mut cfg = DoorConfig {
            fixed_time: setup.fixed_time.clone(),
            ..Default::default()
        };
        cfg.routes.insert(
            ("checkout.prompt.md".into(), "total".into()),
            DoorRoute {
                door: "shop".into(),
                ..Default::default()
            },
        );
        let program =
            Executor::verified((project.ws.clone(), setup), vec![project.required.clone()])
                .unwrap();
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("shop".into(), program).unwrap();
        let call = Call {
            prompt: "checkout.prompt.md".into(),
            op: "total".into(),
            input: Value::Null,
        };
        let builds = fs::read_to_string(root.join("builds.log")).unwrap();
        (
            pool.run(call, false).unwrap().result,
            builds.lines().count(),
        )
    };
    assert_eq!(swapped(setup(false, None)), (json!([]), 1));
    // Nothing in the project changed, so the proof hash is the same. Only pricing's answer moved.
    assert_eq!(swapped(setup(true, None)), (json!(["src/pricing.rs"]), 2));
    let another_time = setup(true, Some("2026-01-15T12:00:00Z"));
    assert_eq!(swapped(another_time), (json!(["src/pricing.rs"]), 2));
}

// The cart takes two teas, then finds no milk. On its own, this code leaves one tea.
#[test]
fn an_expected_error_keeps_earlier_writes_and_the_case_goes_on() {
    let tmp = tempdir().unwrap();
    let shop = tmp.path().join("shop.mjs");
    fs::write(
        &shop,
        r#"
export async function reserve(lines, ports) {
  for (const [sku, qty] of lines) {
    const sql = (text, params) => ports.call('sql.local_query', { resource: 'shop', sql: text, params });
    const taken = await sql('UPDATE items SET stock = stock - ? WHERE sku = ? AND stock >= ?', [qty, sku, qty]);
    if (!taken.affectedRows) throw Object.assign(new Error(`no ${sku}`), { code: 'OUT_OF_STOCK' });
  }
  return 'reserved';
}
"#,
    )
    .unwrap();
    let grants = DbGrants {
        read: true,
        write: true,
    };
    let mut cfg = DoorConfig {
        local_test_mode: true,
        record: true,
        ..Default::default()
    };
    cfg.databases.insert(
        "shop".into(),
        DatabaseResource {
            seed: "CREATE TABLE items (sku TEXT PRIMARY KEY, stock INTEGER);
                   INSERT INTO items VALUES ('tea', 3), ('milk', 0);"
                .into(),
            grants,
            ..Default::default()
        },
    );
    cfg.routes.insert(
        ("inventory.prompt.md".into(), "reserve".into()),
        DoorRoute {
            door: "shop".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
            db_grants: BTreeMap::from([("shop".into(), grants)]),
            ..Default::default()
        },
    );
    let shop = js_door(&shop);
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("shop".into(), shop.exec()).unwrap();
    let reserve = |lines: Value| Call {
        prompt: "inventory.prompt.md".into(),
        op: "reserve".into(),
        input: lines,
    };
    let case = pool
        .run_case(
            vec![
                reserve(json!([["tea", 2], ["milk", 1]])),
                reserve(json!([["tea", 1]])),
            ],
            false,
        )
        .unwrap();
    let refused = &case.steps[0];
    let error = refused.error.as_ref().unwrap();
    assert_eq!(
        (error.code.as_str(), error.message.as_deref()),
        ("OUT_OF_STOCK", Some("no milk"))
    );
    let record = refused.recording.as_ref().unwrap();
    assert_eq!(record.db_calls.len(), 2);
    let teas = |tables: &TableSnapshots| tables["shop"]["items"][0]["stock"].clone();
    assert_eq!(
        (teas(&record.before_tables), teas(&record.after_tables)),
        (json!(3), json!(1))
    );
    let last = &case.steps[1];
    assert_eq!(
        (&last.result, last.error.is_none()),
        (&json!("reserved"), true)
    );
    assert_eq!(teas(&last.recording.as_ref().unwrap().after_tables), 0);
    // A caller that only takes answers gets an error, never an empty answer.
    pool.bind("shop".into(), shop.exec()).unwrap();
    let refused = pool.run(reserve(json!([["tea", 1]])), false).unwrap_err();
    assert_eq!(refused.to_string(), "OUT_OF_STOCK");
}

// The table brings its own `default current_timestamp`, and its latest row is still in the -wal file.
#[test]
fn a_copied_database_keeps_the_fixed_time_and_its_latest_rows() {
    let tmp = tempdir().unwrap();
    let source = tmp.path().join("shop.sqlite");
    let live = Connection::open(&source).unwrap();
    live.execute_batch(
        "PRAGMA journal_mode = WAL;
         CREATE TABLE orders (id INTEGER PRIMARY KEY, state TEXT, created_at TEXT DEFAULT CURRENT_TIMESTAMP);
         INSERT INTO orders (state, created_at) VALUES ('old', '2026-01-01 00:00:00');",
    )
    .unwrap();
    let module = tmp.path().join("sql.mjs");
    fs::write(
        &module,
        "export const sql = ([text, params], ports) => ports.call('sql.local_query', { resource: 'shop', sql: text, params });",
    )
    .unwrap();
    let grants = DbGrants {
        read: true,
        write: true,
    };
    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-01-15T12:00:00Z".into()),
        ..Default::default()
    };
    cfg.databases.insert(
        "shop".into(),
        DatabaseResource {
            source_path: Some(source),
            grants,
            ..Default::default()
        },
    );
    cfg.routes.insert(
        ("shop.prompt.md".into(), "sql".into()),
        DoorRoute {
            door: "shop".into(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            db_grants: BTreeMap::from([("shop".into(), grants)]),
            ..Default::default()
        },
    );
    let shop = js_door(&module);
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("shop".into(), shop.exec()).unwrap();
    let mut sql = |text: &str, params: Value| {
        let call = Call {
            prompt: "shop.prompt.md".into(),
            op: "sql".into(),
            input: json!([text, params]),
        };
        pool.run(call, false).unwrap().result
    };
    sql("INSERT INTO orders (state) VALUES ('new')", json!([]));
    let orders = sql(
        "SELECT state, created_at FROM orders ORDER BY id",
        json!([]),
    );
    assert_eq!(
        orders["rows"],
        json!([
            ["old", "2026-01-01 00:00:00"],
            ["new", "2026-01-15 12:00:00"]
        ])
    );
    let clocks = sql(
        "SELECT datetime(?) AS bound, date('now', '+1 day') AS tomorrow, strftime('%Y') AS year, unixepoch() AS seconds,
                julianday('now') - julianday('2026-01-14 12:00:00') AS days, (unixepoch('2026-01-03') - unixepoch('2026-01-01')) / 86400 AS whole_days",
        json!(["now"]),
    );
    assert_eq!(
        clocks["rows"][0],
        json!([
            "2026-01-15 12:00:00",
            "2026-01-16",
            "2026",
            1768478400,
            1,
            2
        ])
    );
    drop(live);
    // Both columns are named id. A driver that reads by position needs the two values.
    let pair = sql(
        "SELECT a.id, b.id FROM orders a JOIN orders b ON b.id = a.id + 1",
        json!([]),
    );
    assert_eq!(
        (&pair["columns"], &pair["rows"]),
        (&json!(["id", "id"]), &json!([[1, 2]]))
    );
    for text in [
        "INSERT INTO orders (state) VALUES ('a')",
        "INSERT INTO orders (state) VALUES ('b') RETURNING state",
    ] {
        let added = sql(text, json!([]));
        assert_eq!(added["affectedRows"], 1, "{text}");
        assert_eq!(
            added["lastInsertId"],
            if text.contains("'a'") { 3 } else { 4 },
            "{text}"
        );
    }
}

#[test]
fn bind_with_setup_rejects_conflicting_build_setup_and_wrapper_launchers() {
    // 1. Wrapper commands cannot bypass the indirect-launcher ban.
    for bad in [
        vec!["env", "cargo", "run"],
        vec!["/usr/bin/env", "FOO=1", "npm", "run", "dev"],
        vec!["env", "-S", "cargo run"],
        vec!["env", "-vS", "cargo run"],
        vec!["env", "-Scargo run"],
        vec!["env", "-uSSH_AUTH_SOCK", "cargo", "run"],
        vec!["env", "-iu", "FOO", "cargo", "run"],
        vec!["time", "-o", "log", "cargo", "run"],
        vec!["command", "go", "run", "."],
        vec!["sh", "-c", "cargo run --quiet"],
        vec!["sh", "-c", "--", "cargo run"],
        vec!["bash", "-euo", "pipefail", "-c", "cargo run"],
    ] {
        let b = Binding {
            kind: "door".into(),
            build: vec![],
            start: bad.into_iter().map(String::from).collect(),
            env: vec![],
        };
        assert_eq!(
            validate_binding(&b).unwrap_err().to_string(),
            "indirect-start"
        );
    }
    for good in [
        vec!["env", "python3", "door.py"],
        vec!["./exec.sh"],
        vec!["./bin/time"],
    ] {
        let ok_b = Binding {
            kind: "door".into(),
            build: vec![],
            start: good.into_iter().map(String::from).collect(),
            env: vec![],
        };
        validate_binding(&ok_b).unwrap();
    }
    // Malformed module error mapping missing `file#name` is rejected fail-closed!
    let bad_err_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/shop.prompt.md".into(),
            DoorModule {
                file: "src/shop.mjs".into(),
                errors: BTreeMap::from([("OUT_OF_STOCK".into(), "OutOfStock".into())]),
                ..Default::default()
            },
        )]),
        ..Default::default()
    };
    assert_eq!(
        validate_door_setup(&bad_err_setup, None)
            .unwrap_err()
            .to_string(),
        "door-invalid-setup"
    );

    // 2. bind_with_setup rejects build-relevant setup mismatch against Executor::setup()
    //    AND rejects supplying swaps on a built executor whose build ran without setup.
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    assert!(std::process::Command::new("git")
        .current_dir(root)
        .args(["init", "-q"])
        .status()
        .unwrap()
        .success());
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::write(root.join("prompts/shop.prompt.md"), "# Shop\n").unwrap();
    fs::write(
        root.join("build.sh"),
        "#!/bin/sh\ntail -n +2 door_src.py > door.py\n",
    )
    .unwrap();
    fs::write(
        root.join("door_src.py"),
        "# Prompt: prompts/shop.prompt.md\nimport json, os, sys\nfor line in sys.stdin:\n  req = json.loads(line)\n  if 'setup' in req:\n    print(json.dumps({'v':'pdd.door.v2','setup_ok':True}), flush=True)\n  else:\n    with open(os.environ['PDD_DOOR_SETUP']) as f:\n      disk = json.load(f)\n    print(json.dumps({'id':req['id'],'result':{'fixed_time': disk.get('fixed_time'), 'record': disk.get('record')}}), flush=True)\n",
    )
    .unwrap();
    let mut bindings = BTreeMap::new();
    bindings.insert(
        "prompts/shop.prompt.md".into(),
        Binding {
            kind: "door".into(),
            build: vec!["sh".into(), "build.sh".into()],
            start: vec!["python3".into(), "-u".into(), "door.py".into()],
            env: vec![],
        },
    );
    let ws = Workspace::open(root, bindings).unwrap();
    ws.approve().unwrap();
    let found = pdd_core::discovery::discover_project(root, false).unwrap();
    let unit = Unit::discover(
        &found,
        "prompts/shop.prompt.md",
        vec!["build.sh".into()],
        "pdd-test".into(),
    );
    let snap = unit.capture(root).unwrap();
    ws.record_pass("prompts/shop.prompt.md", &snap, Origin::LocalPddBuild)
        .unwrap();
    let req = Required {
        stem: "prompts/shop.prompt.md".into(),
        snapshot: snap,
        policy: Policy::default(),
    };

    let setup_a = DoorSetup {
        declared_errors: vec!["OUT_OF_STOCK".into()],
        ..Default::default()
    };
    let setup_b = DoorSetup {
        declared_errors: vec!["DIFFERENT_ERROR".into()],
        ..Default::default()
    };
    let exec_a = Executor::verified((ws.clone(), setup_a.clone()), vec![req.clone()]).unwrap();
    let mut pool = DoorPool::new(DoorConfig::default(), "").unwrap();
    assert_eq!(
        pool.bind_with_setup("shop".into(), exec_a, setup_b)
            .unwrap_err()
            .to_string(),
        "door-invalid-setup",
        "mismatched build-relevant setup must be rejected"
    );

    // Same build-relevant setup with runtime-only fixed_time/record refinement succeeds
    // AND updates PDD_DOOR_SETUP on disk before spawning so the child sees matching setup!
    let mut timed_cfg = DoorConfig::default();
    timed_cfg.routes.insert(
        ("prompts/shop.prompt.md".into(), "check_setup".into()),
        DoorRoute {
            door: "shop".into(),
            ..Default::default()
        },
    );
    let mut pool_timed = DoorPool::new(timed_cfg, "").unwrap();
    let exec_a2 = Executor::verified((ws.clone(), setup_a.clone()), vec![req.clone()]).unwrap();
    let mut setup_a_timed = setup_a;
    setup_a_timed.fixed_time = Some("2026-01-15T12:00:00Z".into());
    setup_a_timed.record = true;
    pool_timed
        .bind_with_setup("shop".into(), exec_a2, setup_a_timed)
        .unwrap();
    let check_disk = pool_timed
        .run(
            Call {
                prompt: "prompts/shop.prompt.md".into(),
                op: "check_setup".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check_disk.result["fixed_time"], "2026-01-15T12:00:00Z");
    assert_eq!(check_disk.result["record"], true);

    // Built executor opened WITHOUT setup cannot be given build-relevant swaps at bind time!
    let exec_no_setup = Executor::verified(ws.clone(), vec![req.clone()]).unwrap();
    let mut pool2 = DoorPool::new(DoorConfig::default(), "").unwrap();
    let swap_setup = DoorSetup {
        substitutions: BTreeMap::from([(
            "./pricing.mjs".into(),
            Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/pricing.prompt.md".into()),
                resource: None,
                ..Default::default()
            },
        )]),
        ..Default::default()
    };
    assert_eq!(
        pool2
            .bind_with_setup("shop".into(), exec_no_setup, swap_setup.clone())
            .unwrap_err()
            .to_string(),
        "door-invalid-setup",
        "built executor opened without setup must reject bind-time swaps"
    );

    // DoorConfig.setups MUST go through the exact same build-consistency check on `bind()`!
    let mut cfg_with_swap = DoorConfig::default();
    cfg_with_swap.setups.insert("shop".into(), swap_setup);
    let mut pool3 = DoorPool::new(cfg_with_swap, "").unwrap();
    let exec_no_setup2 = Executor::verified(ws, vec![req]).unwrap();
    assert_eq!(
        pool3
            .bind("shop".into(), exec_no_setup2)
            .unwrap_err()
            .to_string(),
        "door-invalid-setup",
        "DoorConfig.setups swap on built executor opened without setup must fail closed"
    );
}

#[test]
fn host_sql_transactions_commit_rollback_savepoints_and_preserve_expected_error_writes_across_js_python_and_rust(
) {
    let grants = DbGrants {
        read: true,
        write: true,
    };
    let seed = "CREATE TABLE ledger (id INTEGER PRIMARY KEY, note TEXT NOT NULL);";

    // Helper to assert full transaction matrix against any bound DoorPool.
    let assert_tx_matrix = |pool: &mut DoorPool, prompt: &str| {
        let mk = |op: &str, input: Value| Call {
            prompt: prompt.into(),
            op: op.into(),
            input,
        };
        // 1. Committed transaction + savepoint partial rollback + rolled-back transaction +
        //    expected error preserving committed/pre-tx writes while rolling back uncommitted tx!
        let case = pool
            .run_case(
                vec![
                    mk("tx_commit", json!({"id": 1, "note": "committed"})),
                    mk("tx_rollback", json!({"id": 2, "note": "discarded"})),
                    mk("tx_savepoint", json!({"keep_id": 3, "drop_id": 4})),
                    mk("tx_expected_err", json!({"keep_id": 5, "abort_id": 6})),
                    mk("tx_commit", json!({"id": 7, "note": "after_err"})),
                    mk("list", json!({})),
                ],
                false,
            )
            .unwrap();
        assert_eq!(case.steps[0].error, None);
        assert_eq!(case.steps[1].error, None);
        assert_eq!(case.steps[2].error, None);
        assert_eq!(
            case.steps[3].error.as_ref().map(|e| e.code.as_str()),
            Some("OUT_OF_STOCK"),
            "step 4 must report declared OUT_OF_STOCK error"
        );
        assert_eq!(
            case.steps[4].error, None,
            "step 5 must be able to BEGIN/COMMIT after step 4 aborted mid-transaction"
        );
        assert_eq!(
            case.steps[5].result,
            json!([1, 3, 5, 7]),
            "expected rows [1 (committed), 3 (kept before savepoint rollback), 5 (written before aborted BEGIN+OUT_OF_STOCK), 7 (post-error commit)]"
        );
        let after = &case.steps[5].recording.as_ref().unwrap().after_tables["shop"]["ledger"];
        let ids: Vec<i64> = after.iter().map(|r| r["id"].as_i64().unwrap()).collect();
        assert_eq!(ids, vec![1, 3, 5, 7]);
    };

    // 1. JavaScript Door (`door-v2-js.mjs`)
    {
        let tmp = tempdir().unwrap();
        let src = tmp.path().join("src");
        fs::create_dir_all(&src).unwrap();
        fs::write(
            src.join("db.mjs"),
            "export async function query() { throw new Error('real db'); }\n",
        )
        .unwrap();
        fs::write(
            src.join("ledger.mjs"),
            r#"
import { query } from './db.mjs';
export async function tx_commit(id, note) {
  await query('BEGIN', []);
  await query('INSERT INTO ledger (id, note) VALUES (?, ?)', [id, note]);
  await query('COMMIT', []);
  return { ok: true };
}
export async function tx_rollback(id, note) {
  await query('BEGIN IMMEDIATE', []);
  await query('INSERT INTO ledger (id, note) VALUES (?, ?)', [id, note]);
  await query('ROLLBACK', []);
  return { ok: true };
}
export async function tx_savepoint(keep_id, drop_id) {
  await query('BEGIN', []);
  await query('INSERT INTO ledger (id, note) VALUES (?, ?)', [keep_id, 'kept']);
  await query('SAVEPOINT sp1', []);
  await query('INSERT INTO ledger (id, note) VALUES (?, ?)', [drop_id, 'dropped']);
  await query('ROLLBACK TO SAVEPOINT sp1', []);
  await query('RELEASE sp1', []);
  await query('COMMIT', []);
  return { ok: true };
}
export async function tx_expected_err(keep_id, abort_id) {
  await query('INSERT INTO ledger (id, note) VALUES (?, ?)', [keep_id, 'pre_err']);
  await query('BEGIN', []);
  await query('INSERT INTO ledger (id, note) VALUES (?, ?)', [abort_id, 'uncommitted']);
  const err = new Error('out of stock');
  err.code = 'OUT_OF_STOCK';
  throw err;
}
export async function list() {
  const res = await query('SELECT id FROM ledger ORDER BY id', []);
  return res.rows.map(r => r[0]);
}
"#,
        )
        .unwrap();
        let prompt = "prompts/ledger.prompt.md";
        let setup = DoorSetup {
            file: Some("src/ledger.mjs".into()),
            modules: BTreeMap::from([
                (
                    prompt.into(),
                    DoorModule {
                        file: "src/ledger.mjs".into(),
                        operations: BTreeMap::from([
                            ("tx_commit".into(), words(&["id", "note"])),
                            ("tx_rollback".into(), words(&["id", "note"])),
                            ("tx_savepoint".into(), words(&["keep_id", "drop_id"])),
                            ("tx_expected_err".into(), words(&["keep_id", "abort_id"])),
                            ("list".into(), vec![]),
                        ]),
                        ..Default::default()
                    },
                ),
                (
                    "prompts/db.prompt.md".into(),
                    DoorModule {
                        file: "src/db.mjs".into(),
                        operations: BTreeMap::from([("query".into(), vec![])]),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("shop".into()),
                            ..Default::default()
                        }),
                        ..Default::default()
                    },
                ),
            ]),
            file_hashes: Some(BTreeMap::from([
                ("src/db.mjs".into(), sha256_file(&src.join("db.mjs"))),
                (
                    "src/ledger.mjs".into(),
                    sha256_file(&src.join("ledger.mjs")),
                ),
            ])),
            declared_errors: words(&["OUT_OF_STOCK"]),
            ..Default::default()
        };
        let mut cfg = DoorConfig {
            local_test_mode: true,
            record: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "shop".into(),
            DatabaseResource {
                seed: seed.into(),
                source_path: None,
                grants,
            },
        );
        for op in [
            "tx_commit",
            "tx_rollback",
            "tx_savepoint",
            "tx_expected_err",
            "list",
        ] {
            cfg.routes.insert(
                (prompt.into(), op.into()),
                DoorRoute {
                    door: "js_ledger".into(),
                    actions: BTreeSet::from(["sql.local_query".into()]),
                    errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
                    db_grants: BTreeMap::from([("shop".into(), grants)]),
                    ..Default::default()
                },
            );
        }
        let proj = js_door_tree(tmp.path(), "src/ledger.mjs");
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind_with_setup("js_ledger".into(), proj.exec(), setup.clone())
            .unwrap();
        assert_tx_matrix(&mut pool, prompt);

        // Also verify comparison_only rolls back even a user COMMITted write!
        pool.bind_with_setup("js_ledger".into(), proj.exec(), setup)
            .unwrap();
        let cmp = pool
            .run(
                Call {
                    prompt: prompt.into(),
                    op: "tx_commit".into(),
                    input: json!({"id": 99, "note": "cmp_only"}),
                },
                true,
            )
            .unwrap();
        assert_eq!(cmp.transaction, "rollback");
        let check_list = pool
            .run(
                Call {
                    prompt: prompt.into(),
                    op: "list".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(check_list.result, json!([1, 3, 5, 7]));
    }

    // 2. Python Door (`door-v2-py.py`)
    {
        let tmp = tempdir().unwrap();
        let pkg = tmp.path().join("pkg");
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("__init__.py"), "").unwrap();
        fs::write(
            pkg.join("errors.py"),
            "class OutOfStock(Exception):\n    pass\n",
        )
        .unwrap();
        fs::write(
            pkg.join("db.py"),
            "def query(sql, params=None):\n    raise RuntimeError('real db')\n",
        )
        .unwrap();
        fs::write(
            pkg.join("ledger.py"),
            r#"
from pkg import db
from pkg.errors import OutOfStock

def tx_commit(id, note):
    db.query("BEGIN", [])
    db.query("INSERT INTO ledger (id, note) VALUES (?, ?)", [id, note])
    db.query("COMMIT", [])
    return {"ok": True}

def tx_rollback(id, note):
    db.query("BEGIN IMMEDIATE", [])
    db.query("INSERT INTO ledger (id, note) VALUES (?, ?)", [id, note])
    db.query("ROLLBACK", [])
    return {"ok": True}

def tx_savepoint(keep_id, drop_id):
    db.query("BEGIN", [])
    db.query("INSERT INTO ledger (id, note) VALUES (?, ?)", [keep_id, "kept"])
    db.query("SAVEPOINT sp1", [])
    db.query("INSERT INTO ledger (id, note) VALUES (?, ?)", [drop_id, "dropped"])
    db.query("ROLLBACK TO SAVEPOINT sp1", [])
    db.query("RELEASE sp1", [])
    db.query("COMMIT", [])
    return {"ok": True}

def tx_expected_err(keep_id, abort_id):
    db.query("INSERT INTO ledger (id, note) VALUES (?, ?)", [keep_id, "pre_err"])
    db.query("BEGIN", [])
    db.query("INSERT INTO ledger (id, note) VALUES (?, ?)", [abort_id, "uncommitted"])
    raise OutOfStock("out of stock")

def list():
    res = db.query("SELECT id FROM ledger ORDER BY id", [])
    return [row[0] for row in res["rows"]]
"#,
        )
        .unwrap();
        let prompt = "prompts/ledger.prompt.md";
        let py_runner = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../runtime-jit/door-v2-py.py")
            .canonicalize()
            .unwrap();
        let py_exe = if cfg!(windows) { "python" } else { "python3" };
        let proj = DoorProject::new(&[py_exe, py_runner.to_str().unwrap(), "."]);
        copy_tree(tmp.path(), proj._root.path());

        let setup = DoorSetup {
            modules: BTreeMap::from([
                (
                    prompt.into(),
                    DoorModule {
                        file: "pkg/ledger.py".into(),
                        operations: BTreeMap::from([
                            ("tx_commit".into(), words(&["id", "note"])),
                            ("tx_rollback".into(), words(&["id", "note"])),
                            ("tx_savepoint".into(), words(&["keep_id", "drop_id"])),
                            ("tx_expected_err".into(), words(&["keep_id", "abort_id"])),
                            ("list".into(), vec![]),
                        ]),
                        errors: BTreeMap::from([(
                            "OUT_OF_STOCK".into(),
                            "pkg/errors.py#OutOfStock".into(),
                        )]),
                        ..Default::default()
                    },
                ),
                (
                    "prompts/db.prompt.md".into(),
                    DoorModule {
                        file: "pkg/db.py".into(),
                        operations: BTreeMap::from([("query".into(), vec![])]),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("shop".into()),
                            returns: BTreeMap::from([(
                                "query".into(),
                                DbReturnShape::Named("raw".into()),
                            )]),
                        }),
                        ..Default::default()
                    },
                ),
            ]),
            file_hashes: Some(BTreeMap::from([
                (
                    "pkg/__init__.py".into(),
                    sha256_file(&pkg.join("__init__.py")),
                ),
                ("pkg/errors.py".into(), sha256_file(&pkg.join("errors.py"))),
                ("pkg/db.py".into(), sha256_file(&pkg.join("db.py"))),
                ("pkg/ledger.py".into(), sha256_file(&pkg.join("ledger.py"))),
            ])),
            declared_errors: words(&["OUT_OF_STOCK"]),
            ..Default::default()
        };
        let mut cfg = DoorConfig {
            local_test_mode: true,
            record: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "shop".into(),
            DatabaseResource {
                seed: seed.into(),
                source_path: None,
                grants,
            },
        );
        for op in [
            "tx_commit",
            "tx_rollback",
            "tx_savepoint",
            "tx_expected_err",
            "list",
        ] {
            cfg.routes.insert(
                (prompt.into(), op.into()),
                DoorRoute {
                    door: "py_ledger".into(),
                    actions: BTreeSet::from(["sql.local_query".into()]),
                    errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
                    db_grants: BTreeMap::from([("shop".into(), grants)]),
                    ..Default::default()
                },
            );
        }
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind_with_setup("py_ledger".into(), proj.exec(), setup)
            .unwrap();
        assert_tx_matrix(&mut pool, prompt);
    }

    // 3. Rust Door (built with `build_rust_door` against `sql.local_query`)
    {
        let proj = DoorProject::new(&["placeholder"]);
        let root = proj._root.path();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = \"rs_ledger\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde_json = \"1\"\n",
        )
        .unwrap();
        let workspace_lock = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("Cargo.lock");
        fs::copy(&workspace_lock, root.join("Cargo.lock")).unwrap();
        fs::write(
            root.join("src/lib.rs"),
            "pub mod db;\npub mod errors;\npub mod ledger;\n",
        )
        .unwrap();
        fs::write(
            root.join("src/errors.rs"),
            "#[derive(Debug)]\npub enum LedgerErr { OutOfStock }\n",
        )
        .unwrap();
        fs::write(
            root.join("src/db.rs"),
            "use serde_json::Value;\npub fn local_query(_sql: &str, _params: &Value) -> Value { panic!(\"real db\") }\n",
        )
        .unwrap();
        fs::write(
            root.join("src/ledger.rs"),
            r#"
use crate::db;
use crate::errors::LedgerErr;
use serde_json::{json, Value};

pub fn tx_commit(id: i64, note: &str) -> Value {
    db::local_query("BEGIN", &json!([]));
    db::local_query("INSERT INTO ledger (id, note) VALUES (?, ?)", &json!([id, note]));
    db::local_query("COMMIT", &json!([]));
    json!({"ok": true})
}

pub fn tx_rollback(id: i64, note: &str) -> Value {
    db::local_query("BEGIN IMMEDIATE", &json!([]));
    db::local_query("INSERT INTO ledger (id, note) VALUES (?, ?)", &json!([id, note]));
    db::local_query("ROLLBACK", &json!([]));
    json!({"ok": true})
}

pub fn tx_savepoint(keep_id: i64, drop_id: i64) -> Value {
    db::local_query("BEGIN", &json!([]));
    db::local_query("INSERT INTO ledger (id, note) VALUES (?, ?)", &json!([keep_id, "kept"]));
    db::local_query("SAVEPOINT sp1", &json!([]));
    db::local_query("INSERT INTO ledger (id, note) VALUES (?, ?)", &json!([drop_id, "dropped"]));
    db::local_query("ROLLBACK TO SAVEPOINT sp1", &json!([]));
    db::local_query("RELEASE sp1", &json!([]));
    db::local_query("COMMIT", &json!([]));
    json!({"ok": true})
}

pub fn tx_expected_err(keep_id: i64, abort_id: i64) -> Result<Value, LedgerErr> {
    db::local_query("INSERT INTO ledger (id, note) VALUES (?, ?)", &json!([keep_id, "pre_err"]));
    db::local_query("BEGIN", &json!([]));
    db::local_query("INSERT INTO ledger (id, note) VALUES (?, ?)", &json!([abort_id, "uncommitted"]));
    Err(LedgerErr::OutOfStock)
}

pub fn list() -> Value {
    let res = db::local_query("SELECT id FROM ledger ORDER BY id", &json!([]));
    let ids: Vec<Value> = res["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| r[0].clone())
        .collect();
    Value::Array(ids)
}
"#,
        )
        .unwrap();

        let prompt = "prompts/ledger.prompt.md";
        let setup = DoorSetup {
            modules: BTreeMap::from([
                (
                    prompt.into(),
                    DoorModule {
                        file: "src/ledger.rs".into(),
                        operations: BTreeMap::from([
                            ("tx_commit".into(), words(&["id", "note"])),
                            ("tx_rollback".into(), words(&["id", "note"])),
                            ("tx_savepoint".into(), words(&["keep_id", "drop_id"])),
                            ("tx_expected_err".into(), words(&["keep_id", "abort_id"])),
                            ("list".into(), vec![]),
                        ]),
                        errors: BTreeMap::from([(
                            "OUT_OF_STOCK".into(),
                            "src/errors.rs#LedgerErr::OutOfStock".into(),
                        )]),
                        ..Default::default()
                    },
                ),
                (
                    "prompts/db.prompt.md".into(),
                    DoorModule {
                        file: "src/db.rs".into(),
                        operations: BTreeMap::from([("local_query".into(), vec![])]),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("shop".into()),
                            ..Default::default()
                        }),
                        ..Default::default()
                    },
                ),
            ]),
            file_hashes: Some(BTreeMap::from([
                ("Cargo.toml".into(), sha256_file(&root.join("Cargo.toml"))),
                ("Cargo.lock".into(), sha256_file(&root.join("Cargo.lock"))),
                ("src/lib.rs".into(), sha256_file(&root.join("src/lib.rs"))),
                (
                    "src/errors.rs".into(),
                    sha256_file(&root.join("src/errors.rs")),
                ),
                ("src/db.rs".into(), sha256_file(&root.join("src/db.rs"))),
                (
                    "src/ledger.rs".into(),
                    sha256_file(&root.join("src/ledger.rs")),
                ),
            ])),
            declared_errors: words(&["OUT_OF_STOCK"]),
            ..Default::default()
        };
        let built = build_rust_door(root, &setup, &root.join("target/pdd-door")).unwrap();
        let canon_root = fs::canonicalize(root).unwrap();
        let canon_built = fs::canonicalize(&built).unwrap();
        let rel_bin = canon_built
            .strip_prefix(&canon_root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let mut proj = proj;
        proj.rebind(binding("door", &[&rel_bin]));

        let mut cfg = DoorConfig {
            local_test_mode: true,
            record: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "shop".into(),
            DatabaseResource {
                seed: seed.into(),
                source_path: None,
                grants,
            },
        );
        for op in [
            "tx_commit",
            "tx_rollback",
            "tx_savepoint",
            "tx_expected_err",
            "list",
        ] {
            cfg.routes.insert(
                (prompt.into(), op.into()),
                DoorRoute {
                    door: "rs_ledger".into(),
                    actions: BTreeSet::from(["sql.local_query".into()]),
                    errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
                    db_grants: BTreeMap::from([("shop".into(), grants)]),
                    ..Default::default()
                },
            );
        }
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind_with_setup("rs_ledger".into(), proj.exec(), setup)
            .unwrap();
        assert_tx_matrix(&mut pool, prompt);
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn door_pool_os_sandbox_enforces_all_four_gaps_across_js_python_and_rust() {
    use std::net::TcpListener;
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };

    // Start a REAL local TCP listener in the Host process so even a loopback TCP connect
    // attempt proves real kernel-level network isolation (zero external-internet flakiness).
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let tcp_port = listener.local_addr().unwrap().port();
    listener.set_nonblocking(true).unwrap();
    let accepted = Arc::new(AtomicUsize::new(0));
    let accepted_bg = Arc::clone(&accepted);
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let accept_thread = std::thread::spawn(move || {
        while !stop_bg.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((_stream, _addr)) => {
                    accepted_bg.fetch_add(1, Ordering::SeqCst);
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    let outer = tempdir().unwrap();
    let sibling_dir = outer.path().join("sibling");
    fs::create_dir_all(&sibling_dir).unwrap();
    let sibling_escape = sibling_dir.join("outside-sibling.txt");
    let tmp_escape = std::env::temp_dir().join(format!(
        "pdd-4452-outside-escape-{}-{}",
        std::process::id(),
        tcp_port
    ));
    let _ = fs::remove_file(&tmp_escape);
    let grants = DbGrants {
        read: true,
        write: true,
    };
    let seed = "CREATE TABLE audit (id INTEGER PRIMARY KEY AUTOINCREMENT, lang TEXT NOT NULL);";

    // =========================================================================
    // 1. JavaScript Door (door-v2-js.mjs + Node --permission + OS sandbox + npm)
    // =========================================================================
    {
        // Plant an ancestor ../node_modules package outside project root (must NEVER load!)
        let parent_nm = outer.path().join("node_modules/parent-leak");
        fs::create_dir_all(&parent_nm).unwrap();
        fs::write(
            parent_nm.join("package.json"),
            r#"{"name":"parent-leak","type":"module","main":"index.js"}"#,
        )
        .unwrap();
        fs::write(
            parent_nm.join("index.js"),
            "export const leaked = 'parent';\n",
        )
        .unwrap();

        let outside_js = outer.path().join("outside-mod.mjs");
        fs::write(&outside_js, "export const evil = 1;\n").unwrap();

        let js_runner =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
        let proj = DoorProject::new(&["node", js_runner.to_str().unwrap(), "src/app.mjs"]);
        let root = proj._root.path();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("node_modules/cjs-math")).unwrap();
        fs::create_dir_all(root.join("node_modules/@acme/greet/node_modules/inner-dep")).unwrap();
        fs::create_dir_all(root.join("node_modules/escape-link")).unwrap();
        fs::create_dir_all(root.join("node_modules/sneaky-link")).unwrap();

        fs::write(
            root.join("package.json"),
            r#"{"name":"door-sandbox-js","type":"module"}"#,
        )
        .unwrap();
        fs::write(
            root.join("node_modules/cjs-math/package.json"),
            r#"{"name":"cjs-math","main":"index.js"}"#,
        )
        .unwrap();
        fs::write(
            root.join("node_modules/cjs-math/index.js"),
            "exports.triple = n => n * 3;\n",
        )
        .unwrap();
        fs::write(
            root.join("node_modules/@acme/greet/node_modules/inner-dep/package.json"),
            r#"{"name":"inner-dep","type":"module","main":"index.js"}"#,
        )
        .unwrap();
        fs::write(
            root.join("node_modules/@acme/greet/node_modules/inner-dep/index.js"),
            "export const suffix = '!';\n",
        )
        .unwrap();
        fs::write(
            root.join("node_modules/@acme/greet/package.json"),
            r#"{"name":"@acme/greet","type":"module","exports":{".":"./index.js"}}"#,
        )
        .unwrap();
        fs::write(
            root.join("node_modules/@acme/greet/index.js"),
            "import { suffix } from 'inner-dep'; export const hi = name => `hello ${name}${suffix}`;\n",
        )
        .unwrap();
        fs::write(
            root.join("src/unpinned.mjs"),
            "export const secret = 'nope';\n",
        )
        .unwrap();
        fs::write(
            root.join("node_modules/escape-link/package.json"),
            r#"{"name":"escape-link","type":"module","main":"index.mjs"}"#,
        )
        .unwrap();
        fs::write(
            root.join("node_modules/sneaky-link/package.json"),
            r#"{"name":"sneaky-link","type":"module","main":"index.mjs"}"#,
        )
        .unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(
                &outside_js,
                root.join("node_modules/escape-link/index.mjs"),
            )
            .unwrap();
            std::os::unix::fs::symlink(
                root.join("src/unpinned.mjs"),
                root.join("node_modules/sneaky-link/index.mjs"),
            )
            .unwrap();
        }
        fs::write(
            root.join("src/app.mjs"),
            r#"
import fs from 'node:fs';
import net from 'node:net';
import cp from 'node:child_process';
import cjsMath from 'cjs-math';
import { hi } from '@acme/greet';

function tryTcp(host, port) {
  return new Promise(resolve => {
    try {
      const sock = net.createConnection({ host, port });
      sock.setTimeout(1500);
      sock.on('connect', () => { sock.destroy(); resolve({ ok: true }); });
      sock.on('error', err => resolve({ ok: false, code: err.code || 'ERR' }));
      sock.on('timeout', () => { sock.destroy(); resolve({ ok: false, code: 'TIMEOUT' }); });
    } catch (err) {
      resolve({ ok: false, code: err.code || 'THROW' });
    }
  });
}

export async function audit(input, ports) {
  // Gap 1: Network blocked (both real local TCP port and external IP)
  const localNet = await tryTcp('127.0.0.1', input.tcpPort);
  const extNet = await tryTcp('1.1.1.1', 80);

  // Gap 2: Outside /tmp, ../sibling, and project root writes blocked; scratch write works
  let tmpBlocked = false;
  try { fs.writeFileSync(input.tmpEscape, 'escape'); } catch { tmpBlocked = true; }
  let siblingBlocked = false;
  try { fs.writeFileSync(input.siblingEscape, 'escape'); } catch { siblingBlocked = true; }
  let projectBlocked = false;
  try { fs.writeFileSync(input.projectEscape, 'escape'); } catch { projectBlocked = true; }
  fs.writeFileSync('js-scratch-ok.txt', 'ok');
  const scratchOk = fs.readFileSync('js-scratch-ok.txt', 'utf8') === 'ok';

  // Gap 3: Subprocess spawn/exec blocked
  let spawnBlocked = false;
  try {
    const r = cp.spawnSync('/bin/echo', ['hi']);
    spawnBlocked = Boolean(r.error);
  } catch {
    spawnBlocked = true;
  }
  let execBlocked = false;
  try {
    cp.execSync('echo hi');
  } catch {
    execBlocked = true;
  }

  // Host-mediated SQL over stdio NDJSON still works!
  await ports.call('sql.local_query', {
    resource: 'shop',
    sql: 'INSERT INTO audit (lang) VALUES (?)',
    params: ['js'],
  });
  const rows = await ports.call('sql.local_query', {
    resource: 'shop',
    sql: 'SELECT lang FROM audit',
    params: [],
  });

  // Gap 4: Contained npm packages (CJS + scoped ESM + nested dep) loaded with pinned file_hashes!
  return {
    localNetBlocked: !localNet.ok,
    extNetBlocked: !extNet.ok,
    tmpBlocked,
    siblingBlocked,
    projectBlocked,
    scratchOk,
    spawnBlocked,
    execBlocked,
    sqlRows: rows.rows,
    npmTriple: cjsMath.triple(7),
    npmGreet: hi('pdd'),
  };
}

export async function tryImport(input) {
  const m = await import(input.spec);
  return Object.keys(m);
}
"#,
        )
        .unwrap();

        let setup = DoorSetup {
            file: Some("src/app.mjs".into()),
            file_hashes: Some(BTreeMap::from([(
                "src/app.mjs".into(),
                sha256_file(&root.join("src/app.mjs")),
            )])),
            ..Default::default()
        };
        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "shop".into(),
            DatabaseResource {
                seed: seed.into(),
                source_path: None,
                grants,
            },
        );
        for op in ["audit", "tryImport"] {
            cfg.routes.insert(
                ("js.prompt.md".into(), op.into()),
                DoorRoute {
                    door: "js_sb".into(),
                    actions: BTreeSet::from(["sql.local_query".into()]),
                    db_grants: BTreeMap::from([("shop".into(), grants)]),
                    ..Default::default()
                },
            );
        }
        let project_escape = root.join("js-proj-tamper.txt");
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind_with_setup("js_sb".into(), proj.exec(), setup)
            .unwrap();
        let res = pool
            .run(
                Call {
                    prompt: "js.prompt.md".into(),
                    op: "audit".into(),
                    input: json!({
                        "tcpPort": tcp_port,
                        "tmpEscape": tmp_escape.to_string_lossy(),
                        "siblingEscape": sibling_escape.to_string_lossy(),
                        "projectEscape": project_escape.to_string_lossy(),
                    }),
                },
                false,
            )
            .unwrap();
        assert_eq!(res.result["localNetBlocked"], true, "JS: {}", res.result);
        assert_eq!(res.result["extNetBlocked"], true, "JS: {}", res.result);
        assert_eq!(res.result["tmpBlocked"], true, "JS: {}", res.result);
        assert_eq!(res.result["siblingBlocked"], true, "JS: {}", res.result);
        assert_eq!(res.result["projectBlocked"], true, "JS: {}", res.result);
        assert_eq!(res.result["scratchOk"], true, "JS: {}", res.result);
        assert_eq!(res.result["spawnBlocked"], true, "JS: {}", res.result);
        assert_eq!(res.result["execBlocked"], true, "JS: {}", res.result);
        assert_eq!(res.result["sqlRows"], json!([["js"]]), "JS: {}", res.result);
        assert_eq!(res.result["npmTriple"], 21, "JS: {}", res.result);
        assert_eq!(res.result["npmGreet"], "hello pdd!", "JS: {}", res.result);
        assert!(!tmp_escape.exists());
        assert!(!sibling_escape.exists());
        assert!(!project_escape.exists());

        // Adversarial npm / unpinned import checks inside sandboxed DoorPool
        let attack_specs: Vec<&str> = {
            let mut v = vec!["./unpinned.mjs"];
            #[cfg(unix)]
            {
                v.push("escape-link");
                v.push("sneaky-link");
            }
            v
        };
        for spec in attack_specs {
            let mut acfg = DoorConfig::default();
            acfg.routes.insert(
                ("js.prompt.md".into(), "tryImport".into()),
                DoorRoute {
                    door: "js_sb".into(),
                    ..Default::default()
                },
            );
            let asetup = DoorSetup {
                file: Some("src/app.mjs".into()),
                file_hashes: Some(BTreeMap::from([(
                    "src/app.mjs".into(),
                    sha256_file(&root.join("src/app.mjs")),
                )])),
                ..Default::default()
            };
            let mut apool = DoorPool::new(acfg, "").unwrap();
            apool
                .bind_with_setup("js_sb".into(), proj.exec(), asetup)
                .unwrap();
            let err = apool
                .run(
                    Call {
                        prompt: "js.prompt.md".into(),
                        op: "tryImport".into(),
                        input: json!({ "spec": spec }),
                    },
                    true,
                )
                .unwrap_err()
                .to_string();
            assert_eq!(
                err, "door-hash-mismatch",
                "JS adversarial import {spec} must fail closed with door-hash-mismatch"
            );
        }
        // Ancestor ../node_modules package outside worktree must also fail closed
        // (blocked by OS sandbox + Node --permission + door-v2-js containment).
        {
            let nested_outer = tempdir().unwrap();
            let nested_parent_nm = nested_outer.path().join("node_modules/parent-leak");
            fs::create_dir_all(&nested_parent_nm).unwrap();
            fs::write(
                nested_parent_nm.join("package.json"),
                r#"{"name":"parent-leak","type":"module","main":"index.js"}"#,
            )
            .unwrap();
            fs::write(
                nested_parent_nm.join("index.js"),
                "export const leaked = 'parent';\n",
            )
            .unwrap();
            let nested_root = nested_outer.path().join("subproj");
            let nested_state = tempdir().unwrap();
            fs::create_dir_all(nested_root.join("src")).unwrap();
            fs::write(nested_root.join("app.prompt.md"), "nested").unwrap();
            fs::write(nested_root.join("source"), "v1").unwrap();
            fs::write(
                nested_root.join("src/app.mjs"),
                "export async function loadParent() { return await import('parent-leak'); }\n",
            )
            .unwrap();
            let nb = binding(
                "door",
                &["node", js_runner.to_str().unwrap(), "src/app.mjs"],
            );
            fs::write(
                nested_root.join("pdd.json"),
                serde_json::to_vec(&nb).unwrap(),
            )
            .unwrap();
            let nws = Workspace::at(
                &nested_root,
                nested_state.path(),
                BTreeMap::from([("unit".into(), nb)]),
            )
            .unwrap();
            let nunit = Unit::new(
                Some("app.prompt.md".into()),
                Default::default(),
                ["source".into()].into(),
                ["pdd.json".into()].into(),
            );
            let nsnap = nunit.capture(&nested_root).unwrap();
            nws.record_pass("unit", &nsnap, Origin::LocalPddBuild)
                .unwrap();
            let nreq = Required {
                stem: "unit".into(),
                snapshot: nsnap,
                policy: Policy::default(),
            };
            let nexec = Executor::verified(nws, vec![nreq]).unwrap();
            let mut ncfg = DoorConfig::default();
            ncfg.routes.insert(
                ("js.prompt.md".into(), "loadParent".into()),
                DoorRoute {
                    door: "nested".into(),
                    ..Default::default()
                },
            );
            let nsetup = DoorSetup {
                file: Some("src/app.mjs".into()),
                file_hashes: Some(BTreeMap::from([(
                    "src/app.mjs".into(),
                    sha256_file(&nested_root.join("src/app.mjs")),
                )])),
                ..Default::default()
            };
            let mut npool = DoorPool::new(ncfg, "").unwrap();
            npool
                .bind_with_setup("nested".into(), nexec, nsetup)
                .unwrap();
            let nerr = npool
                .run(
                    Call {
                        prompt: "js.prompt.md".into(),
                        op: "loadParent".into(),
                        input: json!({}),
                    },
                    true,
                )
                .unwrap_err()
                .to_string();
            assert!(
                matches!(
                    nerr.as_str(),
                    "door-hash-mismatch" | "door-application-error"
                ),
                "ancestor ../node_modules package must fail closed, got: {nerr}"
            );
        }
    }

    // =========================================================================
    // 2. Python Door (door-v2-py.py + OS sandbox)
    // =========================================================================
    {
        let py_runner =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-py.py");
        let proj = DoorProject::new(&["python3", py_runner.to_str().unwrap(), "."]);
        let root = proj._root.path();
        fs::create_dir_all(root.join("pkg")).unwrap();
        fs::write(root.join("pkg/__init__.py"), "").unwrap();
        fs::write(
            root.join("pkg/db.py"),
            "def query(sql, params=None):\n    raise RuntimeError('should be swapped')\n",
        )
        .unwrap();
        fs::write(
            root.join("pkg/app.py"),
            r#"
import os, socket, subprocess, threading
from . import db

def audit(tcp_port, tmp_escape, sibling_escape, project_escape):
    # In-process thread still works under Linux clone(CLONE_THREAD) / macOS Seatbelt
    th = []
    t = threading.Thread(target=lambda: th.append("ok"))
    t.start(); t.join()

    # Gap 1: Network blocked (loopback + external)
    local_net_blocked = False
    try:
        s = socket.create_connection(("127.0.0.1", int(tcp_port)), timeout=1.5)
        s.close()
    except OSError:
        local_net_blocked = True
    ext_net_blocked = False
    try:
        s = socket.create_connection(("1.1.1.1", 80), timeout=1.5)
        s.close()
    except OSError:
        ext_net_blocked = True

    # Gap 2: Outside /tmp, ../sibling, and project root writes blocked; scratch write works
    tmp_blocked = False
    try:
        with open(tmp_escape, "w") as f:
            f.write("escape")
    except OSError:
        tmp_blocked = True
    sibling_blocked = False
    try:
        with open(sibling_escape, "w") as f:
            f.write("escape")
    except OSError:
        sibling_blocked = True
    project_blocked = False
    try:
        with open(project_escape, "w") as f:
            f.write("escape")
    except OSError:
        project_blocked = True
    with open("py-scratch-ok.txt", "w") as f:
        f.write("ok")
    scratch_ok = open("py-scratch-ok.txt").read() == "ok"

    # Gap 3: Subprocess spawn + fork blocked
    spawn_blocked = False
    try:
        subprocess.run(["/bin/echo", "hi"], check=True)
    except OSError:
        spawn_blocked = True
    fork_blocked = True
    if hasattr(os, "fork"):
        fork_blocked = False
        try:
            pid = os.fork()
            if pid == 0:
                os._exit(0)
        except OSError:
            fork_blocked = True

    # Host-mediated SQL over stdio NDJSON still works!
    db.query("INSERT INTO audit (lang) VALUES (?)", ["python"])
    rows = db.query("SELECT lang FROM audit", [])

    return {
        "threadOk": th == ["ok"],
        "localNetBlocked": local_net_blocked,
        "extNetBlocked": ext_net_blocked,
        "tmpBlocked": tmp_blocked,
        "siblingBlocked": sibling_blocked,
        "projectBlocked": project_blocked,
        "scratchOk": scratch_ok,
        "spawnBlocked": spawn_blocked,
        "forkBlocked": fork_blocked,
        "sqlRows": rows["rows"],
    }
"#,
        )
        .unwrap();

        let setup = DoorSetup {
            modules: BTreeMap::from([
                (
                    "prompts/py_app.prompt.md".into(),
                    DoorModule {
                        file: "pkg/app.py".into(),
                        operations: BTreeMap::from([(
                            "audit".into(),
                            words(&["tcp_port", "tmp_escape", "sibling_escape", "project_escape"]),
                        )]),
                        ..Default::default()
                    },
                ),
                (
                    "prompts/py_db.prompt.md".into(),
                    DoorModule {
                        file: "pkg/db.py".into(),
                        operations: BTreeMap::from([("query".into(), words(&["sql", "params"]))]),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("shop".into()),
                            returns: BTreeMap::from([(
                                "query".into(),
                                DbReturnShape::Named("raw".into()),
                            )]),
                        }),
                        ..Default::default()
                    },
                ),
            ]),
            file_hashes: Some(BTreeMap::from([
                (
                    "pkg/__init__.py".into(),
                    sha256_file(&root.join("pkg/__init__.py")),
                ),
                ("pkg/app.py".into(), sha256_file(&root.join("pkg/app.py"))),
                ("pkg/db.py".into(), sha256_file(&root.join("pkg/db.py"))),
            ])),
            ..Default::default()
        };
        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "shop".into(),
            DatabaseResource {
                seed: seed.into(),
                source_path: None,
                grants,
            },
        );
        cfg.routes.insert(
            ("prompts/py_app.prompt.md".into(), "audit".into()),
            DoorRoute {
                door: "py_sb".into(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                db_grants: BTreeMap::from([("shop".into(), grants)]),
                ..Default::default()
            },
        );
        let project_escape = root.join("py-proj-tamper.txt");
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind_with_setup("py_sb".into(), proj.exec(), setup)
            .unwrap();
        let res = pool
            .run(
                Call {
                    prompt: "prompts/py_app.prompt.md".into(),
                    op: "audit".into(),
                    input: json!({
                        "tcp_port": tcp_port,
                        "tmp_escape": tmp_escape.to_string_lossy(),
                        "sibling_escape": sibling_escape.to_string_lossy(),
                        "project_escape": project_escape.to_string_lossy(),
                    }),
                },
                false,
            )
            .unwrap();
        assert_eq!(res.result["threadOk"], true, "Python: {}", res.result);
        assert_eq!(
            res.result["localNetBlocked"], true,
            "Python: {}",
            res.result
        );
        assert_eq!(res.result["extNetBlocked"], true, "Python: {}", res.result);
        assert_eq!(res.result["tmpBlocked"], true, "Python: {}", res.result);
        assert_eq!(res.result["siblingBlocked"], true, "Python: {}", res.result);
        assert_eq!(res.result["projectBlocked"], true, "Python: {}", res.result);
        assert_eq!(res.result["scratchOk"], true, "Python: {}", res.result);
        assert_eq!(res.result["spawnBlocked"], true, "Python: {}", res.result);
        assert_eq!(res.result["forkBlocked"], true, "Python: {}", res.result);
        assert_eq!(
            res.result["sqlRows"],
            json!([["python"]]),
            "Python: {}",
            res.result
        );
        assert!(!tmp_escape.exists());
        assert!(!sibling_escape.exists());
        assert!(!project_escape.exists());
    }

    // =========================================================================
    // 3. Rust Door (compiled `pdd_door` + OS sandbox)
    // =========================================================================
    {
        let mut proj = DoorProject::new(&["placeholder"]);
        let root = proj._root.path().to_path_buf();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("Cargo.toml"),
            r#"[package]
name = "door_sandbox_probe"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
        )
        .unwrap();
        let workspace_lock = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("Cargo.lock");
        fs::copy(&workspace_lock, root.join("Cargo.lock")).unwrap();
        fs::write(root.join("src/lib.rs"), "pub mod db;\npub mod probe;\n").unwrap();
        fs::write(
            root.join("src/db.rs"),
            "use serde_json::Value;\npub fn local_query(_sql: &str, _params: &Value) -> Value { panic!(\"real db\") }\n",
        )
        .unwrap();
        fs::write(
            root.join("src/probe.rs"),
            r#"
use crate::db;
use serde_json::{json, Value};
use std::fs;
use std::net::{SocketAddr, TcpStream};
use std::process::Command;
use std::time::Duration;

pub fn audit(
    tcp_port: u16,
    tmp_escape: String,
    sibling_escape: String,
    project_escape: String,
) -> Value {
    // In-process Rust thread still works under Linux clone(CLONE_THREAD) / macOS Seatbelt
    let thread_ok = std::thread::spawn(|| 42u32).join().ok() == Some(42);

    // Gap 1: Network blocked (loopback + external)
    let local_addr = SocketAddr::from(([127, 0, 0, 1], tcp_port));
    let local_net_blocked = TcpStream::connect_timeout(&local_addr, Duration::from_secs(1)).is_err();
    let ext_addr = SocketAddr::from(([1, 1, 1, 1], 80));
    let ext_net_blocked = TcpStream::connect_timeout(&ext_addr, Duration::from_secs(1)).is_err();

    // Gap 2: Outside /tmp, ../sibling, and project root writes blocked; scratch write works
    let tmp_blocked = fs::write(&tmp_escape, "escape").is_err();
    let sibling_blocked = fs::write(&sibling_escape, "escape").is_err();
    let project_blocked = fs::write(&project_escape, "escape").is_err();
    let scratch_ok = fs::write("rust-scratch-ok.txt", "ok").is_ok()
        && fs::read_to_string("rust-scratch-ok.txt").ok().as_deref() == Some("ok");

    // Gap 3: Subprocess Command::new blocked
    let spawn_blocked = Command::new("/bin/echo").arg("hi").output().is_err();

    // Host-mediated SQL over stdio NDJSON still works!
    let _ = db::local_query("INSERT INTO audit (lang) VALUES (?)", &json!(["rust"]));
    let sql_res = db::local_query("SELECT lang FROM audit", &json!([]));

    json!({
        "thread_ok": thread_ok,
        "local_net_blocked": local_net_blocked,
        "ext_net_blocked": ext_net_blocked,
        "tmp_blocked": tmp_blocked,
        "sibling_blocked": sibling_blocked,
        "project_blocked": project_blocked,
        "scratch_ok": scratch_ok,
        "spawn_blocked": spawn_blocked,
        "sql_rows": sql_res["rows"],
    })
}
"#,
        )
        .unwrap();

        let setup = DoorSetup {
            modules: BTreeMap::from([
                (
                    "prompts/rs_probe.prompt.md".into(),
                    DoorModule {
                        file: "src/probe.rs".into(),
                        operations: BTreeMap::from([(
                            "audit".into(),
                            words(&["tcp_port", "tmp_escape", "sibling_escape", "project_escape"]),
                        )]),
                        ..Default::default()
                    },
                ),
                (
                    "prompts/rs_db.prompt.md".into(),
                    DoorModule {
                        file: "src/db.rs".into(),
                        operations: BTreeMap::from([(
                            "local_query".into(),
                            words(&["sql", "params"]),
                        )]),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("shop".into()),
                            ..Default::default()
                        }),
                        ..Default::default()
                    },
                ),
            ]),
            file_hashes: Some(BTreeMap::from([
                ("Cargo.toml".into(), sha256_file(&root.join("Cargo.toml"))),
                ("Cargo.lock".into(), sha256_file(&root.join("Cargo.lock"))),
                ("src/lib.rs".into(), sha256_file(&root.join("src/lib.rs"))),
                ("src/db.rs".into(), sha256_file(&root.join("src/db.rs"))),
                (
                    "src/probe.rs".into(),
                    sha256_file(&root.join("src/probe.rs")),
                ),
            ])),
            ..Default::default()
        };
        let built = build_rust_door(&root, &setup, &root.join("target/pdd-door")).unwrap();
        let canon_root = fs::canonicalize(&root).unwrap();
        let canon_built = fs::canonicalize(&built).unwrap();
        let rel_bin = canon_built
            .strip_prefix(&canon_root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        proj.rebind(binding("door", &[&rel_bin]));

        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "shop".into(),
            DatabaseResource {
                seed: seed.into(),
                source_path: None,
                grants,
            },
        );
        cfg.routes.insert(
            ("prompts/rs_probe.prompt.md".into(), "audit".into()),
            DoorRoute {
                door: "rs_sb".into(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                db_grants: BTreeMap::from([("shop".into(), grants)]),
                ..Default::default()
            },
        );
        let project_escape = root.join("rust-proj-tamper.txt");
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind_with_setup("rs_sb".into(), proj.exec(), setup)
            .unwrap();
        let res = pool
            .run(
                Call {
                    prompt: "prompts/rs_probe.prompt.md".into(),
                    op: "audit".into(),
                    input: json!({
                        "tcp_port": tcp_port,
                        "tmp_escape": tmp_escape.to_string_lossy(),
                        "sibling_escape": sibling_escape.to_string_lossy(),
                        "project_escape": project_escape.to_string_lossy(),
                    }),
                },
                false,
            )
            .unwrap();
        assert_eq!(res.result["thread_ok"], true, "Rust: {}", res.result);
        assert_eq!(
            res.result["local_net_blocked"], true,
            "Rust: {}",
            res.result
        );
        assert_eq!(res.result["ext_net_blocked"], true, "Rust: {}", res.result);
        assert_eq!(res.result["tmp_blocked"], true, "Rust: {}", res.result);
        assert_eq!(res.result["sibling_blocked"], true, "Rust: {}", res.result);
        assert_eq!(res.result["project_blocked"], true, "Rust: {}", res.result);
        assert_eq!(res.result["scratch_ok"], true, "Rust: {}", res.result);
        assert_eq!(res.result["spawn_blocked"], true, "Rust: {}", res.result);
        assert_eq!(
            res.result["sql_rows"],
            json!([["rust"]]),
            "Rust: {}",
            res.result
        );
        assert!(!tmp_escape.exists());
        assert!(!sibling_escape.exists());
        assert!(!project_escape.exists());
    }

    stop.store(true, Ordering::SeqCst);
    let _ = accept_thread.join();
    assert_eq!(
        accepted.load(Ordering::SeqCst),
        0,
        "Host TCP listener must receive ZERO connections from sandboxed JS, Python, and Rust Doors"
    );
}

#[test]
fn python_replaced_database_returns_shapes_transactions_and_fail_closed_end_to_end() {
    let grants = DbGrants {
        read: true,
        write: true,
    };
    let seed = "CREATE TABLE items (sku TEXT PRIMARY KEY, stock INTEGER NOT NULL, note TEXT); \
                INSERT INTO items VALUES ('jam', 9, NULL), ('tea', 1, 'green'); \
                CREATE TABLE orders (id INTEGER PRIMARY KEY AUTOINCREMENT, sku TEXT NOT NULL, qty INTEGER NOT NULL);";

    let tmp = tempdir().unwrap();
    let shop = tmp.path().join("shop");
    fs::create_dir_all(&shop).unwrap();
    fs::write(shop.join("__init__.py"), "").unwrap();
    fs::write(
        shop.join("db.py"),
        r#"def query(sql, params=()):
    raise RuntimeError("no database")
def get(sql, params=()):
    raise RuntimeError("no database")
def run(sql, params=()):
    raise RuntimeError("no database")
def fetch_tuples(sql, params=()):
    raise RuntimeError("no database")
def scalar(sql, params=()):
    raise RuntimeError("no database")
def insert_row(sql, params=()):
    raise RuntimeError("no database")
def tx(sql, params=()):
    raise RuntimeError("no database")
def undescribed(sql, params=()):
    raise RuntimeError("no database")
"#,
    )
    .unwrap();
    fs::write(
        shop.join("code.py"),
        r#"from shop.db import query, get, run, fetch_tuples, scalar, insert_row, tx, undescribed

def count():
    return len(query("select sku from items"))

def reserve(sku):
    if not get("select sku from items where sku = ? and stock > 0", [sku]):
        raise ValueError("OUT_OF_STOCK")
    run("update items set stock = stock - 1 where sku = ?", [sku])
    return "reserved"

def take(sku, qty):
    if run("update items set stock = stock - ? where sku = ? and stock >= ?", [qty, sku, qty]) == 0:
        raise ValueError("OUT_OF_STOCK")
    return "taken"

def query_edges():
    empty = query("select sku from items where sku = :sku", {"sku": "none"})
    null_row = get("select sku, note from items where sku = :sku", {"sku": "jam"})
    tups = fetch_tuples("select sku, stock from items order by sku")
    total = scalar("select sum(stock) from items")
    created = insert_row("insert into orders (sku, qty) values (?, ?)", ["jam", 2])
    ret = query("insert into orders (sku, qty) values (?, ?) returning id, sku", ["tea", 1])
    return {
        "empty": empty,
        "null_row": null_row,
        "tups": [[s, n] for s, n in tups],
        "total": total,
        "created": created,
        "ret": ret,
    }

def tx_commit_and_rollback():
    tx("BEGIN")
    run("insert into orders (sku, qty) values (?, ?)", ["jam", 10])
    tx("COMMIT")
    tx("BEGIN")
    run("insert into orders (sku, qty) values (?, ?)", ["discarded", 99])
    tx("ROLLBACK")
    return [r["sku"] for r in query("select sku from orders order by id")]

def expected_err_preserves_prior_write():
    run("update items set stock = stock - 1 where sku = ?", ["jam"])
    tx("BEGIN")
    run("insert into orders (sku, qty) values (?, ?)", ["uncommitted", 1])
    raise ValueError("OUT_OF_STOCK")

def call_undescribed_after_write():
    run("update items set stock = 0 where sku = ?", ["jam"])
    try:
        undescribed("select 1")
    except Exception:
        return "swallowed"
    return "unexpected"
"#,
    )
    .unwrap();

    let py_runner = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-py.py")
        .canonicalize()
        .unwrap();
    let py_exe = if cfg!(windows) { "python" } else { "python3" };
    let proj = DoorProject::new(&[py_exe, py_runner.to_str().unwrap(), "."]);
    copy_tree(tmp.path(), proj._root.path());

    let prompt = "prompts/code.prompt.md";
    let sql_params = words(&["sql", "params"]);
    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt.into(),
                DoorModule {
                    file: "shop/code.py".into(),
                    operations: BTreeMap::from([
                        ("count".into(), vec![]),
                        ("reserve".into(), words(&["sku"])),
                        ("take".into(), words(&["sku", "qty"])),
                        ("query_edges".into(), vec![]),
                        ("tx_commit_and_rollback".into(), vec![]),
                        ("expected_err_preserves_prior_write".into(), vec![]),
                        ("call_undescribed_after_write".into(), vec![]),
                    ]),
                    ..Default::default()
                },
            ),
            (
                "prompts/db.prompt.md".into(),
                DoorModule {
                    file: "shop/db.py".into(),
                    operations: BTreeMap::from([
                        ("query".into(), sql_params.clone()),
                        ("get".into(), sql_params.clone()),
                        ("run".into(), sql_params.clone()),
                        ("fetch_tuples".into(), sql_params.clone()),
                        ("scalar".into(), sql_params.clone()),
                        ("insert_row".into(), sql_params.clone()),
                        ("tx".into(), sql_params.clone()),
                        ("undescribed".into(), sql_params),
                    ]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("shop".into()),
                        returns: BTreeMap::from([
                            ("query".into(), DbReturnShape::Named("rows".into())),
                            ("get".into(), DbReturnShape::Named("row".into())),
                            ("run".into(), DbReturnShape::Named("changes".into())),
                            ("fetch_tuples".into(), DbReturnShape::Named("tuples".into())),
                            ("scalar".into(), DbReturnShape::Named("scalar".into())),
                            (
                                "insert_row".into(),
                                DbReturnShape::Object(BTreeMap::from([
                                    ("changes".into(), "changes".into()),
                                    ("lastrowid".into(), "last_insert_id".into()),
                                ])),
                            ),
                            ("tx".into(), DbReturnShape::Named("none".into())),
                        ]),
                    }),
                    ..Default::default()
                },
            ),
        ]),
        file_hashes: Some(BTreeMap::from([
            (
                "shop/__init__.py".into(),
                sha256_file(&shop.join("__init__.py")),
            ),
            ("shop/db.py".into(), sha256_file(&shop.join("db.py"))),
            ("shop/code.py".into(), sha256_file(&shop.join("code.py"))),
        ])),
        declared_errors: words(&["OUT_OF_STOCK"]),
        ..Default::default()
    };

    let mut cfg = DoorConfig {
        local_test_mode: true,
        record: true,
        ..Default::default()
    };
    cfg.databases.insert(
        "shop".into(),
        DatabaseResource {
            seed: seed.into(),
            source_path: None,
            grants,
        },
    );
    for op in [
        "count",
        "reserve",
        "take",
        "query_edges",
        "tx_commit_and_rollback",
        "expected_err_preserves_prior_write",
        "call_undescribed_after_write",
    ] {
        cfg.routes.insert(
            (prompt.into(), op.into()),
            DoorRoute {
                door: "py_shop".into(),
                actions: BTreeSet::from(["sql.local_query".into()]),
                errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
                db_grants: BTreeMap::from([("shop".into(), grants)]),
                ..Default::default()
            },
        );
    }

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind_with_setup("py_shop".into(), proj.exec(), setup.clone())
        .unwrap();

    // 1. Greg's 3 exact scenarios + rich shapes + transactions + write-preserving declared error!
    let mk = |op: &str, input: Value| Call {
        prompt: prompt.into(),
        op: op.into(),
        input,
    };
    let case = pool
        .run_case(
            vec![
                mk("count", json!({})),
                mk("reserve", json!({"sku": "coffee"})),
                mk("take", json!({"sku": "tea", "qty": 5})),
                mk("query_edges", json!({})),
                mk("tx_commit_and_rollback", json!({})),
                mk("expected_err_preserves_prior_write", json!({})),
                mk("reserve", json!({"sku": "tea"})),
            ],
            false,
        )
        .unwrap();
    assert_eq!(case.steps[0].result, json!(2));
    assert_eq!(
        case.steps[1].error.as_ref().map(|e| e.code.as_str()),
        Some("OUT_OF_STOCK")
    );
    assert_eq!(
        case.steps[2].error.as_ref().map(|e| e.code.as_str()),
        Some("OUT_OF_STOCK")
    );
    assert_eq!(
        case.steps[3].result,
        json!({
            "empty": [],
            "null_row": {"sku": "jam", "note": null},
            "tups": [["jam", 9], ["tea", 1]],
            "total": 10,
            "created": {"changes": 1, "lastrowid": 1},
            "ret": [{"id": 2, "sku": "tea"}],
        })
    );
    assert_eq!(case.steps[4].result, json!(["jam", "tea", "jam"]));
    assert_eq!(
        case.steps[5].error.as_ref().map(|e| e.code.as_str()),
        Some("OUT_OF_STOCK")
    );
    assert_eq!(case.steps[6].result, json!("reserved"));
    let final_items = &case.steps[6].recording.as_ref().unwrap().after_tables["shop"]["items"];
    assert_eq!(
        json!(final_items),
        json!([
            {"sku": "jam", "stock": 8, "note": null},
            {"sku": "tea", "stock": 0, "note": "green"}
        ]),
        "jam=8 proves pre-tx write preserved on declared ValueError('OUT_OF_STOCK'), tea=0 proves next step committed"
    );
    let final_orders = &case.steps[6].recording.as_ref().unwrap().after_tables["shop"]["orders"];
    assert_eq!(
        final_orders.len(),
        3,
        "uncommitted insert inside aborted tx must be rolled back"
    );

    // 2. Calling an undescribed DB function fails closed (even when caught) and rolls back prior writes!
    pool.bind_with_setup("py_shop".into(), proj.exec(), setup)
        .unwrap();
    let err = pool
        .run(mk("call_undescribed_after_write", json!({})), false)
        .unwrap_err();
    assert_eq!(err.to_string(), "door-application-error");
    let after_refusal = pool.current_world().unwrap();
    assert_eq!(
        after_refusal["databases"]["shop"]["items"],
        json!([
            {"sku": "jam", "stock": 8, "note": null},
            {"sku": "tea", "stock": 0, "note": "green"}
        ]),
        "undescribed DB refusal must roll back jam=0 write"
    );
}
