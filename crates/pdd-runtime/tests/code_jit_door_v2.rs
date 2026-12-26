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

    fn exec(&self) -> Executor {
        Executor::verified(self.ws.clone(), vec![self.required.clone()]).unwrap()
    }
}

fn js_door(module: &Path) -> DoorProject {
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime-jit/door-v2-js.mjs");
    DoorProject::new(&["node", runner.to_str().unwrap(), module.to_str().unwrap()])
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
                },
            ),
            (
                "./db".into(),
                Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("orders".into()),
                },
            ),
        ]),
        file_hashes: BTreeMap::from([
            ("src/cart.mjs".into(), sha256_file(&cart_path)),
            ("src/tax.mjs".into(), sha256_file(&tax_path)),
        ]),
        fixed_time: None, // inherits from DoorConfig
        record: false,
    };

    let proj = js_door(&cart_path);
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
    pool3.bind("cart".into(), ready_py.exec()).unwrap();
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
    pool4.bind("cart".into(), bad_ack_py.exec()).unwrap();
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
        json!({"rows": [{"qty": 5}], "rowCount": 1, "affectedRows": 0})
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
    // before_tables had empty orders and qty=3 espresso; after_tables has backordered order and STILL qty=3!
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
        vec![json!({"sku": "espresso", "qty": 3})]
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
    dbTime: dbTime.rows[0],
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

    // Distinct timeout error code: `door-timeout` (NOT `door-invalid-frame`!)
    // Both during a call (after a DB write) and during setup!
    let slow_call = DoorProject::new(&[
        "python3",
        "-u",
        "-c",
        r#"
import sys, json, time
next(sys.stdin)
print(json.dumps({"setup_ok": True}), flush=True)
call = json.loads(next(sys.stdin))
# Perform a write then hang past timeout!
print(json.dumps({"id": call["id"], "port": {"op": "sql.local_query", "args": {"resource": "events", "sql": "INSERT INTO log (seq, note, ts) VALUES (?, ?, ?)", "params": [99, "hang", "t"]}}}), flush=True)
next(sys.stdin)
time.sleep(5)
"#,
    ]);
    let mut tcfg = DoorConfig {
        local_test_mode: true,
        timeout: Some(Duration::from_millis(150)),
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
    let mut tpool = DoorPool::new(tcfg, "").unwrap();
    tpool.bind("slow".into(), slow_call.exec()).unwrap();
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
    assert_eq!(err, "door-timeout");
    assert_ne!(err, "door-invalid-frame");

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
    spool.bind("slow".into(), slow_setup.exec()).unwrap();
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
