use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};
use tempfile::{tempdir, TempDir};

fn go_available() -> bool {
    find_go_binary().is_some()
}

fn sha256_file(path: &Path) -> String {
    hex::encode(Sha256::digest(fs::read(path).unwrap()))
}

fn prompt(module: &str) -> String {
    format!("prompts/{module}.prompt.md")
}

fn write_files(root: &Path, files: &[(&str, &str)]) -> Vec<PathBuf> {
    let mut owned = Vec::new();
    for (rel, content) in files {
        let path = root.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, content).unwrap();
        owned.push(PathBuf::from(rel));
    }
    owned
}

struct StandInProject {
    _root: TempDir,
    _state: TempDir,
    ws: Workspace,
    unit: Required,
}

impl StandInProject {
    fn open(&self) -> std::io::Result<Executor> {
        Executor::verified_with_build_timeout(
            self.ws.clone(),
            vec![self.unit.clone()],
            Duration::from_secs(120),
        )
    }
}

const HOSTED_STAND_IN_PY: &str = r#"import json, sys

mode = sys.argv[1] if len(sys.argv) > 1 else ""

def ask(cid, kind, payload):
    print(json.dumps({"id": cid, kind: payload}), flush=True)
    return json.loads(sys.stdin.readline())

def answer(cid, op, given):
    def call(module, op_name, **inp):
        reply = ask(cid, "invoke", {"prompt": f"prompts/{module}.prompt.md", "op": op_name, "input": inp})
        if "error" in reply:
            raise LookupError(reply["error"]["code"])
        return reply["invoke_result"]

    if op == "quote":
        total = sum(line["price"] * line["qty"] for line in given["lines"])
        if mode == "tax":
            return total * (1 + call("tax", "rate"))
        if mode == "coupon":
            return total - call("coupon", "redeem")
        return round(total * 0.9, 2)
    if op == "take":
        if given["sku"] == "coffee":
            raise LookupError("OUT_OF_STOCK")
        if given["sku"] == "boom":
            raise LookupError("INTERNAL_CRASH")
        return None
    if op == "Quote":
        return int(given["amount"]) * 2
    if op == "Discount":
        return int(given["amount"]) - 5
    if op == "check_quota":
        if given.get("fail_quota"):
            raise LookupError("QUOTA_EXCEEDED")
        return {"ok": True}
    for line in given["cart"]["lines"]:
        mod = "stockroom" if mode == "stockroom" else "inventory"
        fn = "take" if mode == "stockroom" else "reserve"
        call(mod, fn, sku=line["sku"], qty=line["qty"])
    return {"total": call("pricing", "quote", lines=given["cart"]["lines"])}

for raw in sys.stdin:
    frame = json.loads(raw)
    if "setup" in frame:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    try:
        reply = {"result": answer(frame["id"], frame["call"]["op"], frame["call"]["input"])}
    except LookupError as err:
        reply = {"error": {"code": str(err)}}
    print(json.dumps({"id": frame["id"], **reply}), flush=True)
"#;

fn make_stand_in(mode: &str) -> StandInProject {
    let (root, state) = (tempdir().unwrap(), tempdir().unwrap());
    write_files(root.path(), &[("hosted_stand_in.py", HOSTED_STAND_IN_PY)]);
    let py = if cfg!(windows) { "python" } else { "python3" };
    let mut start = vec![py.into(), "hosted_stand_in.py".into()];
    if !mode.is_empty() {
        start.push(mode.into());
    }
    let binding = Binding {
        kind: "door".into(),
        start,
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
    };
    fs::write(root.path().join("app.prompt.md"), "standin").unwrap();
    fs::write(root.path().join("source"), "v1").unwrap();
    fs::write(
        root.path().join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )
    .unwrap();
    let ws = Workspace::at(
        root.path(),
        state.path(),
        BTreeMap::from([("standin".into(), binding)]),
    )
    .unwrap();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["hosted_stand_in.py".into(), "source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit.capture(root.path()).unwrap();
    ws.record_pass("standin", &snapshot, Origin::LocalPddBuild)
        .unwrap();
    StandInProject {
        _root: root,
        _state: state,
        ws,
        unit: Required {
            stem: "standin".into(),
            snapshot,
            policy: Policy::default(),
        },
    }
}

fn open_go_exec_with_bin(
    project_root: &Path,
    state_dir: &Path,
    setup: &DoorSetup,
    bin_rel: &str,
) -> std::io::Result<Executor> {
    let binding = Binding {
        kind: "door".into(),
        start: vec![bin_rel.to_owned()],
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
    };
    fs::write(project_root.join("app.prompt.md"), "go-app")?;
    fs::write(project_root.join("source"), "v1")?;
    fs::write(
        project_root.join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )?;
    let ws = Workspace::at(
        project_root,
        state_dir,
        BTreeMap::from([("goapp".into(), binding)]),
    )?;
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit
        .capture(project_root)
        .map_err(|d| std::io::Error::other(d.reason))?;
    ws.record_pass("goapp", &snapshot, Origin::LocalPddBuild)?;
    Executor::verified(
        (ws, setup.clone()),
        vec![Required {
            stem: "goapp".into(),
            snapshot,
            policy: Policy::default(),
        }],
    )
}

fn open_go_exec(
    project_root: &Path,
    state_dir: &Path,
    setup: &DoorSetup,
) -> std::io::Result<Executor> {
    let out_dir = project_root.join(GO_DOOR_REL_DIR);
    build_go_door(project_root, setup, &out_dir)?;
    open_go_exec_with_bin(project_root, state_dir, setup, go_door_binary_rel_path())
}

const GO_SHOP_FILES: &[(&str, &str)] = &[
    ("go.mod", "module example.com/goshop\n\ngo 1.21\n"),
    (
        "shop/errors.go",
        "package shop\n\nimport \"errors\"\n\nvar ErrOutOfStock = errors.New(\"out of stock\")\n",
    ),
    (
        "shop/db.go",
        "package shop\n\nimport \"errors\"\n\ntype QueryResult struct {\n\tColumns []string `json:\"columns\"`\n\tRows [][]interface{} `json:\"rows\"`\n\tRowCount int `json:\"rowCount\"`\n\tAffectedRows int `json:\"affectedRows\"`\n}\n\nfunc Query(sql string, params []interface{}) (QueryResult, error) {\n\treturn QueryResult{}, errors.New(\"stub db\")\n}\n",
    ),
    (
        "shop/pricing.go",
        "package shop\n\ntype Line struct {\n\tSKU string `json:\"sku\"`\n\tQty float64 `json:\"qty\"`\n\tPrice float64 `json:\"price\"`\n}\n\nfunc Quote(lines []Line) float64 {\n\ttotal := 0.0\n\tfor _, l := range lines {\n\t\ttotal += l.Price * l.Qty\n\t}\n\treturn total\n}\n",
    ),
    (
        "shop/tax.go",
        "package shop\n\nfunc Rate() float64 {\n\treturn 0.5\n}\n",
    ),
    (
        "shop/coupon.go",
        "package shop\n\nvar couponUsed bool\n\nfunc Redeem() float64 {\n\tif couponUsed {\n\t\treturn 0\n\t}\n\tcouponUsed = true\n\treturn 3\n}\n",
    ),
    (
        "shop/inventory.go",
        "package shop\n\nimport \"errors\"\n\nfunc Reserve(sku string, qty float64) error {\n\tres, err := Query(\"select stock from items where sku = ?\", []interface{}{sku})\n\tif err != nil {\n\t\treturn err\n\t}\n\tif len(res.Rows) == 0 {\n\t\treturn errors.New(\"OUT_OF_STOCK\")\n\t}\n\tstock, ok := res.Rows[0][0].(float64)\n\tif !ok || stock < qty {\n\t\treturn errors.New(\"OUT_OF_STOCK\")\n\t}\n\t_, err = Query(\"update items set stock = stock - ? where sku = ?\", []interface{}{qty, sku})\n\treturn err\n}\n",
    ),
    (
        "shop/stockroom.go",
        "package shop\n\nfunc Take(sku string, qty float64) error {\n\tres, err := Query(\"select stock from items where sku = ?\", []interface{}{sku})\n\tif err != nil {\n\t\treturn err\n\t}\n\tif len(res.Rows) == 0 {\n\t\treturn ErrOutOfStock\n\t}\n\tstock, ok := res.Rows[0][0].(float64)\n\tif !ok || stock < qty {\n\t\treturn ErrOutOfStock\n\t}\n\t_, err = Query(\"update items set stock = stock - ? where sku = ?\", []interface{}{qty, sku})\n\treturn err\n}\n",
    ),
    (
        "shop/checkout.go",
        "package shop\n\ntype Cart struct {\n\tLines []Line `json:\"lines\"`\n}\n\ntype Receipt struct {\n\tTotal float64 `json:\"total\"`\n}\n\nfunc Checkout(cart Cart) (Receipt, error) {\n\tfor _, l := range cart.Lines {\n\t\tif err := Reserve(l.SKU, l.Qty); err != nil {\n\t\t\treturn Receipt{}, err\n\t\t}\n\t}\n\treturn Receipt{Total: Quote(cart.Lines)}, nil\n}\n",
    ),
    (
        "shop/basket.go",
        "package shop\n\nimport \"errors\"\n\nfunc Fill(lines []Line) ([]string, error) {\n\tmissing := []string{}\n\tfor _, l := range lines {\n\t\tif err := Take(l.SKU, l.Qty); err != nil {\n\t\t\tif errors.Is(err, ErrOutOfStock) {\n\t\t\t\tmissing = append(missing, l.SKU)\n\t\t\t\tcontinue\n\t\t\t}\n\t\t\treturn nil, err\n\t\t}\n\t}\n\treturn missing, nil\n}\n\nfunc Discounted(lines []Line) float64 {\n\treturn Quote(lines) - Redeem()\n}\n\nfunc CrashAfterTake(sku string) (int64, error) {\n\t_, _ = Query(\"update items set stock = stock - 1 where sku = ?\", []interface{}{sku})\n\treturn 0, errors.New(\"secret internal db password\")\n}\n",
    ),
];

fn go_shop_setup(swapped_prompts: &[&str], typed: bool) -> DoorSetup {
    let mut modules = BTreeMap::new();
    type OpSpec<'a> = (&'a str, &'a [&'a str]);
    let specs: &[(&str, &[OpSpec<'_>])] = &[
        ("checkout", &[("checkout", &["cart"])]),
        ("pricing", &[("quote", &["lines"])]),
        ("inventory", &[("reserve", &["sku", "qty"])]),
        ("tax", &[("rate", &[])]),
        ("coupon", &[("redeem", &[])]),
        ("stockroom", &[("take", &["sku", "qty"])]),
        (
            "basket",
            &[
                ("fill", &["lines"]),
                ("discounted", &["lines"]),
                ("crash_after_take", &["sku"]),
            ],
        ),
        ("db", &[("query", &["sql", "params"])]),
    ];
    for (name, ops) in specs {
        let operations = ops
            .iter()
            .map(|(op, ps)| {
                (
                    (*op).to_string(),
                    ps.iter().map(|s| (*s).to_string()).collect(),
                )
            })
            .collect();
        let swap = if *name == "db" {
            Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("shop".into()),
                ..Default::default()
            })
        } else if swapped_prompts.contains(name) {
            Some(Substitution {
                kind: "prompt".into(),
                prompt: Some(prompt(name)),
                resource: None,
                ..Default::default()
            })
        } else {
            None
        };
        let mut errors = BTreeMap::new();
        if *name == "stockroom" && typed {
            errors.insert("OUT_OF_STOCK".into(), "shop/errors.go#ErrOutOfStock".into());
        }
        modules.insert(
            prompt(name),
            DoorModule {
                file: format!("shop/{name}.go"),
                operations,
                swap,
                errors,
            },
        );
    }
    DoorSetup {
        modules,
        declared_errors: vec!["OUT_OF_STOCK".into()],
        ..Default::default()
    }
}

type Route<'a> = (&'a str, &'a str, &'a str, &'a [(&'a str, &'a str)]);

fn make_shop_host(doors: Vec<(&str, Executor)>, routes: &[Route], tea: i64) -> DoorPool {
    let grants = DbGrants {
        read: true,
        write: true,
    };
    let mut config = DoorConfig {
        local_test_mode: true,
        record: true,
        ..Default::default()
    };
    for (module, op, door, invokes) in routes {
        config.routes.insert(
            (prompt(module), (*op).to_string()),
            DoorRoute {
                door: (*door).to_string(),
                invokes: invokes
                    .iter()
                    .map(|(m, o)| (prompt(m), (*o).to_string()))
                    .collect(),
                actions: ["sql.local_query".to_string()].into(),
                errors: ["OUT_OF_STOCK".to_string()].into(),
                db_grants: BTreeMap::from([("shop".into(), grants)]),
            },
        );
    }
    let seed = format!(
        "create table items(sku text primary key, stock integer); insert into items values('tea',{tea}),('milk',0);"
    );
    config.databases.insert(
        "shop".into(),
        DatabaseResource {
            seed,
            grants,
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(config, "").unwrap();
    for (name, door) in doors {
        pool.bind(name.into(), door).unwrap();
    }
    pool
}

fn ask_shop(pool: &mut DoorPool, module: &str, op: &str, input: Value) -> String {
    match pool.turn(
        Call {
            prompt: prompt(module),
            op: op.into(),
            input,
        },
        false,
    ) {
        Err(stopped) => format!("stops: {stopped}"),
        Ok(check) => {
            let answer = check.error.map_or_else(
                || {
                    check
                        .result
                        .get("total")
                        .unwrap_or(&check.result)
                        .to_string()
                },
                |e| e.code,
            );
            let tables = check.recording.unwrap().after_tables;
            let tea = tables["shop"]["items"]
                .iter()
                .find(|row| row["sku"] == "tea")
                .unwrap()["stock"]
                .clone();
            format!("{}, {tea} left", answer.trim_end_matches(".0"))
        }
    }
}

#[test]
fn go_shop_parity_through_shared_host() {
    if !go_available() {
        eprintln!("skipping go_shop_parity_through_shared_host: go toolchain not present");
        return;
    }

    let plain = make_stand_in("");
    let stockroom_prompt = make_stand_in("stockroom");
    let tax_prompt = make_stand_in("tax");
    let coupon_prompt = make_stand_in("coupon");

    let go_root = tempdir().unwrap();
    let go_state = tempdir().unwrap();
    write_files(go_root.path(), GO_SHOP_FILES);

    let open_shop = |setup: &DoorSetup| -> std::io::Result<Executor> {
        open_go_exec(go_root.path(), go_state.path(), setup)
    };

    let line = |sku: &str, qty: i64| json!({"sku": sku, "qty": qty, "price": 7});
    let cart = |lines: Vec<Value>| json!({"cart": {"lines": lines}});

    // 1. Prompt calls existing local Go code (inventory + pricing)
    let code = go_shop_setup(&[], true);
    for (stock, want) in [(3, "14, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", plain.open().unwrap()),
                ("shop", open_shop(&code).unwrap()),
            ],
            &[
                (
                    "checkout",
                    "checkout",
                    "prompt",
                    &[("inventory", "reserve"), ("pricing", "quote")],
                ),
                ("inventory", "reserve", "shop", &[]),
                ("pricing", "quote", "shop", &[]),
            ],
            stock,
        );
        assert_eq!(
            ask_shop(
                &mut pool,
                "checkout",
                "checkout",
                cart(vec![line("tea", 2)])
            ),
            want,
            "go: prompt calls code ({stock} in stock)"
        );
    }

    // 2. Prompt calls existing local Go stockroom with typed sentinel ErrOutOfStock
    let mut pool = make_shop_host(
        vec![
            ("prompt", stockroom_prompt.open().unwrap()),
            ("shop", open_shop(&code).unwrap()),
        ],
        &[
            (
                "checkout",
                "checkout",
                "prompt",
                &[("stockroom", "take"), ("pricing", "quote")],
            ),
            ("stockroom", "take", "shop", &[]),
            ("pricing", "quote", "shop", &[]),
        ],
        1,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "checkout",
            "checkout",
            cart(vec![line("tea", 2)])
        ),
        "OUT_OF_STOCK, 1 left",
        "go: prompt calls typed stockroom"
    );

    // 3. Local Go code takes tea, then hits declared OUT_OF_STOCK on milk -> keeps tea deduction
    let mut pool = make_shop_host(
        vec![("shop", open_shop(&code).unwrap())],
        &[("checkout", "checkout", "shop", &[])],
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "checkout",
            "checkout",
            cart(vec![line("tea", 2), line("milk", 1)])
        ),
        "OUT_OF_STOCK, 1 left",
        "go: declared error retains prior writes"
    );

    // 4. Local Go code calls swapped hosted prompt (pricing gives 10% off)
    let mixed = go_shop_setup(&["pricing", "stockroom"], true);
    for (stock, want) in [(3, "12.6, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", plain.open().unwrap()),
                ("shop", open_shop(&mixed).unwrap()),
            ],
            &[
                ("checkout", "checkout", "shop", &[("pricing", "quote")]),
                ("pricing", "quote", "prompt", &[]),
            ],
            stock,
        );
        assert_eq!(
            ask_shop(
                &mut pool,
                "checkout",
                "checkout",
                cart(vec![line("tea", 2)])
            ),
            want,
            "go: code calls prompt ({stock} in stock)"
        );
    }

    // 5. Re-entrant: Go checkout -> prompt pricing -> Go tax.rate
    let mut pool = make_shop_host(
        vec![
            ("prompt", tax_prompt.open().unwrap()),
            ("shop", open_shop(&mixed).unwrap()),
        ],
        &[
            ("checkout", "checkout", "shop", &[("pricing", "quote")]),
            ("pricing", "quote", "prompt", &[("tax", "rate")]),
            ("tax", "rate", "shop", &[]),
        ],
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "checkout",
            "checkout",
            cart(vec![line("tea", 2)])
        ),
        "21, 1 left",
        "go: re-entrant checkout -> pricing -> tax"
    );

    // 6. Re-entrant: Go basket.discounted -> prompt pricing -> Go coupon.redeem (persistent state)
    let mut pool = make_shop_host(
        vec![
            ("prompt", coupon_prompt.open().unwrap()),
            ("shop", open_shop(&mixed).unwrap()),
        ],
        &[
            ("basket", "discounted", "shop", &[("pricing", "quote")]),
            ("pricing", "quote", "prompt", &[("coupon", "redeem")]),
            ("coupon", "redeem", "shop", &[]),
        ],
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "discounted",
            json!({"lines": [line("tea", 2)]})
        ),
        "11, 3 left",
        "go: re-entrant basket -> pricing -> coupon"
    );

    // 7. Local Go catches typed ErrOutOfStock from swapped prompt stockroom.take
    let fill_routes: &[Route] = &[
        ("basket", "fill", "shop", &[("stockroom", "take")]),
        ("stockroom", "take", "prompt", &[]),
    ];
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open().unwrap()),
            ("shop", open_shop(&mixed).unwrap()),
        ],
        fill_routes,
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "fill",
            json!({"lines": [line("tea", 1), line("coffee", 1)]})
        ),
        "[\"coffee\"], 3 left",
        "go: local code catches typed ErrOutOfStock from prompt"
    );

    // 8. Undeclared nested error from prompt fails closed & rolls back
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open().unwrap()),
            ("shop", open_shop(&mixed).unwrap()),
        ],
        fill_routes,
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "fill",
            json!({"lines": [line("boom", 1)]})
        ),
        "stops: door-application-error",
        "go: undeclared nested error must fail closed"
    );

    // 9. Undeclared local Go error fails closed & rolls back prior DB writes
    let mut pool = make_shop_host(
        vec![("shop", open_shop(&code).unwrap())],
        &[
            ("basket", "crash_after_take", "shop", &[]),
            ("inventory", "reserve", "shop", &[]),
        ],
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "crash_after_take",
            json!({"sku": "tea"})
        ),
        "stops: door-application-error",
        "go: undeclared local error fails closed"
    );
    let world_after_crash = pool.current_world().unwrap();
    assert_eq!(
        world_after_crash["databases"]["shop"]["items"],
        json!([{"sku": "tea", "stock": 3}, {"sku": "milk", "stock": 0}]),
        "go: undeclared error must roll back prior sql.local_query stock deduction"
    );

    // 10. Untyped setup without ErrOutOfStock mapping does not match `errors.Is` and bubbles declared code
    let untyped = go_shop_setup(&["pricing", "stockroom"], false);
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open().unwrap()),
            ("shop", open_shop(&untyped).unwrap()),
        ],
        fill_routes,
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "fill",
            json!({"lines": [line("tea", 1), line("coffee", 1)]})
        ),
        "OUT_OF_STOCK, 3 left",
        "go: untyped error mapping bubbles OUT_OF_STOCK"
    );

    // 11. Single persistent process across 4 sequential steps preserving in-memory state & DB
    let mut pool = make_shop_host(
        vec![("shop", open_shop(&code).unwrap())],
        &[
            ("checkout", "checkout", "shop", &[]),
            ("coupon", "redeem", "shop", &[]),
        ],
        3,
    );
    let case = pool
        .run_case(
            vec![
                Call {
                    prompt: prompt("coupon"),
                    op: "redeem".into(),
                    input: json!({}),
                },
                Call {
                    prompt: prompt("coupon"),
                    op: "redeem".into(),
                    input: json!({}),
                },
                Call {
                    prompt: prompt("checkout"),
                    op: "checkout".into(),
                    input: cart(vec![line("tea", 2)]),
                },
                Call {
                    prompt: prompt("checkout"),
                    op: "checkout".into(),
                    input: cart(vec![line("tea", 2)]),
                },
            ],
            false,
        )
        .unwrap();
    assert!(case.persistent_process);
    assert_eq!(case.steps.len(), 4);
    assert_eq!(case.steps[0].result.as_f64(), Some(3.0));
    assert_eq!(case.steps[1].result.as_f64(), Some(0.0));
    assert_eq!(case.steps[2].result["total"].as_f64(), Some(14.0));
    assert_eq!(
        case.steps[3].error.as_ref().map(|e| e.code.as_str()),
        Some("OUT_OF_STOCK")
    );
}

#[test]
fn go_adapter_sql_driver_clock_wire_isolation_struct_errors_panic_and_incremental_build() {
    if !go_available() {
        eprintln!("skipping: go toolchain not present");
        return;
    }

    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    let files: &[(&str, &str)] = &[
        ("go.mod", "module example.com/fullgo\n\ngo 1.21\n"),
        (
            "app/errors.go",
            r#"package app

type QuotaError struct {
	Message string
}

func (e *QuotaError) Error() string {
	if e.Message != "" {
		return e.Message
	}
	return "quota exceeded"
}
"#,
        ),
        (
            "app/orders_db.go",
            r#"package app

import (
	"database/sql"
	"errors"
)

func OpenOrdersDB() (*sql.DB, error) {
	return nil, errors.New("real orders db unavailable")
}

func ExecOrderStmt(statement string, params []interface{}) (interface{}, error) {
	return nil, errors.New("stub stmt")
}
"#,
        ),
        (
            "app/catalog_db.go",
            r#"package app

import (
	"database/sql"
	"errors"
)

func OpenCatalogDB() (*sql.DB, error) {
	return nil, errors.New("real catalog db unavailable")
}
"#,
        ),
        (
            "app/quota_client.go",
            r#"package app

func CheckQuota(failQuota bool) (map[string]interface{}, error) {
	return map[string]interface{}{"ok": true}, nil
}
"#,
        ),
        (
            "app/service.go",
            r#"package app

import (
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	t "time"
)

func init() {
	// Noisy stdout in init() must be redirected to stderr and never corrupt NDJSON wire!
	fmt.Println("NOISY INIT STDOUT LINE")
	_, _ = os.Stdout.WriteString("RAW FD1 INIT NOISE\n")
}

type OrderSummary struct {
	Greeting   string `json:"greeting"`
	Sum        int    `json:"sum"`
	NowUTC     string `json:"now_utc"`
	SinceSecs  int64  `json:"since_secs"`
	UntilSecs  int64  `json:"until_secs"`
	ClockFnUTC string `json:"clock_fn_utc"`
	Shadowed   string `json:"shadowed"`
	StdinLen   int    `json:"stdin_len"`
	Price      int64  `json:"price"`
	InsertedID int64  `json:"inserted_id"`
	Affected   int64  `json:"affected"`
	OrderTime  string `json:"order_time"`
}

func ProcessOrder(ctx context.Context, name string, greeting *string, sku string, qty int, vals ...int) (OrderSummary, error) {
	fmt.Println("NOISY CALL STDOUT:", name)
	stdinData, _ := io.ReadAll(os.Stdin)

	g := "Hello"
	if greeting != nil {
		g = *greeting
	}
	total := 0
	for _, v := range vals {
		total += v
	}

	// Read from read-only catalog DB via standard database/sql
	catDB, err := OpenCatalogDB()
	if err != nil {
		return OrderSummary{}, err
	}
	defer catDB.Close()
	var price int64
	if err := catDB.QueryRowContext(ctx, "SELECT price FROM products WHERE sku = ?", sku).Scan(&price); err != nil {
		return OrderSummary{}, err
	}

	// Write to read-write orders DB via standard database/sql
	ordDB, err := OpenOrdersDB()
	if err != nil {
		return OrderSummary{}, err
	}
	defer ordDB.Close()
	res, err := ordDB.ExecContext(ctx, "INSERT INTO orders (sku, qty, total) VALUES (?, ?, ?)", sku, qty, price*int64(qty))
	if err != nil {
		return OrderSummary{}, err
	}
	insID, _ := res.LastInsertId()
	aff, _ := res.RowsAffected()

	var createdAt string
	if err := ordDB.QueryRowContext(ctx, "SELECT created_at FROM orders WHERE id = ?", insID).Scan(&createdAt); err != nil {
		return OrderSummary{}, err
	}

	now := t.Now()
	clockFn := t.Now
	base := t.Date(2026, 6, 15, 10, 0, 0, 0, t.UTC)
	future := t.Date(2026, 6, 15, 11, 0, 0, 0, t.UTC)
	sinceSecs := int64(t.Since(base).Seconds())
	untilSecs := int64(t.Until(future).Seconds())

	// Local variable shadowing `t` must NOT be rewritten!
	shadowed := func() string {
		t := "local-shadow-preserved"
		return t
	}()

	return OrderSummary{
		Greeting:   fmt.Sprintf("%s, %s!", g, name),
		Sum:        total,
		NowUTC:     now.UTC().Format(t.RFC3339),
		SinceSecs:  sinceSecs,
		UntilSecs:  untilSecs,
		ClockFnUTC: clockFn().UTC().Format(t.RFC3339),
		Shadowed:   shadowed,
		StdinLen:   len(stdinData),
		Price:      price,
		InsertedID: insID,
		Affected:   aff,
		OrderTime:  createdAt,
	}, nil
}

func TryCatalogWrite(sku string) error {
	catDB, err := OpenCatalogDB()
	if err != nil {
		return err
	}
	defer catDB.Close()
	_, err = catDB.Exec("UPDATE products SET price = 1 WHERE sku = ?", sku)
	return err
}

func RunAllowlistedStmt(sku string) (interface{}, error) {
	return ExecOrderStmt("count_orders", []interface{}{sku})
}

func CheckQuotaWithTypedError(failQuota bool) (string, error) {
	_, err := CheckQuota(failQuota)
	if err != nil {
		var qe *QuotaError
		if errors.As(err, &qe) {
			return "caught:" + qe.Error(), nil
		}
		return "", err
	}
	return "allowed", nil
}

func EmitTypedQuotaError() error {
	return &QuotaError{Message: "monthly limit hit"}
}

func PanicWithSecret() string {
	panic("TOP_SECRET_PANIC_TOKEN_XYZ")
}
"#,
        ),
    ];
    write_files(dir.path(), files);

    let mut file_hashes = BTreeMap::new();
    for (rel, _) in files {
        file_hashes.insert((*rel).to_owned(), sha256_file(&dir.path().join(rel)));
    }

    let mut modules = BTreeMap::new();
    modules.insert(
        prompt("service"),
        DoorModule {
            file: "app/service.go".into(),
            operations: BTreeMap::from([
                (
                    "process_order".into(),
                    vec![
                        "name".into(),
                        "greeting".into(),
                        "sku".into(),
                        "qty".into(),
                        "vals".into(),
                    ],
                ),
                ("try_catalog_write".into(), vec!["sku".into()]),
                ("run_allowlisted_stmt".into(), vec!["sku".into()]),
                (
                    "check_quota_with_typed_error".into(),
                    vec!["fail_quota".into()],
                ),
                ("emit_typed_quota_error".into(), vec![]),
                ("panic_with_secret".into(), vec![]),
            ]),
            swap: None,
            errors: BTreeMap::from([("QUOTA_EXCEEDED".into(), "app/errors.go#QuotaError".into())]),
        },
    );
    modules.insert(
        prompt("orders_db"),
        DoorModule {
            file: "app/orders_db.go".into(),
            operations: BTreeMap::from([
                ("open_orders_db".into(), vec![]),
                (
                    "exec_order_stmt".into(),
                    vec!["statement".into(), "params".into()],
                ),
            ]),
            swap: Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("orders".into()),
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        prompt("catalog_db"),
        DoorModule {
            file: "app/catalog_db.go".into(),
            operations: BTreeMap::from([("open_catalog_db".into(), vec![])]),
            swap: Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("catalog".into()),
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        prompt("quota"),
        DoorModule {
            file: "app/quota_client.go".into(),
            operations: BTreeMap::from([("check_quota".into(), vec!["fail_quota".into()])]),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some(prompt("quota")),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::from([("QUOTA_EXCEEDED".into(), "app/errors.go#QuotaError".into())]),
        },
    );

    let setup = DoorSetup {
        modules,
        file_hashes: Some(file_hashes),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: true,
        declared_errors: vec!["QUOTA_EXCEEDED".into()],
        ..Default::default()
    };

    // 1. Verify incremental prepare writes files once, then 0 files on identical second prepare!
    let out_dir = dir.path().join(GO_DOOR_REL_DIR);
    let prep1 = prepare_go_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(!prep1.rewritten_files.is_empty());
    let prep2 = prepare_go_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(
        prep2.rewritten_files.is_empty(),
        "second identical prepare must rewrite 0 files, got {:?}",
        prep2.rewritten_files
    );

    // 2. Build binary once
    let bin = build_go_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(bin.is_file());

    let standin = make_stand_in("");
    let make_host = |fixed_time: &str, record: bool| {
        let mut s = setup.clone();
        s.fixed_time = Some(fixed_time.into());
        s.record = record;
        // NOTE: reusing ALREADY-BUILT binary with different `fixed_time` & `record` — zero rebuild!
        let go_exec =
            open_go_exec_with_bin(dir.path(), state.path(), &s, go_door_binary_rel_path()).unwrap();

        let mut cfg = DoorConfig {
            local_test_mode: true,
            fixed_time: Some(fixed_time.into()),
            record,
            ..Default::default()
        };
        cfg.statements.insert(
            "count_orders".into(),
            "SELECT COUNT(*) AS cnt FROM orders WHERE sku = ?".into(),
        );
        cfg.databases.insert(
            "catalog".into(),
            DatabaseResource {
                seed: "CREATE TABLE products(sku TEXT PRIMARY KEY, price INTEGER); INSERT INTO products VALUES('tea', 700);".into(),
                grants: DbGrants { read: true, write: false },
                ..Default::default()
            },
        );
        cfg.databases.insert(
            "orders".into(),
            DatabaseResource {
                seed: "CREATE TABLE orders(id INTEGER PRIMARY KEY AUTOINCREMENT, sku TEXT, qty INTEGER, total INTEGER, created_at TEXT DEFAULT CURRENT_TIMESTAMP);".into(),
                grants: DbGrants { read: true, write: true },
                ..Default::default()
            },
        );
        let db_grants = BTreeMap::from([
            (
                "catalog".into(),
                DbGrants {
                    read: true,
                    write: false,
                },
            ),
            (
                "orders".into(),
                DbGrants {
                    read: true,
                    write: true,
                },
            ),
        ]);
        let actions: std::collections::BTreeSet<String> = [
            "sql.local_query".to_string(),
            "sql.execute".to_string(),
            "clock.now".to_string(),
        ]
        .into();
        for op in [
            "process_order",
            "try_catalog_write",
            "run_allowlisted_stmt",
            "check_quota_with_typed_error",
            "emit_typed_quota_error",
            "panic_with_secret",
        ] {
            let mut invokes = std::collections::BTreeSet::new();
            if op == "check_quota_with_typed_error" {
                invokes.insert((prompt("quota"), "check_quota".into()));
            }
            cfg.routes.insert(
                (prompt("service"), op.into()),
                DoorRoute {
                    door: "goapp".into(),
                    invokes,
                    actions: actions.clone(),
                    errors: ["QUOTA_EXCEEDED".to_string()].into(),
                    db_grants: db_grants.clone(),
                },
            );
        }
        cfg.routes.insert(
            (prompt("quota"), "check_quota".into()),
            DoorRoute {
                door: "prompt".into(),
                invokes: Default::default(),
                actions: Default::default(),
                errors: ["QUOTA_EXCEEDED".to_string()].into(),
                db_grants: Default::default(),
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("goapp".into(), go_exec).unwrap();
        pool.bind("prompt".into(), standin.open().unwrap()).unwrap();
        pool
    };

    // 3. Exercise database/sql multi-DB, omitted optional pointer param, variadic, fixed clock, shadowed `t`, wire FD isolation
    let mut pool = make_host("2026-06-15T10:30:00Z", true);
    let check = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "process_order".into(),
                input: json!({"name": "Ada", "sku": "tea", "qty": 3, "vals": [10, 20, 12]}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check.result["greeting"], "Hello, Ada!");
    assert_eq!(check.result["sum"], 42);
    assert_eq!(check.result["now_utc"], "2026-06-15T10:30:00Z");
    assert_eq!(check.result["since_secs"], 1800);
    assert_eq!(check.result["until_secs"], 1800);
    assert_eq!(check.result["clock_fn_utc"], "2026-06-15T10:30:00Z");
    assert_eq!(check.result["shadowed"], "local-shadow-preserved");
    assert_eq!(check.result["stdin_len"], 0);
    assert_eq!(check.result["price"], 700);
    assert_eq!(check.result["inserted_id"], 1);
    assert_eq!(check.result["affected"], 1);
    assert_eq!(check.result["order_time"], "2026-06-15 10:30:00");

    // 4. Allowlisted `sql.execute` sees the inserted row
    let stmt_res = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "run_allowlisted_stmt".into(),
                input: json!({"sku": "tea"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(stmt_res.result[0]["cnt"], 1);

    // 5. Write to read-only catalog DB fails closed with `door-sql-grant-denied`
    let denied = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "try_catalog_write".into(),
                input: json!({"sku": "tea"}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(denied.to_string(), "door-sql-grant-denied");

    // 6. Bidirectional typed struct error `*QuotaError` (incoming from prompt + outgoing from Go)
    let mut pool2 = make_host("2026-06-15T10:30:00Z", false);
    let caught = pool2
        .turn(
            Call {
                prompt: prompt("service"),
                op: "check_quota_with_typed_error".into(),
                input: json!({"fail_quota": true}),
            },
            false,
        )
        .unwrap();
    assert_eq!(caught.result, "caught:quota exceeded");

    let emitted = pool2
        .turn(
            Call {
                prompt: prompt("service"),
                op: "emit_typed_quota_error".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    let err_obj = emitted
        .error
        .expect("expected declared QUOTA_EXCEEDED error");
    assert_eq!(err_obj.code, "QUOTA_EXCEEDED");
    assert!(err_obj.declared);

    // 7. Panic isolation: must emit sanitized `door-application-error` with zero secret leak
    let panic_err = pool2
        .turn(
            Call {
                prompt: prompt("service"),
                op: "panic_with_secret".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(panic_err.to_string(), "door-application-error");
    assert!(!panic_err.to_string().contains("TOP_SECRET"));

    // 8. Different `fixed_time` works on the SAME already-compiled binary without rebuilding!
    let mut pool3 = make_host("2027-01-02T03:04:05Z", false);
    let check3 = pool3
        .turn(
            Call {
                prompt: prompt("service"),
                op: "process_order".into(),
                input: json!({"name": "Grace", "greeting": "Howdy", "sku": "tea", "qty": 1, "vals": []}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check3.result["greeting"], "Howdy, Grace!");
    assert_eq!(check3.result["now_utc"], "2027-01-02T03:04:05Z");
    assert_eq!(check3.result["order_time"], "2027-01-02 03:04:05");
}

#[test]
fn go_adapter_sha256_hash_mismatch_build_and_runtime_guards() {
    if !go_available() {
        eprintln!("skipping: go toolchain not present");
        return;
    }

    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            ("go.mod", "module example.com/hashguard\n\ngo 1.21\n"),
            (
                "pkg/calc.go",
                "package pkg\n\nfunc Double(x int) int { return x * 2 }\n",
            ),
        ],
    );
    let mod_hash = sha256_file(&dir.path().join("go.mod"));
    let calc_hash = sha256_file(&dir.path().join("pkg/calc.go"));

    let make_setup = |hashes: BTreeMap<String, String>| DoorSetup {
        modules: BTreeMap::from([(
            prompt("calc"),
            DoorModule {
                file: "pkg/calc.go".into(),
                operations: BTreeMap::from([("double".into(), vec!["x".into()])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        file_hashes: Some(hashes),
        ..Default::default()
    };

    // 1. Build-time wrong hash fails closed with `door-hash-mismatch`
    let bad_setup = make_setup(BTreeMap::from([
        ("go.mod".into(), mod_hash.clone()),
        ("pkg/calc.go".into(), "a".repeat(64)),
    ]));
    let out_dir = dir.path().join(GO_DOOR_REL_DIR);
    let err = build_go_door(dir.path(), &bad_setup, &out_dir).unwrap_err();
    assert_eq!(err.to_string(), "door-hash-mismatch");

    // 2. Build-time unpinned extra `.go` file fails closed with `door-hash-mismatch`
    fs::write(
        dir.path().join("pkg/sneaky.go"),
        "package pkg\n\nfunc Sneaky() int { return 999 }\n",
    )
    .unwrap();
    let missing_pin_setup = make_setup(BTreeMap::from([
        ("go.mod".into(), mod_hash.clone()),
        ("pkg/calc.go".into(), calc_hash.clone()),
    ]));
    let err2 = build_go_door(dir.path(), &missing_pin_setup, &out_dir).unwrap_err();
    assert_eq!(err2.to_string(), "door-hash-mismatch");
    fs::remove_file(dir.path().join("pkg/sneaky.go")).unwrap();

    // 3. Valid pinned build succeeds
    let good_setup = make_setup(BTreeMap::from([
        ("go.mod".into(), mod_hash.clone()),
        ("pkg/calc.go".into(), calc_hash.clone()),
    ]));
    build_go_door(dir.path(), &good_setup, &out_dir).unwrap();

    // 4. Post-build disk tampering is caught on runtime `setup` frame -> `door-hash-mismatch`!
    fs::write(
        dir.path().join("pkg/calc.go"),
        "package pkg\n\nfunc Double(x int) int { return x * 99 }\n",
    )
    .unwrap();
    let exec = open_go_exec_with_bin(
        dir.path(),
        state.path(),
        &good_setup,
        go_door_binary_rel_path(),
    )
    .unwrap();
    let mut cfg = DoorConfig::default();
    cfg.routes.insert(
        (prompt("calc"), "double".into()),
        DoorRoute {
            door: "goapp".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("goapp".into(), exec).unwrap();
    let rt_err = pool
        .turn(
            Call {
                prompt: prompt("calc"),
                op: "double".into(),
                input: json!({"x": 4}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(rt_err.to_string(), "door-hash-mismatch");
}

#[test]
fn go_adapter_package_main_interfaces_func_vars_and_local_replace_module() {
    if !go_available() {
        eprintln!("skipping: go toolchain not present");
        return;
    }

    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "go.mod",
                "module example.com/mainapp\n\ngo 1.21\n\nrequire example.com/clocklib v0.0.0\n\nreplace example.com/clocklib => ./libs/clocklib\n",
            ),
            (
                "libs/clocklib/go.mod",
                "module example.com/clocklib\n\ngo 1.21\n",
            ),
            (
                "libs/clocklib/clock.go",
                "package clocklib\n\nimport \"time\"\n\nfunc Stamp() string {\n\treturn time.Now().UTC().Format(time.RFC3339)\n}\n",
            ),
            (
                "main.go",
                r#"package main

import (
	"fmt"
	"example.com/clocklib"
)

func init() {
	fmt.Println("MAIN INIT NOISE")
}

func main() {
	panic("original main must never be executed by pdd_door")
}

type Pricer interface {
	Quote(amount int) int
}

type DefaultPricer struct{}

func Compute(amount int) map[string]interface{} {
	var p Pricer = DefaultPricer{}
	q := p.Quote(amount)
	d := Discount(q)
	return map[string]interface{}{
		"quoted":     q,
		"discounted": d,
		"stamp":      clocklib.Stamp(),
	}
}
"#,
            ),
            (
                "pricer.go",
                r#"package main

func (DefaultPricer) Quote(amount int) int {
	return amount
}

var Discount = func(amount int) int {
	return amount
}
"#,
            ),
        ],
    );

    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt("main"),
                DoorModule {
                    file: "main.go".into(),
                    operations: BTreeMap::from([("compute".into(), vec!["amount".into()])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                prompt("pricer"),
                DoorModule {
                    file: "pricer.go".into(),
                    operations: BTreeMap::from([
                        ("Quote".into(), vec!["amount".into()]),
                        ("Discount".into(), vec!["amount".into()]),
                    ]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some(prompt("pricer")),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        fixed_time: Some("2026-08-01T12:00:00Z".into()),
        ..Default::default()
    };

    let standin = make_stand_in("");
    let go_exec = open_go_exec(dir.path(), state.path(), &setup).unwrap();

    let mut cfg = DoorConfig {
        fixed_time: Some("2026-08-01T12:00:00Z".into()),
        ..Default::default()
    };
    cfg.routes.insert(
        (prompt("main"), "compute".into()),
        DoorRoute {
            door: "goapp".into(),
            invokes: [
                (prompt("pricer"), "Quote".into()),
                (prompt("pricer"), "Discount".into()),
            ]
            .into(),
            ..Default::default()
        },
    );
    for op in ["Quote", "Discount"] {
        cfg.routes.insert(
            (prompt("pricer"), op.into()),
            DoorRoute {
                door: "prompt".into(),
                ..Default::default()
            },
        );
    }
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("goapp".into(), go_exec).unwrap();
    pool.bind("prompt".into(), standin.open().unwrap()).unwrap();

    let res = pool
        .turn(
            Call {
                prompt: prompt("main"),
                op: "compute".into(),
                input: json!({"amount": 10}),
            },
            false,
        )
        .unwrap();
    assert_eq!(res.result["quoted"], 20);
    assert_eq!(res.result["discounted"], 15);
    assert_eq!(res.result["stamp"], "2026-08-01T12:00:00Z");
}

#[test]
fn go_adapter_security_out_dir_symlinks_multiple_main_and_non_pdd_builder_isolation() {
    let dir = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            ("go.mod", "module example.com/sec\n\ngo 1.21\n"),
            ("cmd/a/main.go", "package main\nfunc A() int { return 1 }\n"),
            ("cmd/b/main.go", "package main\nfunc B() int { return 2 }\n"),
        ],
    );

    // 1. Non-empty unowned out_dir fails closed with `permission`
    let unowned = dir.path().join("target/pdd-door-go-unowned");
    fs::create_dir_all(&unowned).unwrap();
    fs::write(unowned.join("user.txt"), "do not touch").unwrap();
    let simple_setup = DoorSetup {
        file: Some("cmd/a/main.go".into()),
        export: Some("A".into()),
        ..Default::default()
    };
    let err = prepare_go_door(dir.path(), &simple_setup, &unowned).unwrap_err();
    assert_eq!(err.to_string(), "permission");

    // 2. CLI `--out` rejects unsafe paths
    let cli_err =
        run_go_door_build_cli(dir.path(), &["--out".into(), "target/debug".into()]).unwrap_err();
    assert_eq!(cli_err.to_string(), "permission");

    // 3. Symlink inside managed out_dir fails closed with `permission`
    #[cfg(unix)]
    {
        let owned = dir.path().join("target/pdd-door-go-sym");
        fs::create_dir_all(&owned).unwrap();
        fs::write(owned.join(".pdd-door-managed"), "pdd.door.v2.go\n").unwrap();
        std::os::unix::fs::symlink(dir.path().join("go.mod"), owned.join("escape")).unwrap();
        let sym_err = prepare_go_door(dir.path(), &simple_setup, &owned).unwrap_err();
        assert_eq!(sym_err.to_string(), "permission");
    }

    // 4. Two distinct `package main` directories in one setup fails closed
    if go_available() {
        let multi_main = DoorSetup {
            modules: BTreeMap::from([
                (
                    prompt("a"),
                    DoorModule {
                        file: "cmd/a/main.go".into(),
                        operations: BTreeMap::from([("A".into(), vec![])]),
                        swap: None,
                        errors: BTreeMap::new(),
                    },
                ),
                (
                    prompt("b"),
                    DoorModule {
                        file: "cmd/b/main.go".into(),
                        operations: BTreeMap::from([("B".into(), vec![])]),
                        swap: None,
                        errors: BTreeMap::new(),
                    },
                ),
            ]),
            ..Default::default()
        };
        let err = prepare_go_door(
            dir.path(),
            &multi_main,
            &dir.path().join("target/pdd-door-go-multi"),
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "go-door-multiple-main-packages");
    }
}

#[test]
fn go_adapter_single_file_embed_pinning_indirect_start_and_concurrent_builds() {
    if !go_available() {
        eprintln!("skipping: go toolchain not present");
        return;
    }

    // 1. Standalone `.go` file without `go.mod` + single-file mode + `//go:embed` pinning
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            ("banner.txt", "EMBEDDED_OK"),
            (
                "hello.go",
                "package main\n\nimport _ \"embed\"\n\n//go:embed banner.txt\nvar banner string\n\nfunc Hello(who string) string {\n\treturn banner + \":\" + who\n}\n",
            ),
        ],
    );
    let hello_hash = sha256_file(&dir.path().join("hello.go"));
    let banner_hash = sha256_file(&dir.path().join("banner.txt"));

    // Missing `banner.txt` pin must fail closed with `door-hash-mismatch`!
    let missing_embed_pin = DoorSetup {
        file: Some("hello.go".into()),
        export: Some("Hello".into()),
        params: vec!["who".into()],
        file_hashes: Some(BTreeMap::from([("hello.go".into(), hello_hash.clone())])),
        ..Default::default()
    };
    let out_dir = dir.path().join(GO_DOOR_REL_DIR);
    let err = build_go_door(dir.path(), &missing_embed_pin, &out_dir).unwrap_err();
    assert_eq!(err.to_string(), "door-hash-mismatch");

    // Pinning both `hello.go` and `banner.txt` succeeds!
    let pinned_setup = DoorSetup {
        file: Some("hello.go".into()),
        export: Some("Hello".into()),
        params: vec!["who".into()],
        file_hashes: Some(BTreeMap::from([
            ("hello.go".into(), hello_hash.clone()),
            ("banner.txt".into(), banner_hash.clone()),
        ])),
        ..Default::default()
    };

    // 2. Concurrent parallel `build_go_door` on the same `out_dir` serialize cleanly via 2-level lock!
    let p1 = dir.path().to_path_buf();
    let p2 = dir.path().to_path_buf();
    let s1 = pinned_setup.clone();
    let s2 = pinned_setup.clone();
    let o1 = out_dir.clone();
    let o2 = out_dir.clone();
    let h1 = std::thread::spawn(move || build_go_door(&p1, &s1, &o1));
    let h2 = std::thread::spawn(move || build_go_door(&p2, &s2, &o2));
    assert!(h1.join().unwrap().unwrap().is_file());
    assert!(h2.join().unwrap().unwrap().is_file());

    // Execute built binary in single-file mode
    let exec = open_go_exec_with_bin(
        dir.path(),
        state.path(),
        &pinned_setup,
        go_door_binary_rel_path(),
    )
    .unwrap();
    let mut cfg = DoorConfig::default();
    cfg.routes.insert(
        (prompt("hello"), "Hello".into()),
        DoorRoute {
            door: "goapp".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("goapp".into(), exec).unwrap();
    let res = pool
        .turn(
            Call {
                prompt: prompt("hello"),
                op: "Hello".into(),
                input: json!({"who": "Gopher"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(res.result, "EMBEDDED_OK:Gopher");

    // 3. Runtime fingerprint drift (dropping `file_hashes` at runtime on a pinned build) -> `door-hash-mismatch`!
    let unpinned_runtime = DoorSetup {
        file: Some("hello.go".into()),
        export: Some("Hello".into()),
        params: vec!["who".into()],
        file_hashes: None,
        ..Default::default()
    };
    let exec_drift = open_go_exec_with_bin(
        dir.path(),
        state.path(),
        &unpinned_runtime,
        go_door_binary_rel_path(),
    )
    .unwrap();
    let mut cfg2 = DoorConfig::default();
    cfg2.routes.insert(
        (prompt("hello"), "Hello".into()),
        DoorRoute {
            door: "goapp".into(),
            ..Default::default()
        },
    );
    let mut pool2 = DoorPool::new(cfg2, "").unwrap();
    pool2.bind("goapp".into(), exec_drift).unwrap();
    let drift_err = pool2
        .turn(
            Call {
                prompt: prompt("hello"),
                op: "Hello".into(),
                input: json!({"who": "Gopher"}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(drift_err.to_string(), "door-hash-mismatch");

    // 4. `go run ...` as `start` must be refused with `indirect-start`
    let bad_root = tempdir().unwrap();
    let bad_state = tempdir().unwrap();
    let indirect = Binding {
        kind: "door".into(),
        start: vec!["go".into(), "run".into(), ".".into()],
        build: vec![],
        env: vec!["PATH".into()],
    };
    fs::write(bad_root.path().join("app.prompt.md"), "go").unwrap();
    fs::write(bad_root.path().join("source"), "v1").unwrap();
    fs::write(
        bad_root.path().join("pdd.json"),
        serde_json::to_string(&indirect).unwrap(),
    )
    .unwrap();
    let ws = Workspace::at(
        bad_root.path(),
        bad_state.path(),
        BTreeMap::from([("go".into(), indirect)]),
    )
    .unwrap();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snap = unit.capture(bad_root.path()).unwrap();
    ws.record_pass("go", &snap, Origin::LocalPddBuild).unwrap();
    let indirect_err = Executor::verified(
        ws,
        vec![Required {
            stem: "go".into(),
            snapshot: snap,
            policy: Policy::default(),
        }],
    )
    .err()
    .unwrap();
    assert_eq!(indirect_err.to_string(), "indirect-start");

    // 5. Non-`pdd` executable passing `__pdd-door-build-go` is NOT hijacked as a bundled Go door!
    let legacy_root = tempdir().unwrap();
    let legacy_state = tempdir().unwrap();
    let py = if cfg!(windows) { "python" } else { "python3" };
    write_files(
        legacy_root.path(),
        &[(
            "legacy_door.py",
            "import json, sys\nfor line in sys.stdin:\n  req = json.loads(line)\n  assert 'setup' not in req, 'legacy door must not receive setup frame'\n  print(json.dumps({'id': req['id'], 'result': {'legacy': True}}), flush=True)\n",
        )],
    );
    let legacy_binding = Binding {
        kind: "door".into(),
        start: vec![py.into(), "legacy_door.py".into()],
        build: vec![
            py.into(),
            "-c".into(),
            "import sys; assert sys.argv[1] == '__pdd-door-build-go'".into(),
            DOOR_BUILD_GO_ARG.into(),
        ],
        env: vec!["PATH".into(), "HOME".into()],
    };
    fs::write(legacy_root.path().join("app.prompt.md"), "legacy").unwrap();
    fs::write(
        legacy_root.path().join("pdd.json"),
        serde_json::to_string(&legacy_binding).unwrap(),
    )
    .unwrap();
    let lws = Workspace::at(
        legacy_root.path(),
        legacy_state.path(),
        BTreeMap::from([("legacy".into(), legacy_binding)]),
    )
    .unwrap();
    let lunit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["legacy_door.py".into()].into(),
        ["pdd.json".into()].into(),
    );
    let lsnap = lunit.capture(legacy_root.path()).unwrap();
    lws.record_pass("legacy", &lsnap, Origin::LocalPddBuild)
        .unwrap();
    let lexec = Executor::verified(
        lws,
        vec![Required {
            stem: "legacy".into(),
            snapshot: lsnap,
            policy: Policy::default(),
        }],
    )
    .unwrap();
    let mut lcfg = DoorConfig::default();
    lcfg.routes.insert(
        (prompt("legacy"), "ping".into()),
        DoorRoute {
            door: "legacy".into(),
            ..Default::default()
        },
    );
    let mut lpool = DoorPool::new(lcfg, "").unwrap();
    lpool.bind("legacy".into(), lexec).unwrap();
    let lres = lpool
        .turn(
            Call {
                prompt: prompt("legacy"),
                op: "ping".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(lres.result["legacy"], true);
}

#[test]
fn go_adapter_blind_review_hardening_regressions() {
    if !go_available() {
        eprintln!("skipping: go toolchain not present");
        return;
    }

    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            ("go.mod", "module a.example.com/hardening\n\ngo 1.21\n"),
            // Auxiliary package whose import path sorts alphabetically BEFORE `pdd.local/doorrt/wireinit`!
            (
                "ahelper/helper.go",
                "package ahelper\n\nimport \"fmt\"\n\nfunc init() {\n\tfmt.Println(\"AHELPER AUXILIARY INIT STDOUT NOISE\")\n}\n\nfunc Tag() string { return \"aux-ok\" }\n",
            ),
            // Build-tag excluded file with a DIFFERENT package name in the same dir as `app/app.go`!
            (
                "app/tools.go",
                "//go:build tools\n\npackage tools\n\nfunc IgnoredTool() {}\n",
            ),
            // File whose ONLY remaining "time" references after rewriting `time.Now()` are
            // composite type expressions (`make([]time.Time, 0)`, `make(map[string]time.Time)`,
            // `make(chan time.Time, 1)`, generic `pickSecond[int, time.Time](...)`).
            (
                "app/timetypes.go",
                r#"package app

import "time"

func pickSecond[A any, B any](_ A, b B) B { return b }

func CheckTimeCompositeTypes() map[string]interface{} {
	s := make([]time.Time, 0, 1)
	s = append(s, time.Now().UTC())
	m := make(map[string]time.Time, 1)
	m["k"] = s[0]
	ch := make(chan time.Time, 1)
	ch <- pickSecond[int, time.Time](1, m["k"])
	got := <-ch
	return map[string]interface{}{
		"count": len(s),
		"now":   got.Format("2006-01-02T15:04:05Z"),
	}
}
"#,
            ),
            (
                "app/db.go",
                "package app\n\nimport (\n\t\"database/sql\"\n\t\"errors\"\n)\n\nfunc OpenDB() (*sql.DB, error) {\n\treturn nil, errors.New(\"stub\")\n}\n",
            ),
            // Imports "time", calls `time.Now()` (leaving "time" unused after rewrite), AND
            // shadows `time` with a local struct calling `time.Label()`!
            (
                "app/app.go",
                r#"package app

import (
	"math"
	"time"
	"a.example.com/hardening/ahelper"
)

type fakeClock struct{}

func (fakeClock) Label() string { return "shadowed-selector-ok" }

func CheckAll() map[string]interface{} {
	now := time.Now().UTC().Format("2006-01-02T15:04:05Z")
	shadowed := func() string {
		time := fakeClock{}
		return time.Label()
	}()
	return map[string]interface{}{
		"aux":      ahelper.Tag(),
		"now":      now,
		"shadowed": shadowed,
	}
}

func ReturnNaN() float64 {
	return math.NaN()
}

func TxCommitAndRollback() (map[string]interface{}, error) {
	db, err := OpenDB()
	if err != nil {
		return nil, err
	}
	defer db.Close()

	// 1. Idiomatic Commit + deferred Rollback succeeds
	tx1, err := db.Begin()
	if err != nil {
		return nil, err
	}
	if _, err := tx1.Exec("INSERT INTO logs (msg) VALUES (?)", "committed"); err != nil {
		return nil, err
	}
	if err := tx1.Commit(); err != nil {
		return nil, err
	}
	_ = tx1.Rollback()

	// 2. Explicit Rollback after a write must NOT silently succeed!
	tx2, err := db.Begin()
	if err != nil {
		return nil, err
	}
	if _, err := tx2.Exec("INSERT INTO logs (msg) VALUES (?)", "dirty"); err != nil {
		return nil, err
	}
	rbErr := tx2.Rollback()
	return map[string]interface{}{
		"rollback_failed": rbErr != nil,
	}, nil
}
"#,
            ),
        ],
    );

    // Reserved out_dir path injection via `file_hashes` must fail closed with `permission`!
    fs::create_dir_all(dir.path().join(".pdd-rt")).unwrap();
    fs::write(dir.path().join(".pdd-rt/doorrt.go"), "package doorrt\n").unwrap();
    let bad_reserved = DoorSetup {
        file: Some("app/app.go".into()),
        file_hashes: Some(BTreeMap::from([(
            ".pdd-rt/doorrt.go".into(),
            sha256_file(&dir.path().join(".pdd-rt/doorrt.go")),
        )])),
        ..Default::default()
    };
    let res_err = prepare_go_door(
        dir.path(),
        &bad_reserved,
        &dir.path().join("target/pdd-door-go-reserved"),
    )
    .unwrap_err();
    assert_eq!(res_err.to_string(), "permission");
    fs::remove_dir_all(dir.path().join(".pdd-rt")).unwrap();

    // Full build & run of hardening project
    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt("app"),
                DoorModule {
                    file: "app/app.go".into(),
                    operations: BTreeMap::from([
                        ("check_all".into(), vec![]),
                        ("return_nan".into(), vec![]),
                        ("tx_commit_and_rollback".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                prompt("timetypes"),
                DoorModule {
                    file: "app/timetypes.go".into(),
                    operations: BTreeMap::from([("check_time_composite_types".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                prompt("db"),
                DoorModule {
                    file: "app/db.go".into(),
                    operations: BTreeMap::from([("open_db".into(), vec![])]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("logs".into()),
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        fixed_time: Some("2026-09-10T08:00:00Z".into()),
        ..Default::default()
    };

    let exec = open_go_exec(dir.path(), state.path(), &setup).unwrap();
    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-09-10T08:00:00Z".into()),
        ..Default::default()
    };
    let grants = DbGrants {
        read: true,
        write: true,
    };
    cfg.databases.insert(
        "logs".into(),
        DatabaseResource {
            seed: "CREATE TABLE logs(id INTEGER PRIMARY KEY AUTOINCREMENT, msg TEXT);".into(),
            grants,
            ..Default::default()
        },
    );
    for op in ["check_all", "return_nan", "tx_commit_and_rollback"] {
        cfg.routes.insert(
            (prompt("app"), op.into()),
            DoorRoute {
                door: "goapp".into(),
                actions: ["sql.local_query".to_string()].into(),
                db_grants: BTreeMap::from([("logs".into(), grants)]),
                ..Default::default()
            },
        );
    }
    cfg.routes.insert(
        (prompt("timetypes"), "check_time_composite_types".into()),
        DoorRoute {
            door: "goapp".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("goapp".into(), exec).unwrap();

    let res = pool
        .turn(
            Call {
                prompt: prompt("app"),
                op: "check_all".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(res.result["aux"], "aux-ok");
    assert_eq!(res.result["now"], "2026-09-10T08:00:00Z");
    assert_eq!(res.result["shadowed"], "shadowed-selector-ok");

    let tcomp = pool
        .turn(
            Call {
                prompt: prompt("timetypes"),
                op: "check_time_composite_types".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(tcomp.result["count"], 1);
    assert_eq!(tcomp.result["now"], "2026-09-10T08:00:00Z");

    let tx_res = pool
        .turn(
            Call {
                prompt: prompt("app"),
                op: "tx_commit_and_rollback".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(tx_res.result["rollback_failed"], true);

    // Unmarshalable NaN return preserves call `id` -> `door-application-error` (not `door-invalid-frame`)!
    let nan_err = pool
        .turn(
            Call {
                prompt: prompt("app"),
                op: "return_nan".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(nan_err.to_string(), "door-application-error");
}
