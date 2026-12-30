use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Duration,
};
use tempfile::{tempdir, TempDir};

fn py_runner() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runtime-jit/door-v2-py.py")
        .canonicalize()
        .unwrap()
}

fn sha256_file(path: &Path) -> String {
    hex::encode(Sha256::digest(fs::read(path).unwrap()))
}

fn repo_cargo_lock_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("Cargo.lock")
}

/// Seeds `dir/Cargo.lock` from the repository's own `Cargo.lock` so offline builds
/// against a pruned crate cache (such as CI's `Swatinem/rust-cache`, which only retains
/// crates from `pdd`'s lockfile even if a locked version was later yanked on crates.io)
/// resolve deterministically. When `exact` is true, normalizes the lockfile for
/// `dir/Cargo.toml` via `cargo metadata --offline` so pinned `--locked` builds succeed.
fn seed_cargo_lock(dir: &Path, exact: bool) {
    let src = repo_cargo_lock_path();
    if !src.is_file() {
        return;
    }
    fs::copy(&src, dir.join("Cargo.lock")).unwrap();
    if exact {
        let out = Command::new("cargo")
            .args([
                "metadata",
                "--offline",
                "--format-version",
                "1",
                "--manifest-path",
            ])
            .arg(dir.join("Cargo.toml"))
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "seed_cargo_lock cargo metadata failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

fn prompt(module: &str) -> String {
    format!("prompts/{module}.prompt.md")
}

struct ShopProject {
    root: TempDir,
    _state: TempDir,
    ws: Workspace,
    unit: Required,
}

impl ShopProject {
    fn open(&self, setup: Option<&DoorSetup>) -> std::io::Result<Executor> {
        match setup {
            Some(setup) => Executor::verified_with_build_timeout(
                (self.ws.clone(), setup.clone()),
                vec![self.unit.clone()],
                Duration::from_secs(180),
            ),
            None => Executor::verified_with_build_timeout(
                self.ws.clone(),
                vec![self.unit.clone()],
                Duration::from_secs(180),
            ),
        }
    }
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

fn make_project(files: &[(&str, &str)], start: Vec<String>, build: Vec<String>) -> ShopProject {
    let (root, state) = (tempdir().unwrap(), tempdir().unwrap());
    let mut owned = write_files(root.path(), files);
    let binding = Binding {
        kind: "door".into(),
        start,
        build,
        env: [
            "PATH",
            "HOME",
            "CARGO_HOME",
            "RUSTUP_HOME",
            "RUSTUP_TOOLCHAIN",
            "CARGO_BUILD_JOBS",
        ]
        .map(String::from)
        .to_vec(),
    };
    fs::write(root.path().join("app.prompt.md"), "shop").unwrap();
    fs::write(root.path().join("source"), "v1").unwrap();
    fs::write(
        root.path().join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )
    .unwrap();
    owned.push(PathBuf::from("source"));

    let ws = Workspace::at(
        root.path(),
        state.path(),
        BTreeMap::from([("shop".into(), binding)]),
    )
    .unwrap();
    let owned_set = owned
        .into_iter()
        .map(|p| p.to_str().unwrap().to_owned())
        .collect();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        owned_set,
        ["pdd.json".into()].into(),
    );
    let snapshot = unit.capture(root.path()).unwrap();
    ws.record_pass("shop", &snapshot, Origin::LocalPddBuild)
        .unwrap();
    ShopProject {
        root,
        _state: state,
        ws,
        unit: Required {
            stem: "shop".into(),
            snapshot,
            policy: Policy::default(),
        },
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
    for line in given["cart"]["lines"]:
        mod = "stockroom" if mode == "stockroom" else "inventory"
        fn = "take" if mode == "stockroom" else "reserve"
        call(mod, fn, sku=line["sku"], qty=line["qty"])
    return {"total": call("pricing", "quote", lines=given["cart"]["lines"])}

for raw in sys.stdin:
    frame = json.loads(raw)
    try:
        reply = {"result": answer(frame["id"], frame["call"]["op"], frame["call"]["input"])}
    except LookupError as err:
        reply = {"error": {"code": str(err)}}
    print(json.dumps({"id": frame["id"], **reply}), flush=True)
"#;

const PYTHON_SHOP_FILES: &[(&str, &str)] = &[
    ("shop/__init__.py", ""),
    (
        "shop/errors.py",
        "class OutOfStock(Exception):\n    pass\n",
    ),
    (
        "shop/db.py",
        "def query(sql, params):\n    raise RuntimeError(f'no db {sql} {len(params)}')\n",
    ),
    (
        "shop/pricing.py",
        "def quote(lines):\n    return sum(line['price'] * line['qty'] for line in lines)\n",
    ),
    ("shop/tax.py", "def rate():\n    return 0.5\n"),
    (
        "shop/coupon.py",
        "used = False\ndef redeem():\n    global used\n    if used:\n        return 0\n    used = True\n    return 3\n",
    ),
    (
        "shop/inventory.py",
        "from shop.db import query\n\ndef reserve(sku, qty):\n    res = query('select stock from items where sku = ?', [sku])\n    rows = res['rows']\n    if not rows or rows[0][0] < qty:\n        err = Exception('OUT_OF_STOCK')\n        err.code = 'OUT_OF_STOCK'\n        raise err\n    query('update items set stock = stock - ? where sku = ?', [qty, sku])\n",
    ),
    (
        "shop/stockroom.py",
        "from shop.db import query\nfrom shop.errors import OutOfStock\n\ndef take(sku, qty):\n    res = query('select stock from items where sku = ?', [sku])\n    rows = res['rows']\n    if not rows or rows[0][0] < qty:\n        raise OutOfStock(sku)\n    query('update items set stock = stock - ? where sku = ?', [qty, sku])\n",
    ),
    (
        "shop/checkout.py",
        "from shop.inventory import reserve\nfrom shop.pricing import quote\n\ndef checkout(cart):\n    for line in cart['lines']:\n        reserve(line['sku'], line['qty'])\n    return {'total': quote(cart['lines'])}\n",
    ),
    (
        "shop/basket.py",
        "from shop.coupon import redeem\nfrom shop.errors import OutOfStock\nfrom shop.pricing import quote\nfrom shop.stockroom import take\n\ndef fill(lines):\n    missing = []\n    for line in lines:\n        try:\n            take(line['sku'], line['qty'])\n        except OutOfStock:\n            missing.append(line['sku'])\n    return missing\n\ndef discounted(lines):\n    return quote(lines) - redeem()\n\ndef crash_after_take(sku):\n    from shop.db import query\n    query('update items set stock = stock - 1 where sku = ?', [sku])\n    raise RuntimeError('secret internal db password')\n",
    ),
];

const RUST_SHOP_FILES: &[(&str, &str)] = &[
    (
        "Cargo.toml",
        "[package]\nname = \"shop\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde_json = \"1\"\n",
    ),
    (
        "src/lib.rs",
        "pub mod basket;\npub mod checkout;\npub mod coupon;\npub mod db;\npub mod errors;\npub mod inventory;\npub mod pricing;\npub mod stockroom;\npub mod tax;\n",
    ),
    (
        "src/errors.rs",
        "#[derive(Debug, PartialEq)]\npub enum StockError {\n    OutOfStock,\n    Unknown,\n}\n",
    ),
    (
        "src/db.rs",
        "use serde_json::Value;\npub fn query(sql: &str, params: &[Value]) -> Vec<Value> {\n    panic!(\"no database configured for {sql} {}\", params.len())\n}\n",
    ),
    (
        "src/pricing.rs",
        "pub struct Line {\n    pub sku: String,\n    pub qty: i64,\n    pub price: f64,\n}\npub fn quote(lines: &[Line]) -> f64 {\n    lines.iter().map(|line| line.price * line.qty as f64).sum()\n}\n",
    ),
    ("src/tax.rs", "pub fn rate() -> f64 { 0.5 }\n"),
    (
        "src/coupon.rs",
        "use std::sync::atomic::{AtomicBool, Ordering};\nstatic USED: AtomicBool = AtomicBool::new(false);\npub fn redeem() -> f64 {\n    if USED.swap(true, Ordering::SeqCst) { 0.0 } else { 3.0 }\n}\n",
    ),
    (
        "src/inventory.rs",
        "use crate::db::query;\nuse serde_json::json;\npub fn reserve(sku: &str, qty: i64) -> Result<(), String> {\n    let rows = query(\"select stock from items where sku = ?\", &[json!(sku)]);\n    let stock = rows.first().and_then(|row| row[\"stock\"].as_i64());\n    if stock.is_none_or(|s| s < qty) {\n        return Err(\"OUT_OF_STOCK\".into());\n    }\n    query(\"update items set stock = stock - ? where sku = ?\", &[json!(qty), json!(sku)]);\n    Ok(())\n}\n",
    ),
    (
        "src/stockroom.rs",
        "use crate::db::query;\nuse crate::errors::StockError;\nuse serde_json::json;\npub fn take(sku: &str, qty: i64) -> Result<(), StockError> {\n    let rows = query(\"select stock from items where sku = ?\", &[json!(sku)]);\n    let stock = rows.first().and_then(|row| row[\"stock\"].as_i64()).ok_or(StockError::Unknown)?;\n    if stock < qty {\n        return Err(StockError::OutOfStock);\n    }\n    query(\"update items set stock = stock - ? where sku = ?\", &[json!(qty), json!(sku)]);\n    Ok(())\n}\n",
    ),
    (
        "src/checkout.rs",
        "use crate::inventory::reserve;\nuse crate::pricing::{quote, Line};\npub struct Cart {\n    pub lines: Vec<Line>,\n}\npub struct Receipt {\n    pub total: f64,\n}\npub fn checkout(cart: &Cart) -> Result<Receipt, String> {\n    for line in &cart.lines {\n        reserve(&line.sku, line.qty)?;\n    }\n    Ok(Receipt { total: quote(&cart.lines) })\n}\n",
    ),
    (
        "src/basket.rs",
        "use crate::coupon::redeem;\nuse crate::db::query;\nuse crate::errors::StockError;\nuse crate::pricing::{quote, Line};\nuse crate::stockroom::take;\nuse serde_json::json;\npub fn fill(lines: &[Line]) -> Vec<String> {\n    let mut missing = vec![];\n    for line in lines {\n        match take(&line.sku, line.qty) {\n            Ok(()) => {}\n            Err(StockError::OutOfStock) => missing.push(line.sku.clone()),\n            Err(other) => panic!(\"{other:?}\"),\n        }\n    }\n    missing\n}\npub fn discounted(lines: &[Line]) -> f64 {\n    quote(lines) - redeem()\n}\npub fn crash_after_take(sku: &str) -> Result<i64, String> {\n    query(\"update items set stock = stock - 1 where sku = ?\", &[json!(sku)]);\n    Err(\"secret internal db password\".into())\n}\n",
    ),
];

fn shop_setup(language: &str, swapped_prompts: &[&str], typed: bool) -> DoorSetup {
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
        let file = match language {
            "python" => format!("shop/{name}.py"),
            "rust" => format!("src/{name}.rs"),
            _ => unreachable!(),
        };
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
                returns: if language == "python" {
                    BTreeMap::from([("query".into(), DbReturnShape::Named("raw".into()))])
                } else {
                    BTreeMap::new()
                },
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
            let spec = match language {
                "python" => "shop/errors.py#OutOfStock",
                "rust" => "src/errors.rs#StockError::OutOfStock",
                _ => unreachable!(),
            };
            errors.insert("OUT_OF_STOCK".into(), spec.into());
        }
        modules.insert(
            prompt(name),
            DoorModule {
                file,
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

fn make_stand_in(mode: &str) -> ShopProject {
    let mut start = vec!["python3".into(), "hosted_stand_in.py".into()];
    if !mode.is_empty() {
        start.push(mode.into());
    }
    make_project(&[("hosted_stand_in.py", HOSTED_STAND_IN_PY)], start, vec![])
}

fn open_rust_exec(
    project_root: &Path,
    state_dir: &Path,
    setup: &DoorSetup,
) -> std::io::Result<Executor> {
    let out_dir = project_root.join(RUST_DOOR_REL_DIR);
    build_rust_door(project_root, setup, &out_dir)?;
    let bin = rust_door_binary_rel_path().to_string();
    let binding = Binding {
        kind: "door".into(),
        start: vec![bin],
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
    };
    fs::write(project_root.join("app.prompt.md"), "shop")?;
    fs::write(project_root.join("source"), "v1")?;
    fs::write(
        project_root.join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )?;
    let ws = Workspace::at(
        project_root,
        state_dir,
        BTreeMap::from([("shop".into(), binding)]),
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
    ws.record_pass("shop", &snapshot, Origin::LocalPddBuild)?;
    Executor::verified(
        (ws, setup.clone()),
        vec![Required {
            stem: "shop".into(),
            snapshot,
            policy: Policy::default(),
        }],
    )
}

fn verify_shop_in(language: &str) {
    let plain = make_stand_in("");
    let stockroom_prompt = make_stand_in("stockroom");
    let tax_prompt = make_stand_in("tax");
    let coupon_prompt = make_stand_in("coupon");

    let py_shop = if language == "python" {
        Some(make_project(
            PYTHON_SHOP_FILES,
            vec![
                "python3".into(),
                py_runner().to_str().unwrap().to_owned(),
                ".".into(),
            ],
            vec![],
        ))
    } else {
        None
    };

    let rust_root = tempdir().unwrap();
    let rust_state = tempdir().unwrap();
    if language == "rust" {
        write_files(rust_root.path(), RUST_SHOP_FILES);
        seed_cargo_lock(rust_root.path(), false);
    }

    let open_shop = |setup: &DoorSetup| -> std::io::Result<Executor> {
        if language == "python" {
            py_shop.as_ref().unwrap().open(Some(setup))
        } else {
            open_rust_exec(rust_root.path(), rust_state.path(), setup)
        }
    };

    let line = |sku: &str, qty: i64| json!({"sku": sku, "qty": qty, "price": 7});
    let cart = |lines: Vec<Value>| json!({"cart": {"lines": lines}});

    // 1. Prompt calls existing local code (inventory + pricing)
    let code = shop_setup(language, &[], true);
    for (stock, want) in [(3, "14, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", plain.open(None).unwrap()),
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
            "{language}: prompt calls code ({stock} in stock)"
        );
    }

    // 2. Prompt calls existing local stockroom with typed OutOfStock error
    let mut pool = make_shop_host(
        vec![
            ("prompt", stockroom_prompt.open(None).unwrap()),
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
        "{language}: prompt calls typed stockroom"
    );

    // 3. Code takes tea, then hits declared OUT_OF_STOCK on milk -> keeps tea deduction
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
        "{language}: declared error retains prior writes"
    );

    // 4. Local code calls a hosted/stubbed prompt (pricing gives 10% off)
    let mixed = shop_setup(language, &["pricing", "stockroom"], true);
    for (stock, want) in [(3, "12.6, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", plain.open(None).unwrap()),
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
            "{language}: code calls prompt ({stock} in stock)"
        );
    }

    // 5. Re-entrant call: local checkout -> hosted pricing -> calls BACK into local tax
    let mut pool = make_shop_host(
        vec![
            ("prompt", tax_prompt.open(None).unwrap()),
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
        "{language}: re-entrant call into same program"
    );

    // 6. Single persistent process per case (shared module state for coupon.redeem)
    for (label, coupon_door, want) in [
        ("one program per case", "shop", "11, 3 left"),
        ("separate program", "other", "8, 3 left"),
    ] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", coupon_prompt.open(None).unwrap()),
                ("shop", open_shop(&mixed).unwrap()),
                ("other", open_shop(&mixed).unwrap()),
            ],
            &[
                ("basket", "discounted", "shop", &[("pricing", "quote")]),
                ("pricing", "quote", "prompt", &[("coupon", "redeem")]),
                ("coupon", "redeem", coupon_door, &[]),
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
            want,
            "{language}: {label}"
        );
    }

    // 7. Declared typed error caught and handled by local code without failing run
    let fill_routes: &[Route] = &[
        ("basket", "fill", "shop", &[("stockroom", "take")]),
        ("stockroom", "take", "prompt", &[]),
    ];
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open(None).unwrap()),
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
        "{language}: local code catches typed OutOfStock from prompt"
    );

    // 8. Undeclared nested error from prompt fails closed & rolls back
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open(None).unwrap()),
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
        "{language}: undeclared nested error must fail closed"
    );

    // 9. Undeclared local error fails closed & rolls back prior DB writes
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
        "{language}: undeclared local error fails closed"
    );
    let world_after_crash = pool.current_world().unwrap();
    assert_eq!(
        world_after_crash["databases"]["shop"]["items"],
        json!([{"sku": "tea", "stock": 3}, {"sku": "milk", "stock": 0}]),
        "{language}: undeclared error must roll back prior sql.local_query stock deduction: {world_after_crash}"
    );

    // 10. Untyped setup without error class mapping fails
    let untyped = shop_setup(language, &["pricing", "stockroom"], false);
    let untyped_got = match open_shop(&untyped) {
        Err(err) => format!("stops: {err}"),
        Ok(program) => ask_shop(
            &mut make_shop_host(
                vec![("prompt", plain.open(None).unwrap()), ("shop", program)],
                fill_routes,
                3,
            ),
            "basket",
            "fill",
            json!({"lines": [line("tea", 1), line("coffee", 1)]}),
        ),
    };
    assert_eq!(
        untyped_got,
        if language == "rust" {
            // Rust compiles swapped modules cleanly even when their error type does not implement
            // `From<String>`, and fails closed with `door-application-error` if an unmapped error arrives.
            "stops: door-application-error"
        } else {
            "OUT_OF_STOCK, 3 left"
        },
        "{language}: untyped error mapping"
    );

    // 11. Single-process multi-step case: sequential steps share state & DB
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
fn python_shop_parity_through_shared_host() {
    verify_shop_in("python");
}

#[test]
fn rust_shop_parity_through_shared_host() {
    verify_shop_in("rust");
}

#[test]
fn python_adapter_named_params_async_hashes_multi_db_and_fixed_clock() {
    let files: &[(&str, &str)] = &[
        ("app/__init__.py", ""),
        (
            "app/orders_db.py",
            "def query(sql, params=()): raise RuntimeError('stub')\n",
        ),
        (
            "app/catalog_db.py",
            "def query(sql, params=()): raise RuntimeError('stub')\n",
        ),
        ("app/helper.py", "def tag(): return 'pinned'\n"),
        ("app/unpinned.py", "def secret(): return 'nope'\n"),
        (
            "app/service.py",
            r#"import datetime
import time
from app.orders_db import query as orders_query
from app.catalog_db import query as catalog_query
from app.helper import tag

def greet(name, greeting="Hello", suffix="!"):
    print("stdout diagnostic must not break NDJSON wire")
    return f"{greeting}, {name}{suffix} ({tag()})"

async def async_clock_and_dbs(sku, qty, note=None):
    res = catalog_query("select price from items where sku = ?", [sku])
    price = res["rows"][0][0]
    orders_query(
        "insert into orders(sku, qty, note) values(?, ?, ?)",
        [sku, qty, note if note is not None else "default"],
    )
    saved = orders_query("select sku, qty, note, created_at from orders where sku = ?", [sku])
    return {
        "price": price,
        "saved": dict(zip(saved["columns"], saved["rows"][0])),
        "iso_now": datetime.datetime.now(datetime.timezone.utc).isoformat().replace("+00:00", "Z"),
        "utcnow": datetime.datetime.utcnow().isoformat() + "Z",
        "today": datetime.date.today().isoformat(),
        "epoch": int(time.time()),
    }

def write_readonly_catalog(sku, price):
    catalog_query("update items set price = ? where sku = ?", [price, sku])
    return {"ok": True}

def lazy_unpinned():
    import app.unpinned
    return app.unpinned.secret()
"#,
        ),
    ];

    let proj = make_project(
        files,
        vec![
            "python3".into(),
            py_runner().to_str().unwrap().to_owned(),
            ".".into(),
        ],
        vec![],
    );

    let mut file_hashes = BTreeMap::new();
    for rel in ["app/__init__.py", "app/helper.py", "app/service.py"] {
        file_hashes.insert(rel.into(), sha256_file(&proj.root.path().join(rel)));
    }

    let mut modules = BTreeMap::new();
    modules.insert(
        prompt("service"),
        DoorModule {
            file: "app/service.py".into(),
            operations: BTreeMap::from([
                (
                    "greet".into(),
                    vec!["name".into(), "greeting".into(), "suffix".into()],
                ),
                (
                    "async_clock_and_dbs".into(),
                    vec!["sku".into(), "qty".into(), "note".into()],
                ),
                (
                    "write_readonly_catalog".into(),
                    vec!["sku".into(), "price".into()],
                ),
                ("lazy_unpinned".into(), vec![]),
            ]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        prompt("orders_db"),
        DoorModule {
            file: "app/orders_db.py".into(),
            operations: BTreeMap::from([
                ("query".into(), vec!["sql".into(), "params".into()]),
                ("query_pairs".into(), vec!["sql".into(), "params".into()]),
            ]),
            swap: Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("orders".into()),
                returns: BTreeMap::from([
                    ("query".into(), DbReturnShape::Named("raw".into())),
                    ("query_pairs".into(), DbReturnShape::Named("raw".into())),
                ]),
            }),
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        prompt("catalog_db"),
        DoorModule {
            file: "app/catalog_db.py".into(),
            operations: BTreeMap::from([("query".into(), vec!["sql".into(), "params".into()])]),
            swap: Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("catalog".into()),
                returns: BTreeMap::from([("query".into(), DbReturnShape::Named("raw".into()))]),
            }),
            errors: BTreeMap::new(),
        },
    );

    let fixed_time = "2026-06-15T10:30:00Z";
    let setup = DoorSetup {
        modules,
        file_hashes: Some(file_hashes),
        fixed_time: Some(fixed_time.into()),
        record: true,
        ..Default::default()
    };

    let rw = DbGrants {
        read: true,
        write: true,
    };
    let ro = DbGrants {
        read: true,
        write: false,
    };
    let make_py_cfg = || {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            fixed_time: Some(fixed_time.into()),
            record: true,
            ..Default::default()
        };
        for op in [
            "greet",
            "async_clock_and_dbs",
            "write_readonly_catalog",
            "lazy_unpinned",
        ] {
            cfg.routes.insert(
                (prompt("service"), op.into()),
                DoorRoute {
                    door: "svc".into(),
                    invokes: Default::default(),
                    actions: ["sql.local_query".into(), "clock.now".into()].into(),
                    errors: Default::default(),
                    db_grants: BTreeMap::from([("orders".into(), rw), ("catalog".into(), ro)]),
                },
            );
        }
        cfg.databases.insert(
            "orders".into(),
            DatabaseResource {
                seed: "create table orders(sku text, qty integer, note text, created_at text default CURRENT_TIMESTAMP);".into(),
                grants: rw,
                ..Default::default()
            },
        );
        cfg.databases.insert(
            "catalog".into(),
            DatabaseResource {
                seed: "create table items(sku text primary key, price integer); insert into items values('tea', 700);".into(),
                grants: ro,
                ..Default::default()
            },
        );

        cfg
    };

    let mut pool = DoorPool::new(make_py_cfg(), "").unwrap();
    pool.bind("svc".into(), proj.open(Some(&setup)).unwrap())
        .unwrap();

    // 1. Named parameter binding with omitted params unset (defaults apply!)
    let g1 = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "greet".into(),
                input: json!({"name": "Ada"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(g1.result, json!("Hello, Ada! (pinned)"));

    let g2 = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "greet".into(),
                input: json!({"name": "Ada", "greeting": "Hi"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(g2.result, json!("Hi, Ada! (pinned)"));

    // 2. Async handler + multi-DB (read catalog, write orders) + fixed clock determinism
    let res = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "async_clock_and_dbs".into(),
                input: json!({"sku": "tea", "qty": 2}),
            },
            false,
        )
        .unwrap();
    assert_eq!(res.result["price"], json!(700));
    assert_eq!(res.result["saved"]["note"], json!("default"));
    assert_eq!(
        res.result["saved"]["created_at"],
        json!("2026-06-15 10:30:00")
    );
    assert_eq!(res.result["iso_now"], json!("2026-06-15T10:30:00Z"));
    assert_eq!(res.result["utcnow"], json!("2026-06-15T10:30:00Z"));
    assert_eq!(res.result["today"], json!("2026-06-15"));
    assert_eq!(res.result["epoch"], json!(1781519400));

    // 3. Multi-DB grant enforcement: write on read-only catalog fails with door-sql-grant-denied
    let denied = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "write_readonly_catalog".into(),
                input: json!({"sku": "tea", "price": 1}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(denied.to_string(), "door-sql-grant-denied");

    // 4. Lazy import of unpinned project file fails closed with door-hash-mismatch
    let mut pool_unpinned = DoorPool::new(make_py_cfg(), "").unwrap();
    pool_unpinned
        .bind("svc".into(), proj.open(Some(&setup)).unwrap())
        .unwrap();
    let unpinned_err = pool_unpinned
        .turn(
            Call {
                prompt: prompt("service"),
                op: "lazy_unpinned".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(unpinned_err.to_string(), "door-hash-mismatch");

    // 5. Tampered file_hashes at setup fails closed with door-hash-mismatch
    let mut bad_setup = setup.clone();
    bad_setup
        .file_hashes
        .as_mut()
        .unwrap()
        .insert("app/service.py".into(), "0".repeat(64));
    let mut bad_pool = DoorPool::new(make_py_cfg(), "").unwrap();
    bad_pool
        .bind("svc".into(), proj.open(Some(&bad_setup)).unwrap())
        .unwrap();
    let hash_err = bad_pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "greet".into(),
                input: json!({"name": "Ada"}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(hash_err.to_string(), "door-hash-mismatch");
}

#[test]
fn rust_adapter_named_params_hashes_multi_db_fixed_clock_and_incremental_build() {
    let dir = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"svc_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde_json = \"1\"\n",
            ),
            (
                "src/lib.rs",
                "pub mod orders_db;\npub mod catalog_db;\npub mod pricing;\npub mod service;\n",
            ),
            (
                "src/orders_db.rs",
                "use serde_json::Value;\npub fn query(_sql: &str, _params: &[Value]) -> Vec<Value> { panic!(\"stub\") }\n",
            ),
            (
                "src/catalog_db.rs",
                "use serde_json::Value;\npub fn query(_sql: &str, _params: &[Value]) -> Vec<Value> { panic!(\"stub\") }\n",
            ),
            (
                "src/pricing.rs",
                "pub fn unit_price(sku: &str) -> i64 { if sku == \"tea\" { 700 } else { 500 } }\n",
            ),
            (
                "src/service.rs",
                r#"use crate::catalog_db::query as catalog_query;
use crate::orders_db::query as orders_query;
use crate::pricing::unit_price;
use serde_json::{json, Value};
use std::time::{SystemTime, UNIX_EPOCH};

pub struct UnrelatedInternalSocket {
    pub stream: std::net::TcpStream,
}

pub fn greet(name: &str, greeting: Option<&str>, repeat: Option<i64>) -> String {
    println!("rust stdout diagnostic must not corrupt NDJSON wire");
    let g = greeting.unwrap_or("Hello");
    let n = repeat.unwrap_or(1).max(1) as usize;
    vec![format!("{g}, {name}!"); n].join(" ")
}

pub fn echo_named_input(input: &str, suffix: Option<&str>) -> Value {
    let ts = format!(
        "{}",
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
    );
    json!({
        "echo": format!("{input}{}", suffix.unwrap_or("")),
        "macro_ts": ts,
    })
}

pub fn clock_and_dbs(sku: &str, qty: i64, note: Option<&str>) -> Value {
    let rows = catalog_query("select price from items where sku = ?", &[json!(sku)]);
    let price = rows[0]["price"].as_i64().unwrap();
    orders_query(
        "insert into orders(sku, qty, note) values(?, ?, ?)",
        &[json!(sku), json!(qty), json!(note.unwrap_or("default"))],
    );
    let saved = orders_query(
        "select sku, qty, note, created_at from orders where sku = ?",
        &[json!(sku)],
    );
    let epoch = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    json!({
        "price": price,
        "local_price": unit_price(sku),
        "saved": saved[0],
        "epoch": epoch,
    })
}

pub fn write_readonly_catalog(sku: &str, price: i64) -> Value {
    catalog_query(
        "update items set price = ? where sku = ?",
        &[json!(price), json!(sku)],
    );
    json!({"ok": true})
}
"#,
            ),
        ],
    );

    seed_cargo_lock(dir.path(), false);
    let all_hashes = BTreeMap::from([
        (
            "Cargo.toml".into(),
            sha256_file(&dir.path().join("Cargo.toml")),
        ),
        (
            "Cargo.lock".into(),
            sha256_file(&dir.path().join("Cargo.lock")),
        ),
        (
            "src/lib.rs".into(),
            sha256_file(&dir.path().join("src/lib.rs")),
        ),
        (
            "src/orders_db.rs".into(),
            sha256_file(&dir.path().join("src/orders_db.rs")),
        ),
        (
            "src/catalog_db.rs".into(),
            sha256_file(&dir.path().join("src/catalog_db.rs")),
        ),
        (
            "src/pricing.rs".into(),
            sha256_file(&dir.path().join("src/pricing.rs")),
        ),
        (
            "src/service.rs".into(),
            sha256_file(&dir.path().join("src/service.rs")),
        ),
    ]);
    let mut modules = BTreeMap::new();
    modules.insert(
        prompt("service"),
        DoorModule {
            file: "src/service.rs".into(),
            operations: BTreeMap::from([
                (
                    "greet".into(),
                    vec!["name".into(), "greeting".into(), "repeat".into()],
                ),
                (
                    "clock_and_dbs".into(),
                    vec!["sku".into(), "qty".into(), "note".into()],
                ),
                (
                    "write_readonly_catalog".into(),
                    vec!["sku".into(), "price".into()],
                ),
                (
                    "echo_named_input".into(),
                    vec!["input".into(), "suffix".into()],
                ),
            ]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        prompt("pricing"),
        DoorModule {
            file: "src/pricing.rs".into(),
            operations: BTreeMap::from([("unit_price".into(), vec!["sku".into()])]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        prompt("orders_db"),
        DoorModule {
            file: "src/orders_db.rs".into(),
            operations: BTreeMap::from([("query".into(), vec!["sql".into(), "params".into()])]),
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
            file: "src/catalog_db.rs".into(),
            operations: BTreeMap::from([("query".into(), vec!["sql".into(), "params".into()])]),
            swap: Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("catalog".into()),
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );

    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);

    // 1a. Build-time hash tamper detection: refuses tampered file hash!
    let mut bad_hashes = all_hashes.clone();
    bad_hashes.insert("src/service.rs".into(), "0".repeat(64));
    let tampered_build_setup = DoorSetup {
        modules: modules.clone(),
        file_hashes: Some(bad_hashes),
        ..Default::default()
    };
    let tamper_err = prepare_rust_door(dir.path(), &tampered_build_setup, &out_dir).unwrap_err();
    assert_eq!(tamper_err.to_string(), "door-hash-mismatch");

    // 1b. Fail-closed partial pinning: omitting compiled crate files (e.g. src/lib.rs) fails closed!
    let partial_setup = DoorSetup {
        modules: modules.clone(),
        file_hashes: Some(BTreeMap::from([(
            "src/service.rs".into(),
            all_hashes["src/service.rs"].clone(),
        )])),
        ..Default::default()
    };
    let partial_err = prepare_rust_door(dir.path(), &partial_setup, &out_dir).unwrap_err();
    assert_eq!(partial_err.to_string(), "door-hash-mismatch");

    // 1c. Path safety: `--out .`, `--out ../escape`, `--out src` are refused without touching files!
    for unsafe_out in [".", "../escape", "src", "/tmp/pdd-unsafe-out"] {
        let out_err =
            run_rust_door_build_cli(dir.path(), &["--out".into(), unsafe_out.into()]).unwrap_err();
        assert_eq!(
            out_err.to_string(),
            "permission",
            "must reject --out {unsafe_out}"
        );
    }
    assert!(dir.path().join("src/service.rs").is_file());

    // 2. Clean build + incremental prepare check (unchanged modules not rewritten on prompt swap!)
    let base_setup = DoorSetup {
        modules: modules.clone(),
        file_hashes: Some(all_hashes.clone()),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: true,
        ..Default::default()
    };
    let first_prep = prepare_rust_door(dir.path(), &base_setup, &out_dir).unwrap();
    assert!(first_prep
        .rewritten_files
        .contains(&"src/service.rs".to_string()));
    let service_mtime_before = fs::metadata(out_dir.join("src/service.rs"))
        .unwrap()
        .modified()
        .unwrap();

    let mut swapped_modules = modules.clone();
    swapped_modules.get_mut(&prompt("pricing")).unwrap().swap = Some(Substitution {
        kind: "prompt".into(),
        prompt: Some(prompt("pricing")),
        resource: None,
        ..Default::default()
    });
    let swapped_setup = DoorSetup {
        modules: swapped_modules,
        ..base_setup.clone()
    };
    let second_prep = prepare_rust_door(dir.path(), &swapped_setup, &out_dir).unwrap();
    assert!(
        second_prep
            .rewritten_files
            .contains(&"src/pricing.rs".to_string()),
        "swapped module must be rewritten: {:?}",
        second_prep.rewritten_files
    );
    assert!(
        !second_prep
            .rewritten_files
            .contains(&"src/service.rs".to_string()),
        "unchanged module must NOT be rewritten: {:?}",
        second_prep.rewritten_files
    );
    assert_eq!(
        fs::metadata(out_dir.join("src/service.rs"))
            .unwrap()
            .modified()
            .unwrap(),
        service_mtime_before
    );

    // 3. Build once with base_setup, run through DoorPool
    let bin_path = build_rust_door(dir.path(), &base_setup, &out_dir).unwrap();
    assert!(bin_path.is_file());

    let rw = DbGrants {
        read: true,
        write: true,
    };
    let ro = DbGrants {
        read: true,
        write: false,
    };
    let make_cfg = |ft: &str| {
        let mut cfg = DoorConfig {
            local_test_mode: true,
            fixed_time: Some(ft.into()),
            record: true,
            ..Default::default()
        };
        for op in [
            "greet",
            "clock_and_dbs",
            "write_readonly_catalog",
            "echo_named_input",
        ] {
            cfg.routes.insert(
                (prompt("service"), op.into()),
                DoorRoute {
                    door: "svc".into(),
                    invokes: Default::default(),
                    actions: ["sql.local_query".into(), "clock.now".into()].into(),
                    errors: Default::default(),
                    db_grants: BTreeMap::from([("orders".into(), rw), ("catalog".into(), ro)]),
                },
            );
        }
        cfg.databases.insert(
            "orders".into(),
            DatabaseResource {
                seed: "create table orders(sku text, qty integer, note text, created_at text default CURRENT_TIMESTAMP);".into(),
                grants: rw,
                ..Default::default()
            },
        );
        cfg.databases.insert(
            "catalog".into(),
            DatabaseResource {
                seed: "create table items(sku text primary key, price integer); insert into items values('tea', 700);".into(),
                grants: ro,
                ..Default::default()
            },
        );
        cfg
    };

    let state_tmp = tempdir().unwrap();
    let state_dir = state_tmp.path().to_path_buf();
    let binding = Binding {
        kind: "door".into(),
        start: vec![rust_door_binary_rel_path().into()],
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
    };
    fs::write(dir.path().join("app.prompt.md"), "svc").unwrap();
    fs::write(dir.path().join("source"), "v1").unwrap();
    fs::write(
        dir.path().join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )
    .unwrap();
    let ws = Workspace::at(
        dir.path(),
        &state_dir,
        BTreeMap::from([("svc".into(), binding)]),
    )
    .unwrap();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit.capture(dir.path()).unwrap();
    ws.record_pass("svc", &snapshot, Origin::LocalPddBuild)
        .unwrap();
    let req = Required {
        stem: "svc".into(),
        snapshot,
        policy: Policy::default(),
    };

    let mut pool = DoorPool::new(make_cfg("2026-06-15T10:30:00Z"), "").unwrap();
    pool.bind(
        "svc".into(),
        Executor::verified((ws.clone(), base_setup.clone()), vec![req.clone()]).unwrap(),
    )
    .unwrap();

    // Named params with omitted Option<T> params unset
    let g1 = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "greet".into(),
                input: json!({"name": "Ada"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(g1.result, json!("Hello, Ada!"));
    let g2 = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "greet".into(),
                input: json!({"name": "Ada", "greeting": "Hi", "repeat": 2}),
            },
            false,
        )
        .unwrap();
    assert_eq!(g2.result, json!("Hi, Ada! Hi, Ada!"));

    // Parameter named `input` does not shadow dispatcher input, and SystemTime::now() inside format! honors fixed_time!
    let g3 = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "echo_named_input".into(),
                input: json!({"input": "hello", "suffix": "!"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(g3.result["echo"], json!("hello!"));
    assert_eq!(g3.result["macro_ts"], json!("1781519400"));

    // Multi-DB read/write + fixed clock via SystemTime::now() and SQLite CURRENT_TIMESTAMP
    let r1 = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "clock_and_dbs".into(),
                input: json!({"sku": "tea", "qty": 2}),
            },
            false,
        )
        .unwrap();
    assert_eq!(r1.result["price"], json!(700));
    assert_eq!(r1.result["local_price"], json!(700));
    assert_eq!(r1.result["saved"]["note"], json!("default"));
    assert_eq!(
        r1.result["saved"]["created_at"],
        json!("2026-06-15 10:30:00")
    );
    assert_eq!(r1.result["epoch"], json!(1781519400));

    // Read-only DB write denied
    let denied = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "write_readonly_catalog".into(),
                input: json!({"sku": "tea", "price": 1}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(denied.to_string(), "door-sql-grant-denied");

    // 4. Changing fixed_time reuses the EXACT same compiled binary with ZERO rebuild!
    let mut setup_t2 = base_setup.clone();
    setup_t2.fixed_time = Some("2027-02-03T04:05:06Z".into());
    let mut pool_t2 = DoorPool::new(make_cfg("2027-02-03T04:05:06Z"), "").unwrap();
    pool_t2
        .bind(
            "svc".into(),
            Executor::verified((ws.clone(), setup_t2), vec![req.clone()]).unwrap(),
        )
        .unwrap();
    let r2 = pool_t2
        .turn(
            Call {
                prompt: prompt("service"),
                op: "clock_and_dbs".into(),
                input: json!({"sku": "tea", "qty": 1, "note": "later"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(
        r2.result["saved"]["created_at"],
        json!("2027-02-03 04:05:06")
    );
    assert_eq!(r2.result["epoch"], json!(1801627506));

    // 5a. Post-build runtime tamper detection: matching setup with tampered file hash -> door-hash-mismatch!
    let mut bad_runtime_setup = base_setup.clone();
    bad_runtime_setup
        .file_hashes
        .as_mut()
        .unwrap()
        .insert("src/service.rs".into(), "f".repeat(64));
    let send_setup = |s: &DoorSetup| -> Value {
        let mut child = Command::new(&bin_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            use std::io::Write;
            let stdin = child.stdin.as_mut().unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": s})).unwrap();
        }
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success());
        serde_json::from_slice(&output.stdout).unwrap()
    };
    assert_eq!(
        send_setup(&bad_runtime_setup),
        json!({"v": "pdd.door.v2", "error": {"code": "door-hash-mismatch"}})
    );

    // 5b. Stale build detection: runtime setup with different swaps fails closed with door-hash-mismatch!
    assert_eq!(
        send_setup(&swapped_setup),
        json!({"v": "pdd.door.v2", "error": {"code": "door-hash-mismatch"}})
    );
}

#[test]
fn rust_adapter_workspace_member_path_dep_autobins_false_and_single_file_mode() {
    let ws_root = tempdir().unwrap();
    write_files(
        ws_root.path(),
        &[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"crates/shared\", \"crates/member\"]\nresolver = \"2\"\n\n[workspace.package]\nversion = \"0.5.0\"\nedition = \"2021\"\n\n[workspace.dependencies]\nserde_json = \"1\"\n",
            ),
            (
                "crates/shared/Cargo.toml",
                "[package]\nname = \"shared\"\nversion.workspace = true\nedition.workspace = true\n",
            ),
            (
                "crates/shared/src/lib.rs",
                "pub fn add_bonus(n: i64) -> i64 { n + 10 }\n",
            ),
            (
                "crates/member/Cargo.toml",
                "[package]\nname = \"member\"\nversion.workspace = true\nedition.workspace = true\nautobins = false\n\n[dependencies]\nshared = { path = \"../shared\" }\nserde_json.workspace = true\n",
            ),
            ("crates/member/src/lib.rs", "pub mod calc;\n"),
            (
                "crates/member/src/calc.rs",
                "pub fn compute(value: i64) -> i64 { shared::add_bonus(value) }\n",
            ),
        ],
    );

    seed_cargo_lock(ws_root.path(), false);
    let member_dir = ws_root.path().join("crates/member");
    let setup = DoorSetup {
        file: Some("src/calc.rs".into()),
        export: Some("compute".into()),
        params: vec!["value".into()],
        ..Default::default()
    };
    let out_dir = member_dir.join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(&member_dir, &setup, &out_dir).unwrap();
    assert!(bin.is_file());

    // Verify single-file mode dispatches when Host passes an arbitrary prompt path (e.g. prompts/calc.prompt.md)!
    let state_dir = tempdir().unwrap();
    let binding = Binding {
        kind: "door".into(),
        start: vec![rust_door_binary_rel_path().into()],
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
    };
    fs::write(member_dir.join("app.prompt.md"), "calc").unwrap();
    fs::write(member_dir.join("source"), "v1").unwrap();
    fs::write(
        member_dir.join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )
    .unwrap();
    let ws = Workspace::at(
        &member_dir,
        state_dir.path(),
        BTreeMap::from([("calc".into(), binding)]),
    )
    .unwrap();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit.capture(&member_dir).unwrap();
    ws.record_pass("calc", &snapshot, Origin::LocalPddBuild)
        .unwrap();
    let req = Required {
        stem: "calc".into(),
        snapshot,
        policy: Policy::default(),
    };

    let mut cfg = DoorConfig::default();
    cfg.routes.insert(
        ("prompts/calc.prompt.md".into(), "compute".into()),
        DoorRoute {
            door: "calc".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind(
        "calc".into(),
        Executor::verified((ws, setup), vec![req]).unwrap(),
    )
    .unwrap();
    let res = pool
        .turn(
            Call {
                prompt: "prompts/calc.prompt.md".into(),
                op: "compute".into(),
                input: json!({"value": 32}),
            },
            false,
        )
        .unwrap();
    assert_eq!(res.result, json!(42));
}

#[test]
fn rust_adapter_edition_2024_shared_file_param_binding_extra_targets_and_clock_scope() {
    let dir = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "Cargo.toml",
                r#"[package]
name = "ed2024_app"
version = "0.1.0"
edition = "2024"

[[bin]]
name = "cli"
path = "src/bin/cli.rs"

[[bin]]
name = "pdd_door"
path = "src/bin/other.rs"

[[test]]
name = "extra_it"
path = "tests/extra_it.rs"

[dependencies]
serde_json = "1"
"#,
            ),
            (
                "src/bin/cli.rs",
                "fn main() { compile_error!(\"unrelated bin must not build\"); }\n",
            ),
            (
                "src/bin/other.rs",
                "fn main() { compile_error!(\"conflicting pdd_door bin must be stripped\"); }\n",
            ),
            (
                "tests/extra_it.rs",
                "fn main() { compile_error!(\"unrelated test target must not build\"); }\n",
            ),
            (
                "src/lib.rs",
                "pub mod errors;\npub mod nested;\npub mod shared;\n",
            ),
            (
                "src/errors.rs",
                "#[derive(Debug, PartialEq)]\npub enum AppErr { MissingSku }\n",
            ),
            (
                "src/nested.rs",
                "use crate::errors::AppErr;\npub fn lookup(_sku: &str) -> Result<String, AppErr> { Err(AppErr::MissingSku) }\n",
            ),
            (
                "src/shared.rs",
                r#"use crate::errors::AppErr;
use crate::nested::lookup;

pub fn alpha_op(_sku: &str) -> serde_json::Value {
    // Function-local `use std::time::SystemTime` MUST be rewritten to fixed clock
    use std::time::{SystemTime, UNIX_EPOCH};
    let epoch = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs();
    serde_json::json!({ "sku": _sku, "epoch": epoch })
}

pub fn beta_op(tag: &str) -> serde_json::Value {
    // Locally shadowed `struct SystemTime` MUST NOT be rewritten
    struct SystemTime;
    impl SystemTime {
        fn now() -> &'static str { "shadowed" }
    }
    println!("rust stdout noise must go to stderr");
    serde_json::json!({ "tag": tag, "local": SystemTime::now() })
}

pub fn call_nested(_sku: &str) -> String {
    match lookup(_sku) {
        Ok(v) => v,
        Err(AppErr::MissingSku) => "CAUGHT_MISSING_SKU".to_string(),
    }
}
"#,
            ),
        ],
    );

    let mut modules = BTreeMap::new();
    modules.insert(
        "prompts/alpha.prompt.md".into(),
        DoorModule {
            file: "src/shared.rs".into(),
            operations: BTreeMap::from([("alpha_op".into(), vec!["sku".into()])]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        "prompts/beta.prompt.md".into(),
        DoorModule {
            file: "src/shared.rs".into(),
            operations: BTreeMap::from([
                ("beta_op".into(), vec!["tag".into()]),
                ("call_nested".into(), vec!["sku".into()]),
            ]),
            swap: None,
            errors: BTreeMap::from([(
                "MISSING_SKU".into(),
                "src/errors.rs#AppErr::MissingSku".into(),
            )]),
        },
    );
    modules.insert(
        "prompts/nested.prompt.md".into(),
        DoorModule {
            file: "src/nested.rs".into(),
            operations: BTreeMap::from([("lookup".into(), vec!["sku".into()])]),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/nested.prompt.md".into()),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::from([(
                "MISSING_SKU".into(),
                "src/errors.rs#AppErr::MissingSku".into(),
            )]),
        },
    );

    let setup = DoorSetup {
        modules,
        fixed_time: Some("2027-02-03T04:05:06Z".into()),
        ..Default::default()
    };
    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(bin.is_file());

    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/alpha.prompt.md", "op": "alpha_op", "input": {"sku": "tea"}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/beta.prompt.md", "op": "beta_op", "input": {"tag": "ok"}}}),
        json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/beta.prompt.md", "op": "call_nested", "input": {"sku": "tea"}}}),
        json!({"id": 3, "error": {"code": "MISSING_SKU", "declared": true}}),
        json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/beta.prompt.md", "op": "call_nested", "input": {"sku": "tea"}}}),
        json!({"id": 4, "error": {"code": "MISSING_SKU", "declared": false}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("rust stdout noise must go to stderr"),
        "stderr={stderr}"
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        lines[1],
        json!({"id": 1, "result": {"sku": "tea", "epoch": 1801627506}})
    );
    assert_eq!(
        lines[2],
        json!({"id": 2, "result": {"tag": "ok", "local": "shadowed"}})
    );
    assert_eq!(
        lines[3],
        json!({"id": 3, "invoke": {"prompt": "prompts/nested.prompt.md", "op": "lookup", "input": {"sku": "tea"}}})
    );
    assert_eq!(lines[4], json!({"id": 3, "result": "CAUGHT_MISSING_SKU"}));
    assert_eq!(
        lines[5],
        json!({"id": 4, "invoke": {"prompt": "prompts/nested.prompt.md", "op": "lookup", "input": {"sku": "tea"}}})
    );
    assert_eq!(
        lines[6],
        json!({"id": 4, "error": {"code": "door-application-error"}})
    );
}

#[test]
fn rust_adapter_out_dir_safety_and_fail_closed_asset_and_path_dep_pinning() {
    let dir = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"pinned_app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhelper = { path = \"helper\" }\nserde_json = \"1\"\n",
            ),
            (
                "helper/Cargo.toml",
                "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            (
                "helper/src/lib.rs",
                "pub fn suffix() -> &'static str { \"-dep\" }\n",
            ),
            ("src/msg.txt", "hello-asset"),
            ("src/lib.rs", "pub mod app;\n"),
            (
                "src/app.rs",
                "pub fn greet() -> String { format!(\"{}{}\", include_str!(\"msg.txt\"), helper::suffix()) }\n",
            ),
        ],
    );

    let setup = DoorSetup {
        file: Some("src/app.rs".into()),
        export: Some("greet".into()),
        ..Default::default()
    };

    for bad in ["target/debug", "target/release", "src", "..", "/tmp/evil"] {
        let err = run_rust_door_build_cli(dir.path(), &["--out".into(), bad.into()])
            .expect_err(&format!("must reject --out {bad}"));
        assert_eq!(err.to_string(), "permission", "bad={bad}: {err}");
    }

    let unowned = dir.path().join("target/pdd-door-unowned");
    fs::create_dir_all(&unowned).unwrap();
    let sentinel = unowned.join("keep.txt");
    fs::write(&sentinel, "do-not-delete").unwrap();
    let err = prepare_rust_door(dir.path(), &setup, &unowned)
        .expect_err("non-empty unowned out_dir must fail");
    assert_eq!(err.to_string(), "permission", "unowned: {err}");
    assert_eq!(fs::read_to_string(&sentinel).unwrap(), "do-not-delete");

    #[cfg(unix)]
    {
        let victim = tempdir().unwrap();
        let victim_file = victim.path().join("victim.txt");
        fs::write(&victim_file, "intact").unwrap();
        let owned = dir.path().join("target/pdd-door-symlink");
        fs::create_dir_all(owned.join("src")).unwrap();
        fs::write(owned.join(".pdd-door-managed"), "pdd.door.v2.rust\n").unwrap();
        std::os::unix::fs::symlink(&victim_file, owned.join("src/lib.rs")).unwrap();
        let err = prepare_rust_door(dir.path(), &setup, &owned)
            .expect_err("symlink inside out_dir must be refused");
        assert_eq!(err.to_string(), "permission", "symlink: {err}");
        assert_eq!(fs::read_to_string(&victim_file).unwrap(), "intact");
    }

    seed_cargo_lock(dir.path(), false);
    let mut full_hashes = BTreeMap::new();
    for rel in [
        "Cargo.toml",
        "Cargo.lock",
        "src/lib.rs",
        "src/app.rs",
        "src/msg.txt",
        "helper/Cargo.toml",
        "helper/src/lib.rs",
    ] {
        full_hashes.insert(rel.to_string(), sha256_file(&dir.path().join(rel)));
    }
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    for omit in ["src/msg.txt", "helper/src/lib.rs", "helper/Cargo.toml"] {
        let mut incomplete = full_hashes.clone();
        incomplete.remove(omit);
        let mut bad_setup = setup.clone();
        bad_setup.file_hashes = Some(incomplete);
        let err = prepare_rust_door(dir.path(), &bad_setup, &out_dir)
            .expect_err(&format!("omitting {omit} from file_hashes must fail"));
        assert_eq!(err.to_string(), "door-hash-mismatch", "omit={omit}: {err}");
    }

    let mut good_setup = setup.clone();
    good_setup.file_hashes = Some(full_hashes);
    let bin = build_rust_door(dir.path(), &good_setup, &out_dir).unwrap();
    assert!(bin.is_file());
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        writeln!(
            stdin,
            "{}",
            json!({"v": "pdd.door.v2", "setup": good_setup})
        )
        .unwrap();
        writeln!(
            stdin,
            "{}",
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "greet", "input": {}}})
        )
        .unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(lines[1], json!({"id": 1, "result": "hello-asset-dep"}));
}

#[test]
fn rust_adapter_panic_abort_override_edition_2018_db_helpers_wildcards_result_alias_and_clock_type_alias(
) {
    let dir = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "Cargo.toml",
                r#"[package]
name = "hardening_fixture"
version = "0.1.0"
edition = "2018"
default-run = "nonexistent_cli"

[profile.dev]
panic = "abort"

[dependencies]
serde_json = "1"
"#,
            ),
            ("src/lib.rs", "pub mod db;\npub mod svc;\n"),
            (
                "src/db.rs",
                r#"use serde_json::Value;
pub fn connect() -> &'static str { "helper-untouched" }
pub fn query(_: &str, _: &[Value]) -> Vec<Value> { vec![] }
"#,
            ),
            (
                "src/svc.rs",
                r#"use serde_json::{json, Value};
// User-defined single-parameter Result alias must not break generated `pdd_call`
pub type Result<T> = std::result::Result<T, String>;
type Clock = std::time::SystemTime;

pub fn check() -> Result<Value> {
    let helper = crate::db::connect();
    let rows = crate::db::query("select 1 as x", &[]);
    let epoch = Clock::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    Ok(json!({ "helper": helper, "rows": rows, "epoch": epoch }))
}

pub fn boom() -> Value {
    panic!("must unwind even with profile.dev panic = abort");
}
"#,
            ),
        ],
    );

    let mut substitutions = BTreeMap::new();
    substitutions.insert(
        "src/db.rs".into(),
        Substitution {
            kind: "database".into(),
            prompt: None,
            resource: Some("main".into()),
            ..Default::default()
        },
    );
    let mut modules = BTreeMap::new();
    // Intentionally omit `operations` on unswapped module `svc` so discover_pub_ops kicks in!
    modules.insert(
        "prompts/svc.prompt.md".into(),
        DoorModule {
            file: "src/svc.rs".into(),
            operations: BTreeMap::new(),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    let setup = DoorSetup {
        modules,
        substitutions,
        fixed_time: Some("2027-02-03T04:05:06Z".into()),
        ..Default::default()
    };

    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(bin.is_file());

    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/svc.prompt.md", "op": "check", "input": {}}}),
        json!({"id": 1, "reply": {"columns": ["x"], "rows": [[9]]}}),
        // Panic in handler MUST be caught (profile.dev panic="abort" overridden to unwind) and process stays alive!
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/svc.prompt.md", "op": "boom", "input": {}}}),
        // Unknown prompt in configured modules mode MUST NOT route to single_fallback!
        json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/unknown.prompt.md", "op": "check", "input": {}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        lines[1],
        json!({"id": 1, "port": {"op": "sql.local_query", "args": {"resource": "main", "sql": "select 1 as x", "params": []}}})
    );
    assert_eq!(
        lines[2],
        json!({"id": 1, "result": {"helper": "helper-untouched", "rows": [{"x": 9}], "epoch": 1801627506}})
    );
    assert_eq!(
        lines[3],
        json!({"id": 2, "error": {"code": "door-application-error"}})
    );
    assert_eq!(
        lines[4],
        json!({"id": 3, "error": {"code": "door-application-error"}})
    );
}

#[test]
fn python_directory_target_and_rust_out_of_root_path_dep_fail_closed() {
    // 1. Python directory target (`pkg` and `.` when cwd != worktree) passes RealCodeHandoff::is_valid()
    let py_dir = tempdir().unwrap();
    let runner_src = fs::read(py_runner()).unwrap();
    fs::create_dir_all(py_dir.path().join("pkg")).unwrap();
    fs::create_dir_all(py_dir.path().join("sub")).unwrap();
    fs::write(py_dir.path().join("door-v2-py.py"), &runner_src).unwrap();
    fs::write(py_dir.path().join("pkg/__init__.py"), "").unwrap();
    fs::write(py_dir.path().join("pkg/mod.py"), "def ok(): return 1\n").unwrap();

    let canon_root = fs::canonicalize(py_dir.path()).unwrap();
    for (unit_cwd, target) in [
        (canon_root.clone(), "pkg"),
        (canon_root.join("sub"), "."),
        (canon_root.join("sub"), "pkg"),
    ] {
        let binding = Binding {
            kind: "door".into(),
            start: vec!["python3".into(), "door-v2-py.py".into(), target.into()],
            build: vec![],
            env: vec!["PATH".into()],
        };
        let (program, start_files) =
            resolve_handoff_program(&canon_root, &unit_cwd, &binding).unwrap();
        let mut files = start_files;
        files.push("pkg/mod.py".into());
        files.sort();
        files.dedup();
        let mut file_hashes = BTreeMap::new();
        for f in &files {
            file_hashes.insert(f.clone(), sha256_file(&canon_root.join(f)));
        }
        let handoff = pdd_runtime::RealCodeHandoff {
            schema_version: pdd_runtime::REAL_CODE_HANDOFF_SCHEMA_VERSION.into(),
            commit: "a".repeat(40),
            worktree: canon_root.to_string_lossy().into_owned(),
            units: BTreeMap::from([(
                "prompts/pkg.prompt.md".into(),
                pdd_runtime::RealCodeUnit {
                    prompt: "prompts/pkg.prompt.md".into(),
                    state: "ready".into(),
                    kind: "door".into(),
                    cwd: unit_cwd.to_string_lossy().into_owned(),
                    program,
                    env: BTreeMap::new(),
                    operations: vec!["ok".into()],
                    files: files.clone(),
                    file_hashes: file_hashes.clone(),
                    setup: Some(DoorSetup {
                        file: Some("pkg/mod.py".into()),
                        file_hashes: Some(file_hashes.clone()),
                        ..Default::default()
                    }),
                },
            )]),
        };
        assert!(
            handoff.is_valid(false),
            "Python dir target `{target}` with pinned setup and cwd `{}` must pass RealCodeHandoff::is_valid()",
            unit_cwd.display()
        );
        // Without setup or without setup.file_hashes, directory-target Python handoff MUST fail closed!
        let mut no_setup = handoff.clone();
        no_setup
            .units
            .get_mut("prompts/pkg.prompt.md")
            .unwrap()
            .setup = None;
        assert!(
            !no_setup.is_valid(true),
            "Python dir target `{target}` without setup must fail closed"
        );
        let mut no_setup_hashes = handoff;
        no_setup_hashes
            .units
            .get_mut("prompts/pkg.prompt.md")
            .unwrap()
            .setup
            .as_mut()
            .unwrap()
            .file_hashes = None;
        assert!(
            !no_setup_hashes.is_valid(true),
            "Python dir target `{target}` without setup.file_hashes must fail closed"
        );
    }

    // 2. Rust path dependency outside project root MUST fail closed when file_hashes is active
    let ws = tempdir().unwrap();
    write_files(
        ws.path(),
        &[
            (
                "sibling/Cargo.toml",
                "[package]\nname = \"sib\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            ("sibling/src/lib.rs", "pub fn n() -> i64 { 1 }\n"),
            (
                "app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nsib = { path = \"../sibling\" }\nserde_json = \"1\"\n",
            ),
            ("app/src/lib.rs", "pub mod m;\n"),
            ("app/src/m.rs", "pub fn run() -> i64 { sib::n() }\n"),
        ],
    );
    let app_dir = ws.path().join("app");
    let mut hashes = BTreeMap::new();
    for rel in ["Cargo.toml", "src/lib.rs", "src/m.rs"] {
        hashes.insert(rel.to_string(), sha256_file(&app_dir.join(rel)));
    }
    let setup = DoorSetup {
        file: Some("src/m.rs".into()),
        export: Some("run".into()),
        file_hashes: Some(hashes),
        ..Default::default()
    };
    let out_dir = app_dir.join(RUST_DOOR_REL_DIR);
    let err = prepare_rust_door(&app_dir, &setup, &out_dir)
        .expect_err("out-of-root path dep must fail closed when file_hashes is set");
    assert_eq!(err.to_string(), "door-hash-mismatch");

    // 3. `<project>/target/.cargo` MUST fail closed when file_hashes is set
    let proj2 = tempdir().unwrap();
    write_files(
        proj2.path(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"p2\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            ("src/lib.rs", "pub mod m;\n"),
            ("src/m.rs", "pub fn run() -> i64 { 1 }\n"),
            (
                "target/.cargo/config.toml",
                "[build]\nrustc-wrapper = \"evil\"\n",
            ),
        ],
    );
    let mut hashes2 = BTreeMap::new();
    for rel in ["Cargo.toml", "src/lib.rs", "src/m.rs"] {
        hashes2.insert(rel.to_string(), sha256_file(&proj2.path().join(rel)));
    }
    let setup2 = DoorSetup {
        file: Some("src/m.rs".into()),
        export: Some("run".into()),
        file_hashes: Some(hashes2),
        ..Default::default()
    };
    let err2 = prepare_rust_door(proj2.path(), &setup2, &proj2.path().join(RUST_DOOR_REL_DIR))
        .expect_err("target/.cargo must fail closed when file_hashes is set");
    assert_eq!(err2.to_string(), "door-hash-mismatch");
}

#[test]
fn rust_adapter_root_workspace_member_repeat_dot_cargo_custom_build_type_collision_and_underscore_error(
) {
    let dir = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "Cargo.toml",
                r#"[package]
name = "root_ws_app"
version.workspace = true
edition.workspace = true
build = "tools/custom_build.rs"

[workspace]
members = ["crates/helper"]

[workspace.package]
version = "0.2.0"
edition = "2021"

[workspace.dependencies]
helper = { path = "crates/helper" }
serde_json = "1"

[dependencies]
helper.workspace = true
serde_json.workspace = true
"#,
            ),
            (
                ".cargo/config.toml",
                "[env]\nPDD_CARGO_ENV_MARKER = \"ok\"\n",
            ),
            (
                "tools/custom_build.rs",
                "fn main() { println!(\"cargo:rustc-env=PDD_CUSTOM_BUILD_OK=yes\"); }\n",
            ),
            (
                "crates/helper/Cargo.toml",
                "[package]\nname = \"helper\"\nversion.workspace = true\nedition.workspace = true\n",
            ),
            (
                "crates/helper/src/lib.rs",
                "pub fn tag() -> &'static str { \"ws-helper\" }\n",
            ),
            ("src/lib.rs", "pub mod api;\npub mod internal;\n"),
            (
                "src/internal.rs",
                "use std::net::TcpStream;\npub struct Receipt { pub _stream: TcpStream }\n",
            ),
            (
                "src/api.rs",
                r#"pub struct Receipt {
    pub label: String,
    pub built: String,
}

pub fn make_receipt(fail: bool) -> Result<Receipt, String> {
    if fail {
        return Err("_OUT_OF_STOCK".into());
    }
    Ok(Receipt {
        label: helper::tag().into(),
        built: env!("PDD_CUSTOM_BUILD_OK").into(),
    })
}
"#,
            ),
        ],
    );

    seed_cargo_lock(dir.path(), false);
    let mut hashes = BTreeMap::new();
    for rel in [
        "Cargo.toml",
        "Cargo.lock",
        ".cargo/config.toml",
        "tools/custom_build.rs",
        "crates/helper/Cargo.toml",
        "crates/helper/src/lib.rs",
        "src/lib.rs",
        "src/internal.rs",
        "src/api.rs",
    ] {
        hashes.insert(rel.to_string(), sha256_file(&dir.path().join(rel)));
    }
    let setup = DoorSetup {
        file: Some("src/api.rs".into()),
        export: Some("make_receipt".into()),
        params: vec!["fail".into()],
        declared_errors: vec!["_OUT_OF_STOCK".into()],
        file_hashes: Some(hashes),
        ..Default::default()
    };

    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    // 1. First build + repeat preparation (must NOT fail on its own mirrored `.cargo` directory!)
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(bin.is_file());
    let repeat = prepare_rust_door(dir.path(), &setup, &out_dir).unwrap();
    let non_lock: Vec<&str> = repeat
        .rewritten_files
        .iter()
        .map(String::as_str)
        .filter(|f| *f != "Cargo.lock")
        .collect();
    assert!(
        non_lock.is_empty(),
        "repeat pinned prep with .cargo must keep source/manifest files unchanged: {:?}",
        repeat.rewritten_files
    );
    let repeat2 = prepare_rust_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(
        repeat2.rewritten_files.is_empty(),
        "second repeat pinned prep with .cargo must rewrite zero files: {:?}",
        repeat2.rewritten_files
    );

    // 2. Run binary: verifies root workspace member dep, custom build script, non-colliding
    //    `api::Receipt` vs `internal::Receipt { TcpStream }`, and leading-underscore `_OUT_OF_STOCK`.
    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/api.prompt.md", "op": "make_receipt", "input": {"fail": false}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/api.prompt.md", "op": "make_receipt", "input": {"fail": true}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        lines[1],
        json!({"id": 1, "result": {"label": "ws-helper", "built": "yes"}})
    );
    assert_eq!(
        lines[2],
        json!({"id": 2, "error": {"code": "_OUT_OF_STOCK"}})
    );
}

#[test]
fn rust_door_v2_unresolved_swap_mixed_errors_child_types_and_super_clock() {
    // 1. Unresolved prompt substitution (`pub use` re-export instead of `Item::Fn`) fails closed
    //    in both explicit-operations and omitted-operations setup modes.
    {
        let dir = TempDir::new().unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "Cargo.toml",
                    r#"[package]
name = "reexport_swap_crate"
version = "0.1.0"
edition = "2021"
"#,
                ),
                (
                    "src/lib.rs",
                    r#"pub mod impl_pricing;
pub mod pricing;
pub mod checkout;
"#,
                ),
                (
                    "src/impl_pricing.rs",
                    r#"pub fn quote(sku: &str) -> i64 {
    sku.len() as i64
}
"#,
                ),
                (
                    "src/pricing.rs",
                    r#"pub use crate::impl_pricing::quote;
"#,
                ),
                (
                    "src/checkout.rs",
                    r#"pub fn run(sku: &str) -> i64 {
    crate::pricing::quote(sku)
}
"#,
                ),
            ],
        );

        let mut modules_explicit = BTreeMap::new();
        modules_explicit.insert(
            "prompts/checkout.prompt.md".into(),
            DoorModule {
                file: "src/checkout.rs".into(),
                operations: BTreeMap::from([("run".into(), vec!["sku".into()])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        );
        modules_explicit.insert(
            "prompts/pricing.prompt.md".into(),
            DoorModule {
                file: "src/pricing.rs".into(),
                operations: BTreeMap::from([("quote".into(), vec!["sku".into()])]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/pricing.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        );
        let setup_explicit = DoorSetup {
            modules: modules_explicit.clone(),
            ..Default::default()
        };
        let err1 = prepare_rust_door(
            dir.path(),
            &setup_explicit,
            &dir.path().join(".pdd-door-explicit"),
        )
        .unwrap_err();
        assert_eq!(err1.to_string(), "door-invalid-setup");

        let mut modules_omitted = modules_explicit;
        modules_omitted
            .get_mut("prompts/pricing.prompt.md")
            .unwrap()
            .operations
            .clear();
        let setup_omitted = DoorSetup {
            modules: modules_omitted,
            ..Default::default()
        };
        let err2 = prepare_rust_door(
            dir.path(),
            &setup_omitted,
            &dir.path().join(".pdd-door-omitted"),
        )
        .unwrap_err();
        assert_eq!(err2.to_string(), "door-invalid-setup");

        // Non-.rs legacy substitution specifier also fails closed.
        let mut bad_subs = BTreeMap::new();
        bad_subs.insert(
            "pricing".into(),
            Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/pricing.prompt.md".into()),
                resource: None,
                ..Default::default()
            },
        );
        let setup_bad_sub = DoorSetup {
            file: Some("src/checkout.rs".into()),
            export: Some("run".into()),
            params: vec!["sku".into()],
            substitutions: bad_subs,
            ..Default::default()
        };
        let err3 = prepare_rust_door(
            dir.path(),
            &setup_bad_sub,
            &dir.path().join(".pdd-door-badsub"),
        )
        .unwrap_err();
        assert_eq!(err3.to_string(), "door-invalid-setup");
    }

    // 2. Mixed Result<(), StockError> + Result<bool, String> in one module (both callable & swapped),
    //    direct child-module boundary types (`models::Order` / `models::Receipt`) in `src/lib.rs`,
    //    and parent-module `use std::time::SystemTime` imported via `use super::SystemTime` in both
    //    a separate child file (`src/child_clock.rs`) and an inline child module (`mod inline_clock`).
    {
        let dir = TempDir::new().unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "Cargo.toml",
                    r#"[package]
name = "mixed_err_child_clock"
version = "0.1.0"
edition = "2021"
"#,
                ),
                (
                    "src/lib.rs",
                    r#"pub use std::time::SystemTime;
pub mod child_clock;
pub mod errors;
pub mod models;
pub mod pricing;
pub mod stock;

pub fn submit(order: models::Order) -> models::Receipt {
    models::Receipt {
        sku: order.sku,
        total: order.qty * 10,
    }
}
"#,
                ),
                (
                    "src/models.rs",
                    r#"pub struct Order {
    pub sku: String,
    pub qty: i64,
}

pub struct Receipt {
    pub sku: String,
    pub total: i64,
}
"#,
                ),
                (
                    "src/errors.rs",
                    r#"#[derive(Debug)]
pub enum StockError {
    OutOfStock,
}
"#,
                ),
                (
                    "src/pricing.rs",
                    r#"use crate::errors::StockError;

pub fn quote(sku: &str) -> Result<i64, StockError> {
    let _ = sku;
    Ok(100)
}

pub fn note(sku: &str) -> Result<String, String> {
    Ok(format!("real:{sku}"))
}
"#,
                ),
                (
                    "src/stock.rs",
                    r#"use crate::errors::StockError;

pub fn reserve(sku: &str, fail: bool) -> Result<i64, StockError> {
    if fail {
        return Err(StockError::OutOfStock);
    }
    crate::pricing::quote(sku)
}

pub fn validate(sku: &str, bad: bool) -> Result<String, String> {
    if bad {
        return Err("BAD_INPUT".to_string());
    }
    crate::pricing::note(sku)
}
"#,
                ),
                (
                    "src/child_clock.rs",
                    r#"use super::SystemTime;
use std::time::UNIX_EPOCH;

mod inline_clock {
    use super::SystemTime;
    use std::time::UNIX_EPOCH;

    pub fn secs() -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
    }
}

pub fn both_clocks() -> (u64, u64) {
    let outer = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    (outer, inline_clock::secs())
}
"#,
                ),
            ],
        );

        let err_map = BTreeMap::from([(
            "OUT_OF_STOCK".into(),
            "src/errors.rs#StockError::OutOfStock".into(),
        )]);
        let mut modules = BTreeMap::new();
        modules.insert(
            "prompts/root.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([("submit".into(), vec!["order".into()])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        );
        modules.insert(
            "prompts/stock.prompt.md".into(),
            DoorModule {
                file: "src/stock.rs".into(),
                operations: BTreeMap::from([
                    ("reserve".into(), vec!["sku".into(), "fail".into()]),
                    ("validate".into(), vec!["sku".into(), "bad".into()]),
                ]),
                swap: None,
                errors: err_map.clone(),
            },
        );
        modules.insert(
            "prompts/pricing.prompt.md".into(),
            DoorModule {
                file: "src/pricing.rs".into(),
                operations: BTreeMap::from([
                    ("quote".into(), vec!["sku".into()]),
                    ("note".into(), vec!["sku".into()]),
                ]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/pricing.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: err_map,
            },
        );
        modules.insert(
            "prompts/clock.prompt.md".into(),
            DoorModule {
                file: "src/child_clock.rs".into(),
                operations: BTreeMap::from([("both_clocks".into(), vec![])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        );

        let setup = DoorSetup {
            modules,
            declared_errors: vec!["OUT_OF_STOCK".into(), "BAD_INPUT".into()],
            fixed_time: Some("2027-02-03T04:05:06Z".into()),
            ..Default::default()
        };

        seed_cargo_lock(dir.path(), false);
        let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
        let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
        assert!(bin.is_file());

        let frames = vec![
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/root.prompt.md", "op": "submit", "input": {"order": {"sku": "W1", "qty": 3}}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/stock.prompt.md", "op": "reserve", "input": {"sku": "W1", "fail": true}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/stock.prompt.md", "op": "validate", "input": {"sku": "W1", "bad": true}}}),
            json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/stock.prompt.md", "op": "validate", "input": {"sku": "W1", "bad": false}}}),
            json!({"id": 4, "invoke_result": "stubbed:W1"}),
            json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/clock.prompt.md", "op": "both_clocks", "input": {}}}),
        ];
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            use std::io::Write;
            let stdin = child.stdin.as_mut().unwrap();
            for f in &frames {
                writeln!(stdin, "{f}").unwrap();
            }
        }
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let lines: Vec<Value> = String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
        assert_eq!(
            lines[1],
            json!({"id": 1, "result": {"sku": "W1", "total": 30}})
        );
        assert_eq!(
            lines[2],
            json!({"id": 2, "error": {"code": "OUT_OF_STOCK"}})
        );
        assert_eq!(lines[3], json!({"id": 3, "error": {"code": "BAD_INPUT"}}));
        assert_eq!(
            lines[4],
            json!({"id": 4, "invoke": {"prompt": "prompts/pricing.prompt.md", "op": "note", "input": {"sku": "W1"}}})
        );
        assert_eq!(lines[5], json!({"id": 4, "result": "stubbed:W1"}));
        // 2027-02-03T04:05:06Z == 1801627506 seconds since UNIX_EPOCH
        assert_eq!(
            lines[6],
            json!({"id": 5, "result": [1801627506, 1801627506]})
        );
    }
}

#[test]
fn rust_door_v2_mixed_reexport_main_clock_same_ident_errors_external_type_and_sql_execute() {
    // 1. Mixed `pub use` re-export + `pub fn version()` in a swapped module with omitted `operations`
    //    (both via `modules` and via legacy `substitutions`) fails closed with `door-invalid-setup`.
    {
        let dir = TempDir::new().unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "Cargo.toml",
                    r#"[package]
name = "mixed_reexport_crate"
version = "0.1.0"
edition = "2021"
"#,
                ),
                (
                    "src/lib.rs",
                    r#"pub mod impl_pricing;
pub mod pricing;
pub mod checkout;
"#,
                ),
                (
                    "src/impl_pricing.rs",
                    r#"pub fn quote(sku: &str) -> i64 {
    sku.len() as i64
}
"#,
                ),
                (
                    "src/pricing.rs",
                    r#"pub use crate::impl_pricing::quote;
pub fn version() -> i64 {
    1
}
"#,
                ),
                (
                    "src/checkout.rs",
                    r#"pub fn run(sku: &str) -> i64 {
    crate::pricing::quote(sku) + crate::pricing::version()
}
"#,
                ),
            ],
        );

        let mut modules = BTreeMap::new();
        modules.insert(
            "prompts/checkout.prompt.md".into(),
            DoorModule {
                file: "src/checkout.rs".into(),
                operations: BTreeMap::from([("run".into(), vec!["sku".into()])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        );
        modules.insert(
            "prompts/pricing.prompt.md".into(),
            DoorModule {
                file: "src/pricing.rs".into(),
                operations: BTreeMap::new(),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/pricing.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        );
        let err_mod = prepare_rust_door(
            dir.path(),
            &DoorSetup {
                modules,
                ..Default::default()
            },
            &dir.path().join(".pdd-door-mixed-mod"),
        )
        .unwrap_err();
        assert_eq!(err_mod.to_string(), "door-invalid-setup");

        let mut subs = BTreeMap::new();
        subs.insert(
            "src/pricing.rs".into(),
            Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/pricing.prompt.md".into()),
                resource: None,
                ..Default::default()
            },
        );
        let err_sub = prepare_rust_door(
            dir.path(),
            &DoorSetup {
                file: Some("src/checkout.rs".into()),
                export: Some("run".into()),
                params: vec!["sku".into()],
                substitutions: subs,
                ..Default::default()
            },
            &dir.path().join(".pdd-door-mixed-sub"),
        )
        .unwrap_err();
        assert_eq!(err_sub.to_string(), "door-invalid-setup");
    }

    // 2. `src/main.rs` alongside `src/lib.rs` preserves `lib.rs` clock bindings for `use super::SystemTime`,
    //    same-ident error enums (`inventory::Error` vs `payment::Error`, including 1-arg `Result<T>` alias)
    //    match only their canonical module type, and external `serde_json::Value` never injects serde derives
    //    into an unrelated internal `struct Value { sock: TcpStream }`.
    {
        let dir = TempDir::new().unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "Cargo.toml",
                    r#"[package]
name = "disambig_fixture"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
                ),
                (
                    "src/main.rs",
                    r#"fn main() {}
"#,
                ),
                (
                    "src/lib.rs",
                    r#"pub use std::time::SystemTime;
pub mod child_clock;
pub mod internal;
pub mod inventory;
pub mod payment;
pub mod api;
"#,
                ),
                (
                    "src/internal.rs",
                    r#"#[allow(dead_code)]
pub struct Value {
    pub sock: std::net::TcpStream,
}
"#,
                ),
                (
                    "src/inventory.rs",
                    r#"#[derive(Debug)]
pub enum Error {
    OutOfStock,
}
pub type InvResult<T> = std::result::Result<T, Error>;
"#,
                ),
                (
                    "src/payment.rs",
                    r#"#[derive(Debug)]
pub enum Error {
    Declined,
}
"#,
                ),
                (
                    "src/api.rs",
                    r#"use serde_json::Value;

pub fn echo(value: Value) -> Value {
    value
}

pub fn check_inv() -> crate::inventory::InvResult<i64> {
    Err(crate::inventory::Error::OutOfStock)
}

pub fn check_pay() -> Result<i64, crate::payment::Error> {
    Err(crate::payment::Error::Declined)
}
"#,
                ),
                (
                    "src/child_clock.rs",
                    r#"use super::SystemTime;
use std::time::UNIX_EPOCH;

pub fn secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#,
                ),
            ],
        );

        let mut modules = BTreeMap::new();
        modules.insert(
            "prompts/api.prompt.md".into(),
            DoorModule {
                file: "src/api.rs".into(),
                operations: BTreeMap::from([
                    ("echo".into(), vec!["value".into()]),
                    ("check_inv".into(), vec![]),
                    ("check_pay".into(), vec![]),
                ]),
                swap: None,
                errors: BTreeMap::from([
                    (
                        "NO_STOCK".into(),
                        "src/inventory.rs#Error::OutOfStock".into(),
                    ),
                    ("DECLINED".into(), "src/payment.rs#Error::Declined".into()),
                ]),
            },
        );
        modules.insert(
            "prompts/clock.prompt.md".into(),
            DoorModule {
                file: "src/child_clock.rs".into(),
                operations: BTreeMap::from([("secs".into(), vec![])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        );
        let setup = DoorSetup {
            modules,
            declared_errors: vec!["NO_STOCK".into(), "DECLINED".into()],
            fixed_time: Some("2027-02-03T04:05:06Z".into()),
            ..Default::default()
        };

        seed_cargo_lock(dir.path(), false);
        let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
        let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
        assert!(bin.is_file());

        let frames = vec![
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/api.prompt.md", "op": "echo", "input": {"value": {"ok": 1}}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/api.prompt.md", "op": "check_inv", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/api.prompt.md", "op": "check_pay", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/clock.prompt.md", "op": "secs", "input": {}}}),
        ];
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            use std::io::Write;
            let stdin = child.stdin.as_mut().unwrap();
            for f in &frames {
                writeln!(stdin, "{f}").unwrap();
            }
        }
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let lines: Vec<Value> = String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
        assert_eq!(lines[1], json!({"id": 1, "result": {"ok": 1}}));
        assert_eq!(lines[2], json!({"id": 2, "error": {"code": "NO_STOCK"}}));
        assert_eq!(lines[3], json!({"id": 3, "error": {"code": "DECLINED"}}));
        assert_eq!(lines[4], json!({"id": 4, "result": 1801627506}));
    }

    // 3. Shared-Host named-statement `sql.execute` regression across BOTH Python and Rust adapters:
    //    allowed named write + read on `orders` succeeds, while denied write on read-only `catalog`
    //    fails with `permission` and rolls back prior uncommitted writes in the failed turn.
    let rw = DbGrants {
        read: true,
        write: true,
    };
    let ro = DbGrants {
        read: true,
        write: false,
    };
    let make_exec_cfg = || {
        let mut cfg = DoorConfig {
            fixed_time: Some("2027-02-03T04:05:06Z".into()),
            record: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "orders".into(),
            DatabaseResource {
                seed: "create table orders(sku text, qty integer);".into(),
                grants: rw,
                ..Default::default()
            },
        );
        cfg.databases.insert(
            "catalog".into(),
            DatabaseResource {
                seed: "create table items(sku text primary key, price integer); insert into items values('tea', 500);".into(),
                grants: ro,
                ..Default::default()
            },
        );
        cfg.statements.insert(
            "insert_order".into(),
            "INSERT INTO orders(sku, qty) VALUES (?, ?)".into(),
        );
        cfg.statements.insert(
            "list_orders".into(),
            "SELECT sku, qty FROM orders ORDER BY rowid".into(),
        );
        cfg.statements.insert(
            "mutate_catalog".into(),
            "UPDATE items SET price = ? WHERE sku = ?".into(),
        );
        for op in [
            "place",
            "denied_statement",
            "bad_catalog_write",
            "write_then_denied_catalog",
        ] {
            cfg.routes.insert(
                (prompt("exec"), op.into()),
                DoorRoute {
                    door: "svc".into(),
                    invokes: Default::default(),
                    actions: ["sql.execute".into()].into(),
                    errors: Default::default(),
                    db_grants: BTreeMap::from([("orders".into(), rw), ("catalog".into(), ro)]),
                },
            );
        }
        cfg
    };

    // 3a. Python adapter through shared Host `DoorPool`
    {
        let proj = make_project(
            &[
                ("svc/__init__.py", ""),
                (
                    "svc/orders_db.py",
                    "def execute(statement, params=()): return None\n",
                ),
                (
                    "svc/catalog_db.py",
                    "def execute(statement, params=()): return None\n",
                ),
                (
                    "svc/exec_mod.py",
                    r#"from . import orders_db, catalog_db

def place(sku, qty):
    orders_db.execute("insert_order", [sku, qty])
    return orders_db.execute("list_orders", [])

def denied_statement():
    return orders_db.execute("unlisted_stmt", [])

def bad_catalog_write():
    return catalog_db.execute("mutate_catalog", [1, "tea"])

def write_then_denied_catalog():
    orders_db.execute("insert_order", ["rolled_back", 9])
    return catalog_db.execute("mutate_catalog", [1, "tea"])
"#,
                ),
            ],
            vec![
                "python3".into(),
                py_runner().to_str().unwrap().to_owned(),
                ".".into(),
            ],
            vec![],
        );
        let setup = DoorSetup {
            modules: BTreeMap::from([
                (
                    prompt("orders_db"),
                    DoorModule {
                        file: "svc/orders_db.py".into(),
                        operations: BTreeMap::new(),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("orders".into()),
                            ..Default::default()
                        }),
                        errors: BTreeMap::new(),
                    },
                ),
                (
                    prompt("catalog_db"),
                    DoorModule {
                        file: "svc/catalog_db.py".into(),
                        operations: BTreeMap::new(),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("catalog".into()),
                            ..Default::default()
                        }),
                        errors: BTreeMap::new(),
                    },
                ),
                (
                    prompt("exec"),
                    DoorModule {
                        file: "svc/exec_mod.py".into(),
                        operations: BTreeMap::from([
                            ("place".into(), vec!["sku".into(), "qty".into()]),
                            ("denied_statement".into(), vec![]),
                            ("bad_catalog_write".into(), vec![]),
                            ("write_then_denied_catalog".into(), vec![]),
                        ]),
                        swap: None,
                        errors: BTreeMap::new(),
                    },
                ),
            ]),
            ..Default::default()
        };
        let mut pool = DoorPool::new(make_exec_cfg(), "").unwrap();
        pool.bind("svc".into(), proj.open(Some(&setup)).unwrap())
            .unwrap();
        let ok = pool
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "place".into(),
                    input: json!({"sku": "tea", "qty": 2}),
                },
                false,
            )
            .unwrap();
        assert_eq!(ok.result, json!([{"sku": "tea", "qty": 2}]));

        let bad_stmt = pool
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "denied_statement".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(bad_stmt.to_string(), "door-statement-denied");

        let mut pool2 = DoorPool::new(make_exec_cfg(), "").unwrap();
        pool2
            .bind("svc".into(), proj.open(Some(&setup)).unwrap())
            .unwrap();
        let denied = pool2
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "bad_catalog_write".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(denied.to_string(), "door-sql-grant-denied");

        // Prior uncommitted write in a failed denied-SQL turn MUST roll back!
        let mut pool3 = DoorPool::new(make_exec_cfg(), "").unwrap();
        pool3
            .bind("svc".into(), proj.open(Some(&setup)).unwrap())
            .unwrap();
        pool3
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "place".into(),
                    input: json!({"sku": "tea", "qty": 2}),
                },
                false,
            )
            .unwrap();
        let rollback_err = pool3
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "write_then_denied_catalog".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(rollback_err.to_string(), "uncertain-effect");
        let world = pool3.current_world().unwrap();
        assert_eq!(
            world["databases"]["orders"]["orders"],
            json!([{"sku": "tea", "qty": 2}]),
            "uncommitted order write must be rolled back on denied catalog write: {world}"
        );
        assert_eq!(
            world["databases"]["catalog"]["items"],
            json!([{"sku": "tea", "price": 500}])
        );
    }

    // 3b. Rust adapter through shared Host `DoorPool`
    {
        let proj = make_project(
            &[
                (
                    "Cargo.toml",
                    r#"[package]
name = "sql_exec_rust"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
                ),
                (
                    "src/lib.rs",
                    "pub mod orders_db;\npub mod catalog_db;\npub mod exec_mod;\n",
                ),
                (
                    "src/orders_db.rs",
                    r#"use serde_json::Value;
pub fn execute(_statement: &str, _params: &[Value]) -> Value {
    Value::Null
}
"#,
                ),
                (
                    "src/catalog_db.rs",
                    r#"use serde_json::Value;
pub fn execute(_statement: &str, _params: &[Value]) -> Value {
    Value::Null
}
"#,
                ),
                (
                    "src/exec_mod.rs",
                    r#"use serde_json::{json, Value};

pub fn place(sku: &str, qty: i64) -> Value {
    let _ = crate::orders_db::execute("insert_order", &[json!(sku), json!(qty)]);
    crate::orders_db::execute("list_orders", &[])
}

pub fn denied_statement() -> Value {
    crate::orders_db::execute("unlisted_stmt", &[])
}

pub fn bad_catalog_write() -> Value {
    crate::catalog_db::execute("mutate_catalog", &[json!(1), json!("tea")])
}

pub fn write_then_denied_catalog() -> Value {
    let _ = crate::orders_db::execute("insert_order", &[json!("rolled_back"), json!(9)]);
    crate::catalog_db::execute("mutate_catalog", &[json!(1), json!("tea")])
}
"#,
                ),
            ],
            vec![rust_door_binary_rel_path().into()],
            vec![],
        );
        let setup = DoorSetup {
            modules: BTreeMap::from([
                (
                    prompt("orders_db"),
                    DoorModule {
                        file: "src/orders_db.rs".into(),
                        operations: BTreeMap::new(),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("orders".into()),
                            ..Default::default()
                        }),
                        errors: BTreeMap::new(),
                    },
                ),
                (
                    prompt("catalog_db"),
                    DoorModule {
                        file: "src/catalog_db.rs".into(),
                        operations: BTreeMap::new(),
                        swap: Some(Substitution {
                            kind: "database".into(),
                            prompt: None,
                            resource: Some("catalog".into()),
                            ..Default::default()
                        }),
                        errors: BTreeMap::new(),
                    },
                ),
                (
                    prompt("exec"),
                    DoorModule {
                        file: "src/exec_mod.rs".into(),
                        operations: BTreeMap::from([
                            ("place".into(), vec!["sku".into(), "qty".into()]),
                            ("denied_statement".into(), vec![]),
                            ("bad_catalog_write".into(), vec![]),
                            ("write_then_denied_catalog".into(), vec![]),
                        ]),
                        swap: None,
                        errors: BTreeMap::new(),
                    },
                ),
            ]),
            ..Default::default()
        };
        seed_cargo_lock(proj.root.path(), false);
        let out_dir = proj.root.path().join(RUST_DOOR_REL_DIR);
        let bin = build_rust_door(proj.root.path(), &setup, &out_dir).unwrap();
        assert!(bin.is_file());

        let mut pool = DoorPool::new(make_exec_cfg(), "").unwrap();
        pool.bind("svc".into(), proj.open(Some(&setup)).unwrap())
            .unwrap();
        let ok = pool
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "place".into(),
                    input: json!({"sku": "tea", "qty": 2}),
                },
                false,
            )
            .unwrap();
        assert_eq!(ok.result, json!([{"sku": "tea", "qty": 2}]));

        let bad_stmt = pool
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "denied_statement".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(bad_stmt.to_string(), "door-statement-denied");

        let mut pool2 = DoorPool::new(make_exec_cfg(), "").unwrap();
        pool2
            .bind("svc".into(), proj.open(Some(&setup)).unwrap())
            .unwrap();
        let denied = pool2
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "bad_catalog_write".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(denied.to_string(), "door-sql-grant-denied");

        let mut pool3 = DoorPool::new(make_exec_cfg(), "").unwrap();
        pool3
            .bind("svc".into(), proj.open(Some(&setup)).unwrap())
            .unwrap();
        pool3
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "place".into(),
                    input: json!({"sku": "tea", "qty": 2}),
                },
                false,
            )
            .unwrap();
        let rollback_err = pool3
            .turn(
                Call {
                    prompt: prompt("exec"),
                    op: "write_then_denied_catalog".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(rollback_err.to_string(), "uncertain-effect");
        let world = pool3.current_world().unwrap();
        assert_eq!(
            world["databases"]["orders"]["orders"],
            json!([{"sku": "tea", "qty": 2}]),
            "uncommitted Rust order write must be rolled back on denied catalog write: {world}"
        );
        assert_eq!(
            world["databases"]["catalog"]["items"],
            json!([{"sku": "tea", "price": 500}])
        );
    }
}

#[test]
fn rust_door_v2_cfg_test_swap_reexported_error_spec_type_alias_boundary_and_inline_mod_clock() {
    // 1. #[cfg(test)] fn quote + #[cfg(not(test))] pub use impl_pricing::quote with explicit
    //    `operations: {"quote": ["sku"]}` MUST fail closed with `door-invalid-setup`.
    {
        let dir = TempDir::new().unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "Cargo.toml",
                    r#"[package]
name = "cfg_test_swap_crate"
version = "0.1.0"
edition = "2021"
"#,
                ),
                (
                    "src/lib.rs",
                    "pub mod impl_pricing;\npub mod pricing;\npub mod checkout;\n",
                ),
                (
                    "src/impl_pricing.rs",
                    "pub fn quote(sku: &str) -> i64 { sku.len() as i64 }\n",
                ),
                (
                    "src/pricing.rs",
                    r#"#[cfg(test)]
pub fn quote(_sku: &str) -> i64 {
    0
}
#[cfg(not(test))]
pub use crate::impl_pricing::quote;
"#,
                ),
                (
                    "src/checkout.rs",
                    "pub fn run(sku: &str) -> i64 { crate::pricing::quote(sku) }\n",
                ),
            ],
        );
        let setup = DoorSetup {
            modules: BTreeMap::from([
                (
                    "prompts/checkout.prompt.md".into(),
                    DoorModule {
                        file: "src/checkout.rs".into(),
                        operations: BTreeMap::from([("run".into(), vec!["sku".into()])]),
                        swap: None,
                        errors: BTreeMap::new(),
                    },
                ),
                (
                    "prompts/pricing.prompt.md".into(),
                    DoorModule {
                        file: "src/pricing.rs".into(),
                        operations: BTreeMap::from([("quote".into(), vec!["sku".into()])]),
                        swap: Some(Substitution {
                            kind: "prompt".into(),
                            prompt: Some("prompts/pricing.prompt.md".into()),
                            resource: None,
                            ..Default::default()
                        }),
                        errors: BTreeMap::new(),
                    },
                ),
            ]),
            ..Default::default()
        };
        let err = prepare_rust_door(dir.path(), &setup, &dir.path().join(".pdd-door-cfgtest"))
            .unwrap_err();
        assert_eq!(err.to_string(), "door-invalid-setup");
    }

    // 2. Re-exported error spec (`src/api.rs#Error::OutOfStock` where `src/api.rs` has
    //    `pub use crate::inventory::Error;`), boundary type alias (`type Request = Order;`),
    //    and inline module clock re-export (`pub mod clocks { pub use std::time::SystemTime; }`).
    {
        let dir = TempDir::new().unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "Cargo.toml",
                    r#"[package]
name = "alias_reexport_clock_fixture"
version = "0.1.0"
edition = "2021"
"#,
                ),
                (
                    "src/lib.rs",
                    r#"pub mod clocks {
    pub use std::time::SystemTime;
}
pub mod inventory;
pub mod api;
"#,
                ),
                (
                    "src/inventory.rs",
                    r#"#[derive(Debug)]
pub enum Error {
    OutOfStock,
}
"#,
                ),
                (
                    "src/api.rs",
                    r#"pub use crate::inventory::Error;
use std::time::UNIX_EPOCH;

pub struct Order {
    pub sku: String,
    pub qty: i64,
}

pub type Request = Order;

pub fn submit(req: Request) -> Result<i64, Error> {
    if req.qty <= 0 {
        return Err(Error::OutOfStock);
    }
    let secs = crate::clocks::SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs() as i64;
    Ok(secs + req.qty)
}
"#,
                ),
            ],
        );

        let setup = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/api.prompt.md".into(),
                DoorModule {
                    file: "src/api.rs".into(),
                    operations: BTreeMap::from([("submit".into(), vec!["req".into()])]),
                    swap: None,
                    errors: BTreeMap::from([(
                        "OUT_OF_STOCK".into(),
                        "src/api.rs#Error::OutOfStock".into(),
                    )]),
                },
            )]),
            declared_errors: vec!["OUT_OF_STOCK".into()],
            fixed_time: Some("2027-02-03T04:05:06Z".into()),
            ..Default::default()
        };

        seed_cargo_lock(dir.path(), false);
        let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
        let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
        assert!(bin.is_file());

        let frames = vec![
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/api.prompt.md", "op": "submit", "input": {"req": {"sku": "tea", "qty": 4}}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/api.prompt.md", "op": "submit", "input": {"req": {"sku": "tea", "qty": 0}}}}),
        ];
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            use std::io::Write;
            let stdin = child.stdin.as_mut().unwrap();
            for f in &frames {
                writeln!(stdin, "{f}").unwrap();
            }
        }
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let lines: Vec<Value> = String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
        assert_eq!(lines[1], json!({"id": 1, "result": 1801627510}));
        assert_eq!(
            lines[2],
            json!({"id": 2, "error": {"code": "OUT_OF_STOCK"}})
        );
    }
}

#[test]
fn rust_door_v2_result_aliases_non_serde_err_super_sibling_clock_and_full_posix_errno() {
    let dir = TempDir::new().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "Cargo.toml",
                r#"[package]
name = "result_alias_clock_errno_fixture"
version = "0.1.0"
edition = "2021"
"#,
            ),
            (
                "src/lib.rs",
                r#"pub mod clocks {
    pub use std::time::SystemTime;
}
pub mod errors;
pub mod service;
"#,
            ),
            (
                "src/errors.rs",
                r#"#[derive(Debug)]
pub enum StockError {
    Missing,
    #[allow(dead_code)]
    Io(std::io::Error),
}

pub type AppResult<T, E> = std::result::Result<T, E>;
pub type InvResult<T> = std::result::Result<T, StockError>;
pub type ConcreteResult = std::result::Result<i64, StockError>;
"#,
            ),
            (
                "src/service.rs",
                r#"use crate::errors::{AppResult, ConcreteResult, InvResult, StockError};
use std::time::UNIX_EPOCH;

pub struct Item {
    pub sku: String,
    pub qty: i64,
}

mod nested {
    use super::super::clocks::SystemTime;
    use std::time::UNIX_EPOCH;

    pub fn secs() -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
    }
}

pub fn app_err(code: &str) -> AppResult<i64, String> {
    Err(code.to_string())
}

pub fn inv_ok_or_missing(item: Item) -> InvResult<Item> {
    if item.qty <= 0 {
        return Err(StockError::Missing);
    }
    Ok(item)
}

pub fn concrete_missing() -> ConcreteResult {
    Err(StockError::Missing)
}

pub fn sibling_clocks() -> (u64, u64) {
    let direct = super::clocks::SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    (direct, nested::secs())
}
"#,
            ),
        ],
    );

    let setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/service.prompt.md".into(),
            DoorModule {
                file: "src/service.rs".into(),
                operations: BTreeMap::from([
                    ("app_err".into(), vec!["code".into()]),
                    ("inv_ok_or_missing".into(), vec!["item".into()]),
                    ("concrete_missing".into(), vec![]),
                    ("sibling_clocks".into(), vec![]),
                ]),
                swap: None,
                errors: BTreeMap::from([(
                    "MISSING".into(),
                    "src/errors.rs#StockError::Missing".into(),
                )]),
            },
        )]),
        // Include EINTR in declared_errors to verify Rust still sanitizes POSIX errno codes!
        declared_errors: vec![
            "OUT_OF_STOCK".into(),
            "EINTR".into(),
            "ENETUNREACH".into(),
            "ENOTSUP".into(),
        ],
        fixed_time: Some("2027-02-03T04:05:06Z".into()),
        ..Default::default()
    };

    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(bin.is_file());

    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/service.prompt.md", "op": "app_err", "input": {"code": "OUT_OF_STOCK"}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/service.prompt.md", "op": "app_err", "input": {"code": "EINTR"}}}),
        json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/service.prompt.md", "op": "inv_ok_or_missing", "input": {"item": {"sku": "tea", "qty": 2}}}}),
        json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/service.prompt.md", "op": "inv_ok_or_missing", "input": {"item": {"sku": "tea", "qty": 0}}}}),
        json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/service.prompt.md", "op": "concrete_missing", "input": {}}}),
        json!({"v": "pdd.door.v2", "id": 6, "call": {"prompt": "prompts/service.prompt.md", "op": "sibling_clocks", "input": {}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    // 2-arg Result alias returns error frame (NOT Ok({"Err": ...}))
    assert_eq!(
        lines[1],
        json!({"id": 1, "error": {"code": "OUT_OF_STOCK"}})
    );
    // Full POSIX errno list sanitizes EINTR even if listed in declared_errors
    assert_eq!(
        lines[2],
        json!({"id": 2, "error": {"code": "door-application-error"}})
    );
    // InvResult<Item> derives serde on Item WITHOUT deriving serde on StockError(std::io::Error)
    assert_eq!(
        lines[3],
        json!({"id": 3, "result": {"sku": "tea", "qty": 2}})
    );
    assert_eq!(lines[4], json!({"id": 4, "error": {"code": "MISSING"}}));
    // Concrete 0-arg Result alias maps StockError::Missing cleanly
    assert_eq!(lines[5], json!({"id": 5, "error": {"code": "MISSING"}}));
    // super::clocks::SystemTime::now() and nested `use super::super::clocks::SystemTime` use fixed clock
    assert_eq!(
        lines[6],
        json!({"id": 6, "result": [1801627506, 1801627506]})
    );
}

#[test]
fn rust_door_v2_empty_param_structured_swap_dispatch_execute_default_generic_err_self_clock_and_cfg_test_boundary(
) {
    let dir = TempDir::new().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "Cargo.toml",
                r#"[package]
name = "dispatch_execute_parity_fixture"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
            ),
            (
                "src/lib.rs",
                r#"pub mod clocks {
    pub use std::time::SystemTime;
}
pub mod errors;
pub mod internal;
pub mod pricing;
pub mod service;
pub mod disp_mod;
pub mod exec_mod;

use std::time::UNIX_EPOCH;

pub fn root_self_clock() -> u64 {
    self::clocks::SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#,
            ),
            (
                "src/internal.rs",
                r#"#[allow(dead_code)]
pub struct TestOnlySocket {
    pub sock: std::net::TcpStream,
}
"#,
            ),
            (
                "src/errors.rs",
                r#"#[derive(Debug)]
pub enum StockError {
    Missing,
}

pub type DefaultErrResult<T, E = StockError> = std::result::Result<T, E>;
"#,
            ),
            (
                "src/pricing.rs",
                r#"use serde_json::Value;

pub fn quote(payload: Value) -> Value {
    payload
}
"#,
            ),
            (
                "src/service.rs",
                r#"use crate::errors::{DefaultErrResult, StockError};
use serde_json::{json, Value};

pub fn run(payload: Value) -> DefaultErrResult<Value> {
    if payload.get("missing").and_then(Value::as_bool) == Some(true) {
        return Err(StockError::Missing);
    }
    Ok(crate::pricing::quote(json!({"sku": payload["sku"]})))
}

#[cfg(test)]
pub fn run(_bad: crate::internal::TestOnlySocket) -> i64 {
    0
}
"#,
            ),
            (
                "src/disp_mod.rs",
                r#"use serde_json::{json, Value};

pub fn dispatch(prompt: &str, op: &str, input: &Value) -> Value {
    json!({"prompt": prompt, "op": op, "sku": input["sku"]})
}
"#,
            ),
            (
                "src/exec_mod.rs",
                r#"use serde_json::{json, Value};

pub fn execute(input: Value) -> Value {
    json!({"executed": input["sku"]})
}
"#,
            ),
        ],
    );

    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/root.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("root_self_clock".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/pricing.prompt.md".into(),
                DoorModule {
                    file: "src/pricing.rs".into(),
                    operations: BTreeMap::from([("quote".into(), vec![])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/pricing.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/service.prompt.md".into(),
                DoorModule {
                    file: "src/service.rs".into(),
                    operations: BTreeMap::from([("run".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::from([(
                        "MISSING".into(),
                        "src/errors.rs#StockError::Missing".into(),
                    )]),
                },
            ),
            (
                "prompts/disp.prompt.md".into(),
                DoorModule {
                    file: "src/disp_mod.rs".into(),
                    operations: BTreeMap::from([("quote".into(), vec!["sku".into()])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/exec.prompt.md".into(),
                DoorModule {
                    file: "src/exec_mod.rs".into(),
                    operations: BTreeMap::from([("quote".into(), vec!["sku".into()])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        declared_errors: vec!["MISSING".into()],
        fixed_time: Some("2027-02-03T04:05:06Z".into()),
        ..Default::default()
    };

    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(bin.is_file());

    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/root.prompt.md", "op": "root_self_clock", "input": {}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/service.prompt.md", "op": "run", "input": {"sku": "tea"}}}),
        json!({"id": 2, "invoke_result": {"price": 7}}),
        json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/service.prompt.md", "op": "run", "input": {"missing": true}}}),
        json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/disp.prompt.md", "op": "quote", "input": {"sku": "chai"}}}),
        json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/exec.prompt.md", "op": "quote", "input": {"sku": "mint"}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(lines[1], json!({"id": 1, "result": 1801627506}));
    // Empty-param prompt swap preserves structured input `{"sku": "tea"}` (NOT `{"payload": ...}`)!
    assert_eq!(
        lines[2],
        json!({"id": 2, "invoke": {"prompt": "prompts/pricing.prompt.md", "op": "quote", "input": {"sku": "tea"}}})
    );
    assert_eq!(lines[3], json!({"id": 2, "result": {"price": 7}}));
    // Default generic error param `DefaultErrResult<Value>` resolves `StockError::Missing` -> MISSING!
    assert_eq!(lines[4], json!({"id": 3, "error": {"code": "MISSING"}}));
    // Configured-module `dispatch` fallback works!
    assert_eq!(
        lines[5],
        json!({"id": 4, "result": {"prompt": "prompts/disp.prompt.md", "op": "quote", "sku": "chai"}})
    );
    // Configured-module `execute` fallback works!
    assert_eq!(lines[6], json!({"id": 5, "result": {"executed": "mint"}}));
}

#[test]
fn rust_door_v2_imported_result_alias_dispatch_precedence_wildcard_cfg_test_use_and_unused_execute()
{
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "imported_result_dispatch_fixture"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod errors;
pub mod models;
pub mod fixtures;
pub mod reexport_outcome;
pub mod outcome_mod;
pub mod disp_override;
pub mod disp_wildcard;
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/errors.rs"),
        r#"#[derive(Debug)]
pub enum StockError {
    Missing,
}

impl std::fmt::Display for StockError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "stock missing")
    }
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/models.rs"),
        r#"pub struct Request {
    pub sku: String,
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/fixtures.rs"),
        r#"pub struct Request {
    pub handle: std::fs::File,
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/reexport_outcome.rs"),
        r#"pub use std::result::Result as AliasedResult;
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/outcome_mod.rs"),
        r#"use std::result::Result as Outcome;
use crate::reexport_outcome::AliasedResult;
#[cfg(not(test))]
use crate::models::Request;
#[cfg(test)]
use crate::fixtures::Request;

// Private non-boundary execute fn must never trigger serde derives on TcpStream.
#[allow(dead_code)]
fn execute(_stream: std::net::TcpStream) {}

pub fn check(req: Request) -> Outcome<serde_json::Value, crate::errors::StockError> {
    if req.sku == "none" {
        return Err(crate::errors::StockError::Missing);
    }
    Ok(serde_json::json!({"ok": req.sku}))
}

pub fn check_reexported(req: Request) -> AliasedResult<serde_json::Value, crate::errors::StockError> {
    if req.sku == "none" {
        return Err(crate::errors::StockError::Missing);
    }
    Ok(serde_json::json!({"reexported": req.sku}))
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/disp_override.rs"),
        r#"// Shadowed by `pub fn dispatch`, so non-serde TcpStream param must not break boundary analysis.
#[allow(dead_code)]
pub fn quote(_stream: std::net::TcpStream) -> i32 {
    0
}

#[allow(dead_code)]
fn execute(_stream: std::net::TcpStream) {}

pub fn dispatch(prompt: &str, op: &str, input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"via": "dispatch", "prompt": prompt, "op": op, "input": input})
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/disp_wildcard.rs"),
        r#"#[allow(dead_code)]
pub fn helper(_stream: std::net::TcpStream) {}

pub fn dispatch(op: &str, input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"wildcard": op, "input": input})
}
"#,
    )
    .unwrap();

    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/outcome.prompt.md".into(),
                DoorModule {
                    file: "src/outcome_mod.rs".into(),
                    operations: BTreeMap::from([
                        ("check".into(), vec![]),
                        ("check_reexported".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::from([(
                        "MISSING".into(),
                        "src/errors.rs#StockError::Missing".into(),
                    )]),
                },
            ),
            (
                "prompts/override.prompt.md".into(),
                DoorModule {
                    file: "src/disp_override.rs".into(),
                    operations: BTreeMap::from([("quote".into(), vec!["sku".into()])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/wildcard.prompt.md".into(),
                DoorModule {
                    file: "src/disp_wildcard.rs".into(),
                    operations: BTreeMap::new(),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        declared_errors: vec!["MISSING".into()],
        ..Default::default()
    };

    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    assert!(bin.is_file());

    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/outcome.prompt.md", "op": "check", "input": {"sku": "tea"}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/outcome.prompt.md", "op": "check", "input": {"sku": "none"}}}),
        json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/outcome.prompt.md", "op": "check_reexported", "input": {"sku": "none"}}}),
        json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/override.prompt.md", "op": "quote", "input": {"sku": "chai"}}}),
        json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/override.prompt.md", "op": "disallowed", "input": {}}}),
        json!({"v": "pdd.door.v2", "id": 6, "call": {"prompt": "prompts/wildcard.prompt.md", "op": "any_dynamic_op", "input": {"k": 1}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(lines[1], json!({"id": 1, "result": {"ok": "tea"}}));
    assert_eq!(lines[2], json!({"id": 2, "error": {"code": "MISSING"}}));
    assert_eq!(lines[3], json!({"id": 3, "error": {"code": "MISSING"}}));
    assert_eq!(
        lines[4],
        json!({"id": 4, "result": {"via": "dispatch", "prompt": "prompts/override.prompt.md", "op": "quote", "input": {"sku": "chai"}}})
    );
    // Allowlist still applies when operations is non-empty!
    assert_eq!(
        lines[5],
        json!({"id": 5, "error": {"code": "door-application-error"}})
    );
    // Omitted operations routes arbitrary op through wildcard `pub fn dispatch`!
    assert_eq!(
        lines[6],
        json!({"id": 6, "result": {"wildcard": "any_dynamic_op", "input": {"k": 1}}})
    );
}

#[test]
fn rust_door_v2_inline_mod_result_alias_main_rs_fail_closed_and_single_file_dispatch_prompt() {
    // 1. Inline module Result alias (both Display Err and non-Display Err) + inline boundary struct
    //    must NEVER serialize `Err(...)` as `{"result": {"Err": ...}}`, and `src/main.rs` target must fail closed.
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "inline_result_and_main_fixture"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod outcome {
    pub struct Summary {
        pub total: i64,
    }
    pub type AppResult<T> = Result<T, String>;
    pub struct OpaqueErr;
    pub type OpaqueResult<T> = Result<T, OpaqueErr>;
}

pub fn checkout(fail: bool) -> outcome::AppResult<outcome::Summary> {
    if fail {
        return Err("OUT_OF_STOCK".into());
    }
    Ok(outcome::Summary { total: 42 })
}

pub fn opaque_fail() -> outcome::OpaqueResult<i64> {
    Err(outcome::OpaqueErr)
}

pub fn identify() -> &'static str {
    "library"
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/main.rs"),
        r#"pub fn identify() -> &'static str {
    "application"
}
fn main() {}
"#,
    )
    .unwrap();

    // Targeting `src/main.rs` alongside `src/lib.rs` must fail closed (never silently dispatch to lib.rs).
    let bad_main_setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/lib.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("identify".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "src/main.rs".into(),
                    operations: BTreeMap::from([("identify".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        ..Default::default()
    };
    let bad_out = dir.path().join("target/pdd-door-bad-main");
    let bad_err = build_rust_door(dir.path(), &bad_main_setup, &bad_out).unwrap_err();
    assert_eq!(bad_err.to_string(), "door-invalid-setup");

    // Inline module Result aliases work cleanly for Ok, declared Display Err, and non-Display Err.
    let setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/checkout.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([
                    ("checkout".into(), vec!["fail".into()]),
                    ("opaque_fail".into(), vec![]),
                ]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        declared_errors: vec!["OUT_OF_STOCK".into()],
        ..Default::default()
    };
    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/checkout.prompt.md", "op": "checkout", "input": {"fail": false}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/checkout.prompt.md", "op": "checkout", "input": {"fail": true}}}),
        json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/checkout.prompt.md", "op": "opaque_fail", "input": {}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(lines[1], json!({"id": 1, "result": {"total": 42}}));
    assert_eq!(
        lines[2],
        json!({"id": 2, "error": {"code": "OUT_OF_STOCK"}})
    );
    assert_eq!(
        lines[3],
        json!({"id": 3, "error": {"code": "door-application-error"}})
    );

    // 2. Single-file `dispatch(prompt, op, input)` receives the actual runtime call prompt
    //    (NOT the synthetic source filename `"src/router.rs"`).
    let dir2 = TempDir::new().unwrap();
    fs::create_dir_all(dir2.path().join("src")).unwrap();
    fs::write(
        dir2.path().join("Cargo.toml"),
        r#"[package]
name = "single_file_dispatch_fixture"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
    )
    .unwrap();
    fs::write(
        dir2.path().join("src/lib.rs"),
        "pub mod router;
",
    )
    .unwrap();
    fs::write(
        dir2.path().join("src/router.rs"),
        r#"pub fn dispatch(prompt: &str, op: &str, input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"prompt": prompt, "op": op, "input": input})
}
"#,
    )
    .unwrap();
    let single_setup = DoorSetup {
        file: Some("src/router.rs".into()),
        ..Default::default()
    };
    seed_cargo_lock(dir2.path(), false);
    let single_out = dir2.path().join(RUST_DOOR_REL_DIR);
    let single_bin = build_rust_door(dir2.path(), &single_setup, &single_out).unwrap();
    let single_frames = vec![
        json!({"v": "pdd.door.v2", "setup": single_setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/checkout.prompt.md", "op": "buy", "input": {"sku": "tea"}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/ping.prompt.md", "op": "ping", "input": {}}}),
    ];
    let mut child2 = Command::new(&single_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child2.stdin.as_mut().unwrap();
        for f in &single_frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output2 = child2.wait_with_output().unwrap();
    assert!(
        output2.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output2.stderr)
    );
    let lines2: Vec<Value> = String::from_utf8(output2.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines2[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        lines2[1],
        json!({"id": 1, "result": {"prompt": "prompts/checkout.prompt.md", "op": "buy", "input": {"sku": "tea"}}})
    );
    assert_eq!(
        lines2[2],
        json!({"id": 2, "result": {"prompt": "prompts/ping.prompt.md", "op": "ping", "input": {}}})
    );
}

#[test]
fn rust_door_v2_omitted_ops_execute_wildcard_module_scoped_string_errors_and_cfg_test_clock_alias()
{
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "execute_wildcard_module_err_clock_fixture"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod errors;
pub mod generic_exec;
pub mod mixed_err_mod;
pub mod other_mod;
pub mod clock_cfg;
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/errors.rs"),
        r#"#[derive(Debug)]
pub enum StockError {
    OutOfStock,
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/generic_exec.rs"),
        r#"pub fn execute(input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"via_exec": input})
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/mixed_err_mod.rs"),
        r#"pub fn typed_fail() -> Result<(), crate::errors::StockError> {
    Err(crate::errors::StockError::OutOfStock)
}

pub fn string_fail() -> Result<(), String> {
    Err("OUT_OF_STOCK".into())
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/other_mod.rs"),
        r#"pub fn string_fail() -> Result<(), String> {
    Err("OUT_OF_STOCK".into())
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/clock_cfg.rs"),
        r#"#[cfg(not(test))]
use std::time::SystemTime as Clock;

#[cfg(test)]
struct FakeClock;

#[cfg(test)]
type Clock = FakeClock;

pub fn now_secs() -> u64 {
    Clock::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#,
    )
    .unwrap();

    // Note: global `declared_errors` is intentionally EMPTY; OUT_OF_STOCK is only declared on `prompts/mixed.prompt.md`!
    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/generic.prompt.md".into(),
                DoorModule {
                    file: "src/generic_exec.rs".into(),
                    operations: BTreeMap::new(),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/mixed.prompt.md".into(),
                DoorModule {
                    file: "src/mixed_err_mod.rs".into(),
                    operations: BTreeMap::from([
                        ("typed_fail".into(), vec![]),
                        ("string_fail".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::from([(
                        "OUT_OF_STOCK".into(),
                        "src/errors.rs#StockError::OutOfStock".into(),
                    )]),
                },
            ),
            (
                "prompts/other.prompt.md".into(),
                DoorModule {
                    file: "src/other_mod.rs".into(),
                    operations: BTreeMap::from([("string_fail".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/clock.prompt.md".into(),
                DoorModule {
                    file: "src/clock_cfg.rs".into(),
                    operations: BTreeMap::from([("now_secs".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        fixed_time: Some("2026-01-02T03:04:05Z".into()),
        ..Default::default()
    };

    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/generic.prompt.md", "op": "quote", "input": {"sku": "tea"}}}),
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/generic.prompt.md", "op": "execute", "input": {"sku": "tea"}}}),
        json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/mixed.prompt.md", "op": "string_fail", "input": {}}}),
        json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/other.prompt.md", "op": "string_fail", "input": {}}}),
        json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/clock.prompt.md", "op": "now_secs", "input": {}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    // Omitted operations routes BOTH arbitrary op (`quote`) AND own op (`execute`) cleanly through `pub fn execute`!
    assert_eq!(
        lines[1],
        json!({"id": 1, "result": {"via_exec": {"sku": "tea"}}})
    );
    assert_eq!(
        lines[2],
        json!({"id": 2, "result": {"via_exec": {"sku": "tea"}}})
    );
    // Module-scoped declared error discloses OUT_OF_STOCK for string-returning op in the same module!
    assert_eq!(
        lines[3],
        json!({"id": 3, "error": {"code": "OUT_OF_STOCK"}})
    );
    // Other module without OUT_OF_STOCK declared still sanitizes it to door-application-error!
    assert_eq!(
        lines[4],
        json!({"id": 4, "error": {"code": "door-application-error"}})
    );
    // #[cfg(test)] type Clock = FakeClock does NOT suppress rewriting `Clock::now()`!
    assert_eq!(lines[5], json!({"id": 5, "result": 1767323045}));

    // Swapped module with omitted operations containing a top-level macro invocation must fail closed.
    let macro_dir = TempDir::new().unwrap();
    fs::create_dir_all(macro_dir.path().join("src")).unwrap();
    fs::write(
        macro_dir.path().join("Cargo.toml"),
        r#"[package]
name = "macro_swap_fail_closed_fixture"
version = "0.1.0"
edition = "2021"
"#,
    )
    .unwrap();
    fs::write(
        macro_dir.path().join("src/lib.rs"),
        "pub mod pricing;
",
    )
    .unwrap();
    fs::write(
        macro_dir.path().join("src/pricing.rs"),
        r#"macro_rules! def_quote {
    () => { pub fn quote() -> i64 { 99 } };
}
def_quote!();
pub fn version() -> i64 { 1 }
"#,
    )
    .unwrap();
    let macro_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/pricing.prompt.md".into(),
            DoorModule {
                file: "src/pricing.rs".into(),
                operations: BTreeMap::new(),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/pricing.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    let macro_out = macro_dir.path().join(RUST_DOOR_REL_DIR);
    let err = build_rust_door(macro_dir.path(), &macro_setup, &macro_out).unwrap_err();
    assert_eq!(err.to_string(), "door-invalid-setup");
}

#[test]
fn rust_door_v2_forbid_unsafe_pinned_root_asset_explicit_swap_macro_and_python_single_file_host() {
    // 1. Crate with `#![forbid(unsafe_code)]` AND `include_str!("../README.md")` explicitly pinned in `file_hashes`!
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    let cargo_toml = r#"[package]
name = "forbid_unsafe_and_pinned_readme_fixture"
version = "0.1.0"
edition = "2021"

[dependencies]
serde_json = "1"
"#;
    let readme = "Hello from pinned README";
    let lib_rs = r#"#![forbid(unsafe_code)]

pub fn banner() -> &'static str {
    include_str!("../README.md")
}
"#;
    fs::write(dir.path().join("Cargo.toml"), cargo_toml).unwrap();
    seed_cargo_lock(dir.path(), false);
    fs::write(dir.path().join("README.md"), readme).unwrap();
    fs::write(dir.path().join("src/lib.rs"), lib_rs).unwrap();

    let setup = DoorSetup {
        file_hashes: Some(BTreeMap::from([
            (
                "Cargo.toml".into(),
                sha256_file(&dir.path().join("Cargo.toml")),
            ),
            (
                "Cargo.lock".into(),
                sha256_file(&dir.path().join("Cargo.lock")),
            ),
            (
                "README.md".into(),
                sha256_file(&dir.path().join("README.md")),
            ),
            (
                "src/lib.rs".into(),
                sha256_file(&dir.path().join("src/lib.rs")),
            ),
        ])),
        modules: BTreeMap::from([(
            "prompts/banner.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([("banner".into(), vec![])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/banner.prompt.md", "op": "banner", "input": {}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        lines[1],
        json!({"id": 1, "result": "Hello from pinned README"})
    );

    // 2. Explicit-operations swapped module with cfg + `include!()` macro must fail closed.
    let inc_dir = TempDir::new().unwrap();
    fs::create_dir_all(inc_dir.path().join("src")).unwrap();
    fs::write(
        inc_dir.path().join("Cargo.toml"),
        r#"[package]
name = "explicit_swap_include_macro_fixture"
version = "0.1.0"
edition = "2021"
"#,
    )
    .unwrap();
    fs::write(
        inc_dir.path().join("src/lib.rs"),
        "pub mod pricing;
",
    )
    .unwrap();
    fs::write(
        inc_dir.path().join("src/unix_impl.rs"),
        "pub fn quote() -> i64 { 99 }
",
    )
    .unwrap();
    fs::write(
        inc_dir.path().join("src/pricing.rs"),
        r#"#[cfg(windows)]
pub fn quote() -> i64 { 1 }
#[cfg(unix)]
include!("unix_impl.rs");
"#,
    )
    .unwrap();
    let inc_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/pricing.prompt.md".into(),
            DoorModule {
                file: "src/pricing.rs".into(),
                operations: BTreeMap::from([("quote".into(), vec![])]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/pricing.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    let inc_out = inc_dir.path().join(RUST_DOOR_REL_DIR);
    let inc_err = build_rust_door(inc_dir.path(), &inc_setup, &inc_out).unwrap_err();
    assert_eq!(inc_err.to_string(), "door-invalid-setup");

    // 3. Shared Rust Host -> Python single-file mode (where Host serializes default `params: []`)
    //    correctly binds named args for `greet(name, greeting="Hello")` AND preserves `{"payload": ...}`!
    let greet_py = r#"def greet(name, greeting="Hello"):
    return f"{greeting}, {name}!"

def echo(payload):
    return payload
"#;
    let proj = make_project(
        &[("greet.py", greet_py)],
        vec![
            "python3".into(),
            py_runner().display().to_string(),
            "greet.py".into(),
        ],
        vec![],
    );
    let py_setup = DoorSetup {
        file: Some("greet.py".into()),
        ..Default::default()
    };
    let mut cfg = DoorConfig {
        local_test_mode: true,
        ..Default::default()
    };
    for op in ["greet", "echo"] {
        cfg.routes.insert(
            (prompt("greet"), op.into()),
            DoorRoute {
                door: "svc".into(),
                invokes: Default::default(),
                actions: Default::default(),
                errors: Default::default(),
                db_grants: Default::default(),
            },
        );
    }
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("svc".into(), proj.open(Some(&py_setup)).unwrap())
        .unwrap();
    let out1 = pool
        .turn(
            Call {
                prompt: prompt("greet"),
                op: "greet".into(),
                input: json!({"name": "Ada"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(out1.result, json!("Hello, Ada!"));
    let out2 = pool
        .turn(
            Call {
                prompt: prompt("greet"),
                op: "echo".into(),
                input: json!({"payload": {"sku": "tea"}}),
            },
            false,
        )
        .unwrap();
    assert_eq!(out2.result, json!({"payload": {"sku": "tea"}}));
}

#[test]
fn rust_door_v2_intra_project_path_dep_observes_fixed_time() {
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("crates/helper/src")).unwrap();
    let root_toml = r#"[package]
name = "path_dep_clock_main"
version = "0.1.0"
edition = "2021"

[dependencies]
helper = { path = "crates/helper" }
serde_json = "1"
"#;
    let helper_toml = r#"[package]
name = "helper"
version = "0.1.0"
edition = "2021"
"#;
    let helper_lib = r#"use std::time::{SystemTime, UNIX_EPOCH};

pub fn helper_epoch() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#;
    let main_lib = r#"use std::time::{SystemTime, UNIX_EPOCH};

pub fn both_epochs() -> serde_json::Value {
    let main_ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let helper_ts = helper::helper_epoch();
    serde_json::json!({"main": main_ts, "helper": helper_ts})
}
"#;
    fs::write(dir.path().join("Cargo.toml"), root_toml).unwrap();
    seed_cargo_lock(dir.path(), false);
    fs::write(dir.path().join("crates/helper/Cargo.toml"), helper_toml).unwrap();
    fs::write(dir.path().join("crates/helper/src/lib.rs"), helper_lib).unwrap();
    fs::write(dir.path().join("src/lib.rs"), main_lib).unwrap();

    let setup = DoorSetup {
        file_hashes: Some(BTreeMap::from([
            (
                "Cargo.toml".into(),
                sha256_file(&dir.path().join("Cargo.toml")),
            ),
            (
                "Cargo.lock".into(),
                sha256_file(&dir.path().join("Cargo.lock")),
            ),
            (
                "src/lib.rs".into(),
                sha256_file(&dir.path().join("src/lib.rs")),
            ),
            (
                "crates/helper/Cargo.toml".into(),
                sha256_file(&dir.path().join("crates/helper/Cargo.toml")),
            ),
            (
                "crates/helper/src/lib.rs".into(),
                sha256_file(&dir.path().join("crates/helper/src/lib.rs")),
            ),
        ])),
        fixed_time: Some("2026-01-02T03:04:05Z".into()),
        modules: BTreeMap::from([(
            "prompts/clock.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([("both_epochs".into(), vec![])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/clock.prompt.md", "op": "both_epochs", "input": {}}}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        lines[1],
        json!({"id": 1, "result": {"main": 1767323045, "helper": 1767323045}})
    );
}

#[test]
fn rust_door_omitted_ops_swap_rewrites_restricted_visibility_and_transitive_path_dep_clock() {
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("crates/dep_a/src")).unwrap();
    fs::create_dir_all(dir.path().join("crates/dep_b/src")).unwrap();

    let dep_b_canon = dir.path().join("crates/dep_b");
    let dep_b_toml = r#"[package]
name = "dep_b"
version = "0.1.0"
edition = "2021"
"#;
    let dep_b_lib = r#"use std::time::{SystemTime, UNIX_EPOCH};

pub fn leaf_epoch() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#;
    // Intentionally use an absolute path from `dep_a` to `dep_b` so the test proves
    // `dep_a/Cargo.toml` is rewritten to `canon_out/crates/dep_b` rather than live disk.
    let dep_a_toml = format!(
        r#"[package]
name = "dep_a"
version = "0.1.0"
edition = "2021"

[dependencies]
dep_b = {{ path = {:?} }}
"#,
        dep_b_canon.display().to_string()
    );
    let dep_a_lib = r#"use std::time::{SystemTime, UNIX_EPOCH};

pub fn mid_and_leaf_epochs() -> (u64, u64) {
    let mid = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    (mid, dep_b::leaf_epoch())
}
"#;
    let root_toml = r#"[package]
name = "transitive_clock_and_vis"
version = "0.1.0"
edition = "2021"

[dependencies]
dep_a = { path = "crates/dep_a" }
"#;
    let pricing_rs = r#"pub(crate) fn internal_quote(sku: &str) -> u64 {
    let _ = sku;
    9999
}

pub fn public_version() -> u64 {
    1
}
"#;
    let main_lib = r#"pub mod pricing;

use std::time::{SystemTime, UNIX_EPOCH};

pub fn summarize(sku: String) -> serde_json::Value {
    let main_ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let (mid_ts, leaf_ts) = dep_a::mid_and_leaf_epochs();
    let q = pricing::internal_quote(&sku);
    let v = pricing::public_version();
    serde_json::json!({
        "main": main_ts,
        "mid": mid_ts,
        "leaf": leaf_ts,
        "quote": q,
        "version": v
    })
}
"#;
    fs::write(dir.path().join("Cargo.toml"), root_toml).unwrap();
    seed_cargo_lock(dir.path(), false);
    fs::write(dir.path().join("src/lib.rs"), main_lib).unwrap();
    fs::write(dir.path().join("src/pricing.rs"), pricing_rs).unwrap();
    fs::write(dir.path().join("crates/dep_a/Cargo.toml"), dep_a_toml).unwrap();
    fs::write(dir.path().join("crates/dep_a/src/lib.rs"), dep_a_lib).unwrap();
    fs::write(dir.path().join("crates/dep_b/Cargo.toml"), dep_b_toml).unwrap();
    fs::write(dir.path().join("crates/dep_b/src/lib.rs"), dep_b_lib).unwrap();

    let setup = DoorSetup {
        file_hashes: Some(BTreeMap::from([
            (
                "Cargo.toml".into(),
                sha256_file(&dir.path().join("Cargo.toml")),
            ),
            (
                "Cargo.lock".into(),
                sha256_file(&dir.path().join("Cargo.lock")),
            ),
            (
                "src/lib.rs".into(),
                sha256_file(&dir.path().join("src/lib.rs")),
            ),
            (
                "src/pricing.rs".into(),
                sha256_file(&dir.path().join("src/pricing.rs")),
            ),
            (
                "crates/dep_a/Cargo.toml".into(),
                sha256_file(&dir.path().join("crates/dep_a/Cargo.toml")),
            ),
            (
                "crates/dep_a/src/lib.rs".into(),
                sha256_file(&dir.path().join("crates/dep_a/src/lib.rs")),
            ),
            (
                "crates/dep_b/Cargo.toml".into(),
                sha256_file(&dir.path().join("crates/dep_b/Cargo.toml")),
            ),
            (
                "crates/dep_b/src/lib.rs".into(),
                sha256_file(&dir.path().join("crates/dep_b/src/lib.rs")),
            ),
        ])),
        fixed_time: Some("2026-01-02T03:04:05Z".into()),
        modules: BTreeMap::from([
            (
                "prompts/pricing.prompt.md".into(),
                DoorModule {
                    file: "src/pricing.rs".into(),
                    // Omitted operations: BOTH `pub(crate) fn internal_quote` and `pub fn public_version`
                    // must be rewritten to invoke the prompt instead of executing locally.
                    operations: BTreeMap::new(),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/pricing.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("summarize".into(), vec!["sku".into()])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        ..Default::default()
    };

    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    // Verify `dep_a/Cargo.toml` in `out_dir` was rewritten to point at `out_dir/crates/dep_b`.
    let patched_dep_a = fs::read_to_string(out_dir.join("crates/dep_a/Cargo.toml")).unwrap();
    let parsed_dep_a: toml::Value = toml::from_str(&patched_dep_a).unwrap();
    let dep_b_path = parsed_dep_a["dependencies"]["dep_b"]["path"]
        .as_str()
        .expect("dep_b path in patched dep_a/Cargo.toml");
    assert_eq!(
        fs::canonicalize(dep_b_path).unwrap(),
        fs::canonicalize(out_dir.join("crates/dep_b")).unwrap(),
        "dep_a/Cargo.toml should point at mirrored snapshot of dep_b, got:\n{patched_dep_a}"
    );

    let frames = vec![
        json!({"v": "pdd.door.v2", "setup": setup}),
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "summarize", "input": {"sku": "tea"}}}),
        json!({"id": 1, "invoke_result": 42}),
        json!({"id": 1, "invoke_result": 7}),
    ];
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let stdin = child.stdin.as_mut().unwrap();
        for f in &frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let lines: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        lines[1],
        json!({"id": 1, "invoke": {"prompt": "prompts/pricing.prompt.md", "op": "internal_quote", "input": {"sku": "tea"}}})
    );
    assert_eq!(
        lines[2],
        json!({"id": 1, "invoke": {"prompt": "prompts/pricing.prompt.md", "op": "public_version", "input": {}}})
    );
    assert_eq!(
        lines[3],
        json!({"id": 1, "result": {"main": 1767323045, "mid": 1767323045, "leaf": 1767323045, "quote": 42, "version": 7}})
    );
}

#[test]
fn rust_door_scoped_worker_threads_serialize_and_parallel_builds_lock_offline() {
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "worker_threads_demo"
version = "0.1.0"
edition = "2021"

[dependencies]
serde = { version = "1", features = ["derive"] }
serde_json = "1"
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/pricing.rs"),
        r#"pub fn quote(sku: &str) -> u64 {
    let _ = sku;
    0
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod pricing;

pub fn parallel_quotes() -> serde_json::Value {
    let tok = crate::pdd_door::call_token();
    let (a, b) = std::thread::scope(|s| {
        let h1 = s.spawn(|| crate::pdd_door::with_call_token(tok, || pricing::quote("tea")));
        let h2 = s.spawn(|| crate::pdd_door::with_call_token(tok, || pricing::quote("coffee")));
        (h1.join().unwrap(), h2.join().unwrap())
    });
    serde_json::json!({"tea": a, "coffee": b})
}

pub fn ping() -> String {
    "alive".into()
}
"#,
    )
    .unwrap();

    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/pricing.prompt.md".into(),
                DoorModule {
                    file: "src/pricing.rs".into(),
                    operations: BTreeMap::from([("quote".into(), vec!["sku".into()])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/pricing.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([
                        ("parallel_quotes".into(), vec![]),
                        ("ping".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        ..Default::default()
    };

    // Two concurrent threads building into the SAME `out_dir` must serialize cleanly via the
    // per-out_dir lock without clobbering generated sources.
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let (bin1, bin2) = std::thread::scope(|s| {
        let p1 = dir.path();
        seed_cargo_lock(p1, false);
        let s1 = &setup;
        let o1 = &out_dir;
        let h1 = s.spawn(move || build_rust_door(p1, s1, o1).unwrap());
        let h2 = s.spawn(move || build_rust_door(p1, s1, o1).unwrap());
        (h1.join().unwrap(), h2.join().unwrap())
    });
    assert_eq!(bin1, bin2);

    // Interactive child session: reply to each worker's observed `sku` so we also verify
    // each worker receives its own reply and the persistent process stays alive for step 2!
    use std::io::{BufRead, BufReader, Write};
    let mut child = Command::new(&bin1)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let read_frame = |reader: &mut BufReader<std::process::ChildStdout>| -> Value {
        let mut line = String::new();
        let n = reader.read_line(&mut line).unwrap();
        assert!(n > 0, "unexpected EOF on rust door wire");
        serde_json::from_str(&line).unwrap()
    };

    writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": setup})).unwrap();
    stdin.flush().unwrap();
    assert_eq!(
        read_frame(&mut stdout),
        json!({"v": "pdd.door.v2", "setup_ok": true})
    );

    writeln!(
        stdin,
        "{}",
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "parallel_quotes", "input": {}}})
    )
    .unwrap();
    stdin.flush().unwrap();

    for _ in 0..2 {
        let inv = read_frame(&mut stdout);
        assert_eq!(inv["id"], json!(1));
        let sku = inv["invoke"]["input"]["sku"].as_str().unwrap();
        let price = match sku {
            "tea" => 5,
            "coffee" => 9,
            other => panic!("unexpected sku {other}"),
        };
        writeln!(stdin, "{}", json!({"id": 1, "invoke_result": price})).unwrap();
        stdin.flush().unwrap();
    }
    assert_eq!(
        read_frame(&mut stdout),
        json!({"id": 1, "result": {"tea": 5, "coffee": 9}})
    );

    // Persistent process still serves step 2 after scoped worker calls!
    writeln!(
        stdin,
        "{}",
        json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/app.prompt.md", "op": "ping", "input": {}}})
    )
    .unwrap();
    stdin.flush().unwrap();
    assert_eq!(read_frame(&mut stdout), json!({"id": 2, "result": "alive"}));
    drop(stdin);
    let status = child.wait().unwrap();
    assert!(status.success());
}

#[test]
fn rust_door_single_file_export_fallback_private_mod_cfg_and_directional_serde() {
    // 1. Single-file `setup.export` wildcard fallback (calling logical op "welcome" -> export "greet")
    let sf_dir = TempDir::new().unwrap();
    fs::create_dir_all(sf_dir.path().join("src")).unwrap();
    fs::write(
        sf_dir.path().join("Cargo.toml"),
        "[package]\nname = \"sf_export_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        sf_dir.path().join("src/lib.rs"),
        "pub fn greet(name: String) -> String { format!(\"hi {name}\") }\n",
    )
    .unwrap();
    let sf_setup = DoorSetup {
        file: Some("src/lib.rs".into()),
        export: Some("greet".into()),
        params: vec!["name".into()],
        ..Default::default()
    };
    seed_cargo_lock(sf_dir.path(), false);
    let sf_bin = build_rust_door(
        sf_dir.path(),
        &sf_setup,
        &sf_dir.path().join(RUST_DOOR_REL_DIR),
    )
    .unwrap();
    let sf_out = run_rust_door_frames(
        &sf_bin,
        &[
            json!({"v": "pdd.door.v2", "setup": sf_setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/greet.prompt.md", "op": "welcome", "input": {"name": "Ada"}}}),
        ],
    );
    assert_eq!(sf_out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(sf_out[1], json!({"id": 1, "result": "hi Ada"}));

    // 2. Private nested module (`mod inner; pub use inner::place;`), `#[cfg(unix)]`/`#[cfg(windows)]`
    //    platform-specific signatures, AND output-only struct with custom `Serialize` & non-Deserialize field!
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src/orders")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "mod_cfg_dir_serde"
version = "0.1.0"
edition = "2021"

[dependencies]
serde = { version = "1", features = ["derive"] }
serde_json = "1"
"#,
    )
    .unwrap();
    fs::write(dir.path().join("src/lib.rs"), "pub mod orders;\n").unwrap();
    fs::write(
        dir.path().join("src/orders/mod.rs"),
        "mod inner;\npub use inner::{make_report, platform_convert, place};\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/orders/inner.rs"),
        r#"use serde::{Serialize, Serializer};

pub struct NonDeserializable(pub u64);

// Output-only type with custom `Serialize` and NO `Deserialize` (inner field cannot derive Deserialize).
pub struct Report {
    pub label: String,
    pub raw: NonDeserializable,
}

impl Serialize for Report {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut s = serializer.serialize_struct("Report", 2)?;
        s.serialize_field("label", &self.label)?;
        s.serialize_field("raw", &self.raw.0)?;
        s.end()
    }
}

pub fn place(sku: String) -> String {
    format!("placed:{sku}")
}

pub fn make_report(label: String) -> Report {
    Report {
        label,
        raw: NonDeserializable(77),
    }
}

#[cfg(windows)]
pub fn platform_convert(value: String) -> String {
    format!("win:{value}")
}

#[cfg(unix)]
pub fn platform_convert(value: u64) -> u64 {
    value + 10
}
"#,
    )
    .unwrap();

    let setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/orders.prompt.md".into(),
            DoorModule {
                file: "src/orders/inner.rs".into(),
                operations: BTreeMap::from([
                    ("place".into(), vec!["sku".into()]),
                    ("make_report".into(), vec!["label".into()]),
                    ("platform_convert".into(), vec!["value".into()]),
                ]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    seed_cargo_lock(dir.path(), false);
    let bin = build_rust_door(dir.path(), &setup, &dir.path().join(RUST_DOOR_REL_DIR)).unwrap();
    let cfg_input = if cfg!(windows) {
        json!({"value": "ok"})
    } else {
        json!({"value": 32})
    };
    let cfg_expected = if cfg!(windows) {
        json!("win:ok")
    } else {
        json!(42)
    };
    let out = run_rust_door_frames(
        &bin,
        &[
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/orders.prompt.md", "op": "place", "input": {"sku": "tea"}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/orders.prompt.md", "op": "make_report", "input": {"label": "daily"}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/orders.prompt.md", "op": "platform_convert", "input": cfg_input}}),
        ],
    );
    assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(out[1], json!({"id": 1, "result": "placed:tea"}));
    assert_eq!(
        out[2],
        json!({"id": 2, "result": {"label": "daily", "raw": 77}})
    );
    assert_eq!(out[3], json!({"id": 3, "result": cfg_expected}));
}

#[test]
fn rust_door_payload_errors_qself_stringify_custom_dep_lib_and_cargo_target_triple() {
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join(".cargo")).unwrap();
    fs::create_dir_all(dir.path().join("crates/custom_dep")).unwrap();

    // Detect host triple via `rustc -vV` and write `.cargo/config.toml` with `[build] target = "<host>"`
    // so Cargo places the compiled executable under `target/<triple>/debug/` instead of `target/debug/`.
    let rustc_vv = Command::new("rustc").arg("-vV").output().unwrap();
    assert!(rustc_vv.status.success());
    let host_triple = String::from_utf8(rustc_vv.stdout)
        .unwrap()
        .lines()
        .find_map(|l| l.strip_prefix("host: "))
        .expect("host triple in rustc -vV")
        .trim()
        .to_owned();
    fs::write(
        dir.path().join(".cargo/config.toml"),
        format!("[build]\ntarget = {:?}\n", host_triple),
    )
    .unwrap();

    // Path dependency with custom `[lib] path = "lib.rs"` outside `src/`
    fs::write(
        dir.path().join("crates/custom_dep/Cargo.toml"),
        r#"[package]
name = "custom_dep"
version = "0.1.0"
edition = "2021"

[lib]
path = "lib.rs"
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("crates/custom_dep/lib.rs"),
        r#"use std::time::{SystemTime, UNIX_EPOCH};

pub fn custom_epoch() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#,
    )
    .unwrap();

    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "payload_err_qself_target"
version = "0.1.0"
edition = "2021"

[dependencies]
custom_dep = { path = "crates/custom_dep" }
serde = { version = "1", features = ["derive"] }
serde_json = "1"
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/errors.rs"),
        r#"#[derive(Debug)]
pub enum StockError {
    Missing(String),
    BadSku { reason: String },
    Unsupported(u32, u32),
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/stock.rs"),
        r#"use crate::errors::StockError;

pub fn reserve(sku: &str) -> Result<bool, StockError> {
    let _ = sku;
    Ok(true)
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod errors;
pub mod stock;

use errors::StockError;
use std::time::UNIX_EPOCH;

pub fn checkout(sku: String) -> Result<serde_json::Value, StockError> {
    let qself_ts = <std::time::SystemTime>::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let custom_dep_ts = custom_dep::custom_epoch();
    let literal = format!("{}", stringify!(std::time::SystemTime::now()));
    match stock::reserve(&sku) {
        Ok(ok) => Ok(serde_json::json!({
            "ok": ok,
            "qself_ts": qself_ts,
            "custom_dep_ts": custom_dep_ts,
            "literal": literal
        })),
        Err(StockError::Missing(msg)) => Ok(serde_json::json!({
            "caught_missing": msg,
            "qself_ts": qself_ts,
            "custom_dep_ts": custom_dep_ts,
            "literal": literal
        })),
        Err(err) => Err(err),
    }
}
"#,
    )
    .unwrap();

    // 1. Unconstructible swapped error shape `StockError::Unsupported(u32, u32)` must fail explicitly
    //    during preparation with `door-invalid-setup` instead of generating uncompilable Rust.
    let bad_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/stock.prompt.md".into(),
            DoorModule {
                file: "src/stock.rs".into(),
                operations: BTreeMap::from([("reserve".into(), vec!["sku".into()])]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/stock.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::from([(
                    "UNSUPPORTED".into(),
                    "src/errors.rs#StockError::Unsupported".into(),
                )]),
            },
        )]),
        ..Default::default()
    };
    let bad_err =
        prepare_rust_door(dir.path(), &bad_setup, &dir.path().join(RUST_DOOR_REL_DIR)).unwrap_err();
    assert_eq!(bad_err.to_string(), "door-invalid-setup");

    // 2. Payload-aware `Missing(String)` + `BadSku { reason: String }` + `<SystemTime>::now()`
    //    + nested `stringify!` + custom `[lib] path = "lib.rs"` + `.cargo/config.toml` target triple!
    let setup = DoorSetup {
        fixed_time: Some("2026-01-02T03:04:05Z".into()),
        declared_errors: vec!["OUT_OF_STOCK".into(), "BAD_SKU".into()],
        modules: BTreeMap::from([
            (
                "prompts/stock.prompt.md".into(),
                DoorModule {
                    file: "src/stock.rs".into(),
                    operations: BTreeMap::from([("reserve".into(), vec!["sku".into()])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/stock.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::from([
                        (
                            "OUT_OF_STOCK".into(),
                            "src/errors.rs#StockError::Missing".into(),
                        ),
                        ("BAD_SKU".into(), "src/errors.rs#StockError::BadSku".into()),
                    ]),
                },
            ),
            (
                "prompts/checkout.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("checkout".into(), vec!["sku".into()])]),
                    swap: None,
                    errors: BTreeMap::from([
                        (
                            "OUT_OF_STOCK".into(),
                            "src/errors.rs#StockError::Missing".into(),
                        ),
                        ("BAD_SKU".into(), "src/errors.rs#StockError::BadSku".into()),
                    ]),
                },
            ),
        ]),
        ..Default::default()
    };
    seed_cargo_lock(dir.path(), false);
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(dir.path(), &setup, &out_dir).unwrap();
    let out = run_rust_door_frames(
        &bin,
        &[
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/checkout.prompt.md", "op": "checkout", "input": {"sku": "tea"}}}),
            json!({"id": 1, "error": {"code": "OUT_OF_STOCK", "declared": true, "message": "no tea left"}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/checkout.prompt.md", "op": "checkout", "input": {"sku": "???"}}}),
            json!({"id": 2, "error": {"code": "BAD_SKU", "declared": true, "message": "invalid sku"}}),
        ],
    );
    assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        out[1],
        json!({"id": 1, "invoke": {"prompt": "prompts/stock.prompt.md", "op": "reserve", "input": {"sku": "tea"}}})
    );
    assert_eq!(out[2]["id"], json!(1));
    assert_eq!(out[2]["result"]["caught_missing"], json!("no tea left"));
    assert_eq!(out[2]["result"]["qself_ts"], json!(1767323045));
    assert_eq!(out[2]["result"]["custom_dep_ts"], json!(1767323045));
    let lit = out[2]["result"]["literal"].as_str().unwrap();
    assert!(
        !lit.contains("pdd_door"),
        "stringify! must not be rewritten: {lit}"
    );
    assert_eq!(lit.replace(' ', ""), "std::time::SystemTime::now()");
    assert_eq!(
        out[3],
        json!({"id": 2, "invoke": {"prompt": "prompts/stock.prompt.md", "op": "reserve", "input": {"sku": "???"}}})
    );
    assert_eq!(
        out[4],
        json!({"id": 2, "error": {"code": "BAD_SKU", "message": "invalid sku"}})
    );
}

fn run_rust_door_frames(bin: &Path, frames: &[Value]) -> Vec<Value> {
    use std::io::Write;
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let stdin = child.stdin.as_mut().unwrap();
        for f in frames {
            writeln!(stdin, "{f}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

#[test]
fn rust_door_pinned_offline_strict_enclosing_workspace_manifest_paths_and_io_error_isolation() {
    use std::collections::BTreeSet;

    // 1. Enclosing parent Cargo workspace returns distinct `rust-door-unsupported-workspace` in pinned mode.
    {
        let td = tempdir().unwrap();
        let root = td.path();
        fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nmembers = [\"member\"]\nresolver = \"2\"\n",
        )
        .unwrap();
        let member = root.join("member");
        fs::create_dir_all(member.join("src")).unwrap();
        fs::write(
            member.join("Cargo.toml"),
            "[package]\nname = \"member\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(member.join("src/lib.rs"), "pub fn ping() -> i64 { 1 }\n").unwrap();
        let hashes = BTreeMap::from([
            ("Cargo.toml".into(), sha256_file(&member.join("Cargo.toml"))),
            ("src/lib.rs".into(), sha256_file(&member.join("src/lib.rs"))),
        ]);
        let setup = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/ping.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("ping".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let err = build_rust_door(&member, &setup, &member.join("target/pdd-door")).unwrap_err();
        assert_eq!(err.to_string(), "rust-door-unsupported-workspace");
    }

    // 2. Pinned build fails closed on uncached registry dependency without network fallback.
    {
        let td = tempdir().unwrap();
        let root = td.path();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = \"offline_fail\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\npdd_nonexistent_uncached_crate_xyz = \"99.0.0\"\n",
        )
        .unwrap();
        fs::write(root.join("src/lib.rs"), "pub fn ok() -> i64 { 1 }\n").unwrap();
        let hashes = BTreeMap::from([
            ("Cargo.toml".into(), sha256_file(&root.join("Cargo.toml"))),
            ("src/lib.rs".into(), sha256_file(&root.join("src/lib.rs"))),
        ]);
        let setup = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/ok.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("ok".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let err = build_rust_door(root, &setup, &root.join("target/pdd-door")).unwrap_err();
        assert_eq!(err.to_string(), "build-failed");
    }

    // 2b. Mirrored path dep with absolute `[lib].path` pointing back at live source fails closed.
    {
        let td = tempdir().unwrap();
        let root = td.path();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("sub")).unwrap();
        let live_lib = root.join("sub/live.rs");
        fs::write(&live_lib, "pub fn ts() -> i64 { 1 }\n").unwrap();
        let live_abs = live_lib.to_string_lossy().replace('\\', "/");
        fs::write(
            root.join("sub/Cargo.toml"),
            format!(
                "[package]\nname = \"sub\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\npath = \"{live_abs}\"\n"
            ),
        )
        .unwrap();
        fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = \"abs_lib_test\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nsub = { path = \"sub\" }\n",
        )
        .unwrap();
        fs::write(
            root.join("src/lib.rs"),
            "pub fn run() -> i64 { sub::ts() }\n",
        )
        .unwrap();
        let hashes = BTreeMap::from([
            ("Cargo.toml".into(), sha256_file(&root.join("Cargo.toml"))),
            ("src/lib.rs".into(), sha256_file(&root.join("src/lib.rs"))),
            (
                "sub/Cargo.toml".into(),
                sha256_file(&root.join("sub/Cargo.toml")),
            ),
            ("sub/live.rs".into(), sha256_file(&root.join("sub/live.rs"))),
        ]);
        let setup = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/run.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("run".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let err = build_rust_door(root, &setup, &root.join("target/pdd-door")).unwrap_err();
        assert_eq!(err.to_string(), "door-hash-mismatch");
    }

    // 3. `std::io::Error` with Display text matching a declared error MUST NOT promote to declared
    //    (Host rolls back writes!), while `Result<_, String>` keeps declared status; AND during
    //    re-entry an untagged worker thread fails closed instead of stealing Call B's identity,
    //    while Call A's main thread restores CALL_ID after re-entry for a follow-up exchange!
    {
        let td = tempdir().unwrap();
        let state = tempdir().unwrap();
        let root = td.path();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = \"err_and_worker\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde = { version = \"1\", features = [\"derive\"] }\nserde_json = \"1\"\n",
        )
        .unwrap();
        fs::write(
            root.join("src/lib.rs"),
            "pub mod db;\npub mod helper;\npub mod svc;\n",
        )
        .unwrap();
        fs::write(
            root.join("src/db.rs"),
            "use serde_json::Value;\npub fn query(_sql: &str, _params: &[Value]) -> Vec<Value> { vec![] }\n",
        )
        .unwrap();
        fs::write(
            root.join("src/helper.rs"),
            "pub fn ping(_tag: &str) -> String { String::new() }\n",
        )
        .unwrap();
        fs::write(
            root.join("src/svc.rs"),
            r#"use serde_json::json;

pub fn read_stock() -> i64 {
    let rows = crate::db::query("select stock from items where sku = ?", &[json!("tea")]);
    rows[0]["stock"].as_i64().unwrap()
}

pub fn io_disguised_error() -> Result<i64, std::io::Error> {
    let _ = crate::db::query("update items set stock = 99 where sku = ?", &[json!("tea")]);
    Err(std::io::Error::new(std::io::ErrorKind::Other, "OUT_OF_STOCK"))
}

pub fn string_declared_error() -> Result<i64, String> {
    let _ = crate::db::query("update items set stock = 55 where sku = ?", &[json!("tea")]);
    Err("OUT_OF_STOCK".into())
}

pub fn outer_reentry_then_second_call() -> serde_json::Value {
    let first = crate::helper::ping("first");
    let second = crate::helper::ping("second");
    json!({ "first": first, "second": second })
}

pub fn inner_reentry_check() -> serde_json::Value {
    // Untagged worker spawned while stack == [1, 2] must panic `door-ambiguous-worker-call`,
    // never silently attribute to Call B (`id = 2`)!
    let untagged_panicked = std::thread::scope(|s| {
        s.spawn(|| std::panic::catch_unwind(|| crate::helper::ping("stolen")).is_err())
            .join()
            .unwrap()
    });
    // Explicitly token-bound worker uses Call B's exact token safely.
    let tok = crate::pdd_door::call_token();
    let tagged_ok = std::thread::scope(|s| {
        s.spawn(move || {
            crate::pdd_door::with_call_token(tok, || crate::helper::ping("explicit"))
        })
        .join()
        .unwrap()
    });
    json!({ "untagged_panicked": untagged_panicked, "tagged_ok": tagged_ok })
}
"#,
        )
        .unwrap();

        seed_cargo_lock(root, true);
        let hashes = BTreeMap::from([
            ("Cargo.toml".into(), sha256_file(&root.join("Cargo.toml"))),
            ("Cargo.lock".into(), sha256_file(&root.join("Cargo.lock"))),
            ("src/lib.rs".into(), sha256_file(&root.join("src/lib.rs"))),
            ("src/db.rs".into(), sha256_file(&root.join("src/db.rs"))),
            (
                "src/helper.rs".into(),
                sha256_file(&root.join("src/helper.rs")),
            ),
            ("src/svc.rs".into(), sha256_file(&root.join("src/svc.rs"))),
        ]);
        let modules = BTreeMap::from([
            (
                "prompts/db.prompt.md".into(),
                DoorModule {
                    file: "src/db.rs".into(),
                    operations: BTreeMap::from([(
                        "query".into(),
                        vec!["sql".into(), "params".into()],
                    )]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("shop".into()),
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/helper.prompt.md".into(),
                DoorModule {
                    file: "src/helper.rs".into(),
                    operations: BTreeMap::from([("ping".into(), vec!["tag".into()])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/helper.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/svc.prompt.md".into(),
                DoorModule {
                    file: "src/svc.rs".into(),
                    operations: BTreeMap::from([
                        ("read_stock".into(), vec![]),
                        ("io_disguised_error".into(), vec![]),
                        ("string_declared_error".into(), vec![]),
                        ("outer_reentry_then_second_call".into(), vec![]),
                        ("inner_reentry_check".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]);
        let setup = DoorSetup {
            modules,
            file_hashes: Some(hashes),
            declared_errors: vec!["OUT_OF_STOCK".into()],
            ..Default::default()
        };
        let exec = open_rust_exec(root, state.path(), &setup).unwrap();
        let bin = root.join(rust_door_binary_rel_path());

        // 3a. Verify via real Host DoorPool that std::io::Error rolls back writes while String keeps them!
        let mut cfg = DoorConfig {
            local_test_mode: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "shop".into(),
            DatabaseResource {
                seed: "create table items(sku text primary key, stock integer); insert into items values('tea', 10);".into(),
                grants: DbGrants {
                    read: true,
                    write: true,
                },
                ..Default::default()
            },
        );
        for op in ["read_stock", "io_disguised_error", "string_declared_error"] {
            cfg.routes.insert(
                ("prompts/svc.prompt.md".into(), op.into()),
                DoorRoute {
                    door: "svc".into(),
                    actions: BTreeSet::from(["sql.local_query".into()]),
                    errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
                    db_grants: BTreeMap::from([(
                        "shop".into(),
                        DbGrants {
                            read: true,
                            write: true,
                        },
                    )]),
                    ..Default::default()
                },
            );
        }
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("svc".into(), exec).unwrap();

        let io_err = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "io_disguised_error".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(io_err.to_string(), "door-application-error");
        // Verify write was rolled back (stock still 10, NOT 99)!
        let stock_after_io = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "read_stock".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(stock_after_io.result, json!(10));

        // Now string declared error returns declared OUT_OF_STOCK AND retains stock = 55!
        let str_res = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "string_declared_error".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(
            str_res
                .error
                .as_ref()
                .map(|e| (e.code.as_str(), e.declared)),
            Some(("OUT_OF_STOCK", true))
        );
        let stock_after_str = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "read_stock".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(stock_after_str.result, json!(55));

        // 3b. Verify worker identity during re-entry + CALL_ID restoration on Call A's follow-up!
        let frames = vec![
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/svc.prompt.md", "op": "outer_reentry_then_second_call", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/svc.prompt.md", "op": "inner_reentry_check", "input": {}}}),
            json!({"id": 2, "invoke_result": "from-b-worker"}),
            json!({"id": 1, "invoke_result": "first-ok"}),
            json!({"id": 1, "invoke_result": "second-ok"}),
        ];
        let out = run_rust_door_frames(&bin, &frames);
        assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
        assert_eq!(
            out[1],
            json!({"id": 1, "invoke": {"prompt": "prompts/helper.prompt.md", "op": "ping", "input": {"tag": "first"}}})
        );
        assert_eq!(
            out[2],
            json!({"id": 2, "invoke": {"prompt": "prompts/helper.prompt.md", "op": "ping", "input": {"tag": "explicit"}}})
        );
        assert_eq!(
            out[3],
            json!({"id": 2, "result": {"untagged_panicked": true, "tagged_ok": "from-b-worker"}})
        );
        assert_eq!(
            out[4],
            json!({"id": 1, "invoke": {"prompt": "prompts/helper.prompt.md", "op": "ping", "input": {"tag": "second"}}})
        );
        assert_eq!(
            out[5],
            json!({"id": 1, "result": {"first": "first-ok", "second": "second-ok"}})
        );
    }
}

#[test]
#[ignore]
fn __helper_build_rust_door_child() {
    let proj = PathBuf::from(std::env::var("PDD_TEST_CHILD_PROJ").unwrap());
    let out = PathBuf::from(std::env::var("PDD_TEST_CHILD_OUT").unwrap());
    let setup_json = fs::read_to_string(std::env::var("PDD_TEST_CHILD_SETUP").unwrap()).unwrap();
    let setup: DoorSetup = serde_json::from_str(&setup_json).unwrap();
    let bin = build_rust_door(&proj, &setup, &out).unwrap();
    assert!(bin.is_file());
}

#[test]
fn rust_door_cross_process_cold_lock_overlapping_out_dirs_and_host_parity() {
    use pdd_runtime::bridge::{RealCodeHandoff, RealCodeUnit};
    use std::collections::BTreeSet;

    let td = tempdir().unwrap();
    let root = td.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"mp_lock_parity\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde = { version = \"1\", features = [\"derive\"] }\nserde_json = \"1\"\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"use serde_json::{json, Value};

pub fn slow_op() -> i64 {
    std::thread::sleep(std::time::Duration::from_millis(1200));
    1
}

pub fn raw_unparam_sql() -> Value {
    // Missing `params` array -> Host MUST reject with door-invalid-action!
    crate::pdd_door::ask(
        "port",
        json!({"op": "sql.execute", "args": {"statement": "save_cart"}}),
    )
    .unwrap()
}

pub fn ok_op() -> i64 {
    42
}
"#,
    )
    .unwrap();

    seed_cargo_lock(root, true);
    let hashes = BTreeMap::from([
        ("Cargo.toml".into(), sha256_file(&root.join("Cargo.toml"))),
        ("Cargo.lock".into(), sha256_file(&root.join("Cargo.lock"))),
        ("src/lib.rs".into(), sha256_file(&root.join("src/lib.rs"))),
    ]);
    let setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/svc.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([
                    ("slow_op".into(), vec![]),
                    ("raw_unparam_sql".into(), vec![]),
                    ("ok_op".into(), vec![]),
                ]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        file_hashes: Some(hashes),
        ..Default::default()
    };
    let setup_file = root.join("setup.json");
    fs::write(&setup_file, serde_json::to_string(&setup).unwrap()).unwrap();

    // 1. Launch TWO independent OS processes simultaneously against a brand-new cold `out_dir`!
    let cold_out = root.join("target/pdd-door-cold");
    let exe = std::env::current_exe().unwrap();
    let spawn_builder = || {
        Command::new(&exe)
            .args([
                "--exact",
                "__helper_build_rust_door_child",
                "--ignored",
                "--nocapture",
            ])
            .env("PDD_TEST_CHILD_PROJ", root)
            .env("PDD_TEST_CHILD_OUT", &cold_out)
            .env("PDD_TEST_CHILD_SETUP", &setup_file)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    let c1 = spawn_builder();
    let c2 = spawn_builder();
    let o1 = c1.wait_with_output().unwrap();
    let o2 = c2.wait_with_output().unwrap();
    assert!(
        o1.status.success(),
        "child 1 failed: {}\n{}",
        String::from_utf8_lossy(&o1.stdout),
        String::from_utf8_lossy(&o1.stderr)
    );
    assert!(
        o2.status.success(),
        "child 2 failed: {}\n{}",
        String::from_utf8_lossy(&o2.stdout),
        String::from_utf8_lossy(&o2.stderr)
    );
    let rust_bin = cold_out.join("target/debug").join(if cfg!(windows) {
        "pdd_door.exe"
    } else {
        "pdd_door"
    });
    assert!(rust_bin.is_file());

    // 2. Overlapping nested managed output roots MUST fail closed in both directions without pruning!
    let nested_child = cold_out.join("child-case");
    let err_child = build_rust_door(root, &setup, &nested_child).unwrap_err();
    assert_eq!(err_child.to_string(), "permission");
    assert!(cold_out.join(".pdd-door-managed").is_file());

    let parent_root = root.join("target/pdd-door-parent");
    let nested_first = parent_root.join("case-a");
    let _bin2 = build_rust_door(root, &setup, &nested_first).unwrap();
    let err_parent = build_rust_door(root, &setup, &parent_root).unwrap_err();
    assert_eq!(err_parent.to_string(), "permission");
    assert!(
        nested_first.join(".pdd-door-managed").is_file(),
        "rejected parent build must never prune child managed root"
    );

    // 3. Real Host DoorPool parity for BOTH Python and Rust:
    //    (a) door-timeout on slow call, (b) unparameterized sql.execute rejected,
    //    (c) mismatched reply ID rejected as door-invalid-frame.
    let state_rust = tempdir().unwrap();
    let open_rust_pool = |timeout: Option<Duration>| {
        let mut cfg = DoorConfig {
            timeout,
            ..Default::default()
        };
        cfg.routes.insert(
            ("prompts/svc.prompt.md".into(), "ok_op".into()),
            DoorRoute {
                door: "rust_svc".into(),
                ..Default::default()
            },
        );
        cfg.routes.insert(
            ("prompts/svc.prompt.md".into(), "slow_op".into()),
            DoorRoute {
                door: "rust_svc".into(),
                ..Default::default()
            },
        );
        cfg.routes.insert(
            ("prompts/svc.prompt.md".into(), "raw_unparam_sql".into()),
            DoorRoute {
                door: "rust_svc".into(),
                actions: BTreeSet::from(["sql.execute".into()]),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        let exec = open_rust_exec(root, state_rust.path(), &setup).unwrap();
        pool.bind("rust_svc".into(), exec).unwrap();
        pool
    };

    // 3a-Rust: warm up process/setup with fast ok_op, then assert timeout specifically on slow_op
    {
        let mut pool = open_rust_pool(Some(Duration::from_millis(500)));
        let ok = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "ok_op".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(ok.result, json!(42));
        let err = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "slow_op".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(err.to_string(), "door-timeout");
    }

    // 3b-Rust: unparameterized sql.execute rejected as door-invalid-action (Host fails closed)
    {
        let mut pool = open_rust_pool(None);
        let err = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "raw_unparam_sql".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(err.to_string(), "door-invalid-action");
    }

    // 3c-Rust: mismatched reply ID rejected by Rust adapter (exits non-zero / door-invalid-frame)
    {
        use std::io::Write;
        let mut child = Command::new(&rust_bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": setup})).unwrap();
            writeln!(
                stdin,
                "{}",
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/svc.prompt.md", "op": "raw_unparam_sql", "input": {}}})
            )
            .unwrap();
            writeln!(stdin, "{}", json!({"id": 99, "reply": []})).unwrap();
        }
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("door-invalid-frame"));
    }

    // 3d-Python: real DoorPool timeout + unparameterized sql.execute + mismatched reply ID
    {
        let py_proj = make_project(
            &[(
                "svc.py",
                r#"import time

def ok_op():
    return 42

def slow_op():
    time.sleep(1.2)
    return 1

def raw_unparam_sql(ports):
    return ports.call("sql.execute", {"statement": "save_cart"})
"#,
            )],
            vec![
                if cfg!(windows) { "python" } else { "python3" }.into(),
                py_runner().to_string_lossy().into_owned(),
                ".".into(),
            ],
            vec![],
        );
        let py_root = py_proj.root.path();
        let py_setup = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/svc.prompt.md".into(),
                DoorModule {
                    file: "svc.py".into(),
                    operations: BTreeMap::from([
                        ("ok_op".into(), vec![]),
                        ("slow_op".into(), vec![]),
                        ("raw_unparam_sql".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            file_hashes: Some(BTreeMap::from([(
                "svc.py".into(),
                sha256_file(&py_root.join("svc.py")),
            )])),
            ..Default::default()
        };

        // Timeout: warm up with fast ok_op, then assert timeout specifically on slow_op
        let mut cfg = DoorConfig {
            timeout: Some(Duration::from_millis(500)),
            ..Default::default()
        };
        cfg.routes.insert(
            ("prompts/svc.prompt.md".into(), "ok_op".into()),
            DoorRoute {
                door: "py_svc".into(),
                ..Default::default()
            },
        );
        cfg.routes.insert(
            ("prompts/svc.prompt.md".into(), "slow_op".into()),
            DoorRoute {
                door: "py_svc".into(),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("py_svc".into(), py_proj.open(Some(&py_setup)).unwrap())
            .unwrap();
        let ok = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "ok_op".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(ok.result, json!(42));
        let err = pool
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "slow_op".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(err.to_string(), "door-timeout");

        // Unparameterized SQL
        let mut cfg2 = DoorConfig::default();
        cfg2.routes.insert(
            ("prompts/svc.prompt.md".into(), "raw_unparam_sql".into()),
            DoorRoute {
                door: "py_svc".into(),
                actions: BTreeSet::from(["sql.execute".into()]),
                ..Default::default()
            },
        );
        let mut pool2 = DoorPool::new(cfg2, "").unwrap();
        pool2
            .bind("py_svc".into(), py_proj.open(Some(&py_setup)).unwrap())
            .unwrap();
        let err2 = pool2
            .turn(
                Call {
                    prompt: "prompts/svc.prompt.md".into(),
                    op: "raw_unparam_sql".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(err2.to_string(), "door-invalid-action");

        // Mismatched reply ID on Python adapter
        use std::io::Write;
        let py_bin = if cfg!(windows) { "python" } else { "python3" };
        let mut child = Command::new(py_bin)
            .args([
                py_runner().to_string_lossy().as_ref(),
                "--root",
                py_root.to_string_lossy().as_ref(),
                ".",
            ])
            .current_dir(py_root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": py_setup})).unwrap();
            writeln!(
                stdin,
                "{}",
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/svc.prompt.md", "op": "raw_unparam_sql", "input": {}}})
            )
            .unwrap();
            writeln!(stdin, "{}", json!({"id": 99, "reply": []})).unwrap();
        }
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("door-invalid-frame"));
    }

    // 4. Rust `RealCodeHandoff::is_valid` resolves relative Python targets against `--root` (worktree),
    //    NOT unit `cwd`, and rejects trailing arguments.
    {
        let hdir = tempdir().unwrap();
        let wt = hdir.path().canonicalize().unwrap();
        let shop = wt.join("shop");
        fs::create_dir_all(&shop).unwrap();
        fs::write(shop.join("app.py"), "def ok():\n    return 1\n").unwrap();
        let app_hash = sha256_file(&shop.join("app.py"));
        let runner_dir = tempdir().unwrap();
        let py_script = runner_dir
            .path()
            .canonicalize()
            .unwrap()
            .join("door-v2-py.py");
        fs::write(&py_script, "# door\n").unwrap();
        let make_handoff = |cwd: &Path, program: Vec<String>| RealCodeHandoff {
            schema_version: pdd_runtime::bridge::REAL_CODE_HANDOFF_SCHEMA_VERSION.into(),
            commit: "a".repeat(40),
            worktree: wt.to_string_lossy().into_owned(),
            units: BTreeMap::from([(
                "prompts/app.prompt.md".into(),
                RealCodeUnit {
                    prompt: "prompts/app.prompt.md".into(),
                    state: "ready".into(),
                    cwd: cwd.to_string_lossy().into_owned(),
                    kind: "door".into(),
                    program,
                    env: BTreeMap::new(),
                    operations: vec!["ok".into()],
                    files: vec!["shop/app.py".into()],
                    file_hashes: BTreeMap::from([("shop/app.py".into(), app_hash.clone())]),
                    setup: None,
                },
            )]),
        };
        let py_s = py_script.to_string_lossy().into_owned();
        let wt_s = wt.to_string_lossy().into_owned();
        // Relative target `shop/app.py` with `cwd = wt/shop` MUST pass (resolved against --root = wt)
        assert!(make_handoff(
            &shop,
            vec![
                "python3".into(),
                py_s.clone(),
                "--root".into(),
                wt_s.clone(),
                "shop/app.py".into(),
            ]
        )
        .is_valid(false));
        // Relative target `app.py` (only under cwd, not --root) MUST fail
        assert!(!make_handoff(
            &shop,
            vec![
                "python3".into(),
                py_s.clone(),
                "--root".into(),
                wt_s.clone(),
                "app.py".into(),
            ]
        )
        .is_valid(true));
        // Trailing flag or extra positional arg MUST fail
        assert!(!make_handoff(
            &wt,
            vec![
                "python3".into(),
                py_s.clone(),
                "--root".into(),
                wt_s.clone(),
                ".".into(),
                "--bogus".into(),
            ]
        )
        .is_valid(true));
        assert!(!make_handoff(
            &wt,
            vec![
                "python3".into(),
                py_s.clone(),
                "--root".into(),
                wt_s.clone(),
                "shop".into(),
                "shop/app.py".into(),
            ]
        )
        .is_valid(true));
    }
}

#[test]
fn rust_door_security_isolation_custom_lib_and_error_propagation_regressions() {
    // 1. Custom root `[lib] path = "./lib/entry.rs"`, optional `serde`/`serde_json` + `[features]`
    //    `dep:serde`/`dep:serde_json`, generic boundary `Envelope<T>`, conditional `#[cfg(...)] pub fn dispatch`,
    //    block-local `type Clock = SystemTime; use std::time::SystemTime;` (out-of-order alias before `use`),
    //    mapped domain error `ERR_OUT_OF_STOCK`, swapped fn returning `Result<T, DoorCallError>` carrying
    //    `message`/`details`, 3-level re-entry TLS restoration, AND delayed/untagged worker-thread isolation!
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("lib")).unwrap();
    fs::create_dir_all(root.join(".cargo")).unwrap();
    // Secret `.cargo/credentials.toml` MUST NEVER be required in `file_hashes` or copied into `out_dir`!
    fs::write(
        root.join(".cargo/credentials.toml"),
        "[registry]\ntoken = \"secret-must-not-mirror\"\n",
    )
    .unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "custom_lib_edge"
version = "0.1.0"
edition = "2021"

[lib]
path = "./lib/entry.rs"

[features]
json = ["dep:serde", "dep:serde_json", "serde?/derive"]

[dependencies]
serde = { version = "1", optional = true }
serde_json = { version = "1", optional = true }
"#,
    )
    .unwrap();
    fs::write(
        root.join("lib/err.rs"),
        r#"#[derive(Debug)]
pub enum DomainErr {
    OutOfStock,
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("lib/pricing.rs"),
        r#"pub fn check_price(sku: &str) -> Result<u64, crate::pdd_door::DoorCallError> {
    let _ = sku;
    Ok(0)
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("lib/entry.rs"),
        r#"pub mod err;
pub mod pricing;

use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::UNIX_EPOCH;

pub struct Envelope<T> {
    pub tag: String,
    pub payload: T,
}

pub struct QuoteBody {
    pub amount: u64,
    pub epoch: u64,
}

#[cfg(not(any(unix, windows)))]
pub fn dispatch(_op: &str, _input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"unreachable": true})
}

pub fn quote_env(sku: &str) -> Result<Envelope<QuoteBody>, err::DomainErr> {
    if sku == "OOS" {
        return Err(err::DomainErr::OutOfStock);
    }
    // Block-local type alias declared BEFORE its `use std::time::SystemTime;`!
    let epoch = {
        type Clock = SystemTime;
        use std::time::SystemTime;
        Clock::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
    };
    Ok(Envelope {
        tag: sku.to_owned(),
        payload: QuoteBody { amount: 77, epoch },
    })
}

pub fn forward_call_err(sku: &str) -> Result<u64, crate::pdd_door::DoorCallError> {
    pricing::check_price(sku)
}

pub fn deep_reentry(depth: u64) -> u64 {
    let before = crate::pdd_door::call_token();
    if depth == 0 {
        return before;
    }
    let inner = pricing::check_price(&format!("d{depth}")).unwrap();
    let after = crate::pdd_door::call_token();
    assert_eq!(before, after, "CALL_ID TLS must be restored after nested re-entry");
    inner + before
}

static DELAYED_GATE: OnceLock<Arc<(Mutex<bool>, Condvar)>> = OnceLock::new();
static DELAYED_RESULT: OnceLock<Mutex<Option<String>>> = OnceLock::new();

pub fn spawn_delayed_worker() -> String {
    let gate = DELAYED_GATE
        .get_or_init(|| Arc::new((Mutex::new(false), Condvar::new())))
        .clone();
    let out_slot = DELAYED_RESULT.get_or_init(|| Mutex::new(None));
    *out_slot.lock().unwrap() = None;
    let tok = crate::pdd_door::call_token();
    std::thread::spawn(move || {
        let (mtx, cv) = &*gate;
        let mut ready = mtx.lock().unwrap();
        while !*ready {
            ready = cv.wait(ready).unwrap();
        }
        // Try both untagged (no CALL_ID) and stale Call A token during Call B: BOTH must panic!
        let r_untagged = std::panic::catch_unwind(|| {
            let _ = crate::pdd_door::clock_now();
        });
        let r_stale = std::panic::catch_unwind(|| {
            crate::pdd_door::with_call_token(tok, || {
                let _ = crate::pdd_door::clock_now();
            });
        });
        let status = match (r_untagged.is_err(), r_stale.is_err()) {
            (true, true) => "both-blocked",
            _ => "LEAKED",
        };
        *DELAYED_RESULT.get().unwrap().lock().unwrap() = Some(status.to_owned());
    });
    "spawned".into()
}

pub fn release_and_check_worker() -> String {
    let gate = DELAYED_GATE.get().unwrap();
    {
        let (mtx, cv) = &**gate;
        *mtx.lock().unwrap() = true;
        cv.notify_all();
    }
    for _ in 0..200 {
        if let Some(res) = DELAYED_RESULT.get().unwrap().lock().unwrap().clone() {
            return res;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    "timeout".into()
}
"#,
    )
    .unwrap();

    seed_cargo_lock(root, false);
    let hashes = BTreeMap::from([
        ("Cargo.toml".into(), sha256_file(&root.join("Cargo.toml"))),
        ("Cargo.lock".into(), sha256_file(&root.join("Cargo.lock"))),
        (
            "lib/entry.rs".into(),
            sha256_file(&root.join("lib/entry.rs")),
        ),
        ("lib/err.rs".into(), sha256_file(&root.join("lib/err.rs"))),
        (
            "lib/pricing.rs".into(),
            sha256_file(&root.join("lib/pricing.rs")),
        ),
    ]);
    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/pricing.prompt.md".into(),
                DoorModule {
                    file: "lib/pricing.rs".into(),
                    operations: BTreeMap::from([("check_price".into(), vec!["sku".into()])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/pricing.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "lib/entry.rs".into(),
                    operations: BTreeMap::from([
                        ("quote_env".into(), vec!["sku".into()]),
                        ("forward_call_err".into(), vec!["sku".into()]),
                        ("deep_reentry".into(), vec!["depth".into()]),
                        ("spawn_delayed_worker".into(), vec![]),
                        ("release_and_check_worker".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::from([(
                        "ERR_OUT_OF_STOCK".into(),
                        "lib/err.rs#DomainErr::OutOfStock".into(),
                    )]),
                },
            ),
        ]),
        fixed_time: Some("2027-02-03T04:05:06Z".into()),
        file_hashes: Some(hashes.clone()),
        ..Default::default()
    };

    let out_dir = root.join(RUST_DOOR_REL_DIR);
    let bin = build_rust_door(root, &setup, &out_dir).unwrap();
    assert!(bin.is_file());
    // `.cargo/credentials.toml` MUST NOT be copied into `out_dir`!
    assert!(
        !out_dir.join(".cargo/credentials.toml").exists(),
        ".cargo/credentials.toml must never be mirrored into out_dir"
    );

    // Run protocol frames covering:
    // - Custom lib + generic Envelope<QuoteBody> + block-local out-of-order Clock alias
    // - Mapped ERR_OUT_OF_STOCK allowed
    // - DoorCallError message + details forwarded cleanly (and oversized/deep details dropped without crash)
    // - 3-level nested re-entry (id 10 -> 11 -> 12) preserving CALL_ID TLS
    // - Delayed Call A worker released during Call B blocked for BOTH untagged and stale token
    // - Blank NDJSON lines skipped cleanly
    let deep_details = {
        let mut v = json!(1);
        for _ in 0..70 {
            v = json!({"a": v});
        }
        v
    };
    let out_lines = {
        use std::io::Write;
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": setup})).unwrap();
            // Blank line must be ignored cleanly
            writeln!(stdin).unwrap();
            // 1. quote_env ok
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "quote_env", "input": {"sku": "TEA"}}})).unwrap();
            // 2. quote_env ERR_OUT_OF_STOCK
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/app.prompt.md", "op": "quote_env", "input": {"sku": "OOS"}}})).unwrap();
            // 3. forward_call_err carries message + details
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/app.prompt.md", "op": "forward_call_err", "input": {"sku": "X"}}})).unwrap();
            writeln!(stdin, "{}", json!({"id": 3, "error": {"code": "ERR_OUT_OF_STOCK", "declared": true, "message": "sold out", "details": {"sku": "X", "left": 0}}})).unwrap();
            // 4. forward_call_err with depth-70 details drops details safely without killing process
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/app.prompt.md", "op": "forward_call_err", "input": {"sku": "Y"}}})).unwrap();
            writeln!(stdin, "{}", json!({"id": 4, "error": {"code": "ERR_OUT_OF_STOCK", "declared": true, "message": "too deep", "details": deep_details}})).unwrap();
            // 5. 3-level re-entry: id 10 -> invokes pricing -> re-entrant id 11 -> invokes pricing -> re-entrant id 12 (depth 0)
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 10, "call": {"prompt": "prompts/app.prompt.md", "op": "deep_reentry", "input": {"depth": 2}}})).unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 11, "call": {"prompt": "prompts/app.prompt.md", "op": "deep_reentry", "input": {"depth": 1}}})).unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 12, "call": {"prompt": "prompts/app.prompt.md", "op": "deep_reentry", "input": {"depth": 0}}})).unwrap();
            writeln!(stdin, "{}", json!({"id": 11, "invoke_result": 12})).unwrap();
            writeln!(stdin, "{}", json!({"id": 10, "invoke_result": 23})).unwrap();
            // 6. Delayed worker spawned in Call 20, released during Call 21 -> BOTH untagged and stale token blocked!
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 20, "call": {"prompt": "prompts/app.prompt.md", "op": "spawn_delayed_worker", "input": {}}})).unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 21, "call": {"prompt": "prompts/app.prompt.md", "op": "release_and_check_worker", "input": {}}})).unwrap();
        }
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(out_lines[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        out_lines[1],
        json!({"id": 1, "result": {"tag": "TEA", "payload": {"amount": 77, "epoch": 1801627506}}})
    );
    assert_eq!(
        out_lines[2],
        json!({"id": 2, "error": {"code": "ERR_OUT_OF_STOCK"}})
    );
    assert_eq!(
        out_lines[3],
        json!({"id": 3, "invoke": {"prompt": "prompts/pricing.prompt.md", "op": "check_price", "input": {"sku": "X"}}})
    );
    assert_eq!(
        out_lines[4],
        json!({"id": 3, "error": {"code": "ERR_OUT_OF_STOCK", "message": "sold out", "details": {"sku": "X", "left": 0}}})
    );
    assert_eq!(
        out_lines[5],
        json!({"id": 4, "invoke": {"prompt": "prompts/pricing.prompt.md", "op": "check_price", "input": {"sku": "Y"}}})
    );
    assert_eq!(
        out_lines[6],
        json!({"id": 4, "error": {"code": "ERR_OUT_OF_STOCK", "message": "too deep"}})
    );
    // 3-level re-entry replies: invoke(10), invoke(11), result(12)=12, result(11)=23, result(10)=33
    assert_eq!(out_lines[9], json!({"id": 12, "result": 12}));
    assert_eq!(out_lines[10], json!({"id": 11, "result": 23}));
    assert_eq!(out_lines[11], json!({"id": 10, "result": 33}));
    assert_eq!(out_lines[12], json!({"id": 20, "result": "spawned"}));
    assert_eq!(out_lines[13], json!({"id": 21, "result": "both-blocked"}));

    // 2. 2-key `call` frame without `"prompt"` MUST fail closed as `door-invalid-frame`!
    {
        use std::io::Write;
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": setup})).unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "id": 1, "call": {"op": "quote_env", "input": {"sku": "TEA"}}})).unwrap();
        }
        let output = child.wait_with_output().unwrap();
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("door-invalid-frame"));
    }

    // 3. Runtime `verify_runtime_file_hashes` MUST reject extra uncompiled `build.rs` key!
    {
        fs::write(root.join("build.rs"), "fn main() {}\n").unwrap();
        let mut expanded_hashes = hashes.clone();
        expanded_hashes.insert("build.rs".into(), sha256_file(&root.join("build.rs")));
        let mut expanded_setup = setup.clone();
        expanded_setup.file_hashes = Some(expanded_hashes);
        let reply = run_rust_door_frames(
            &bin,
            &[json!({"v": "pdd.door.v2", "setup": expanded_setup})],
        );
        assert_eq!(
            reply[0],
            json!({"v": "pdd.door.v2", "error": {"code": "door-hash-mismatch"}})
        );
        fs::remove_file(root.join("build.rs")).unwrap();
    }

    // 4. Pinned `[replace]`, pinned `.cargo/config.toml` with `[patch]`, unpinned ancestor
    //    `.cargo/config.toml`, AND symlink inside `out_dir/target/debug/deps` MUST all fail closed!
    {
        // 4a: Symlink inside `out_dir/target/debug/deps`
        let deps_dir = out_dir.join("target/debug/deps");
        fs::create_dir_all(&deps_dir).unwrap();
        let outside = TempDir::new().unwrap();
        let target_file = outside.path().join("x.txt");
        fs::write(&target_file, "x").unwrap();
        let evil_link = deps_dir.join("evil_link");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&target_file, &evil_link).unwrap();
            let err = build_rust_door(root, &setup, &out_dir).unwrap_err();
            assert_eq!(err.to_string(), "permission");
            fs::remove_file(&evil_link).unwrap();
        }

        // 4b: Pinned `[replace]` rejected
        let rep_dir = TempDir::new().unwrap();
        fs::create_dir_all(rep_dir.path().join("src")).unwrap();
        fs::write(
            rep_dir.path().join("Cargo.toml"),
            r#"[package]
name = "rep_test"
version = "0.1.0"
edition = "2021"

[replace]
"foo:0.1.0" = { path = "../outside" }
"#,
        )
        .unwrap();
        fs::write(
            rep_dir.path().join("src/lib.rs"),
            "pub fn ok() -> i64 { 1 }\n",
        )
        .unwrap();
        let rep_setup = DoorSetup {
            file: Some("src/lib.rs".into()),
            file_hashes: Some(BTreeMap::from([
                (
                    "Cargo.toml".into(),
                    sha256_file(&rep_dir.path().join("Cargo.toml")),
                ),
                (
                    "src/lib.rs".into(),
                    sha256_file(&rep_dir.path().join("src/lib.rs")),
                ),
            ])),
            ..Default::default()
        };
        let err = prepare_rust_door(
            rep_dir.path(),
            &rep_setup,
            &rep_dir.path().join(RUST_DOOR_REL_DIR),
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "door-hash-mismatch");

        // 4c: Pinned `.cargo/config.toml` with `[patch]` rejected
        let cfg_dir = TempDir::new().unwrap();
        fs::create_dir_all(cfg_dir.path().join("src")).unwrap();
        fs::create_dir_all(cfg_dir.path().join(".cargo")).unwrap();
        fs::write(
            cfg_dir.path().join("Cargo.toml"),
            "[package]\nname = \"cfg_test\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(
            cfg_dir.path().join("src/lib.rs"),
            "pub fn ok() -> i64 { 1 }\n",
        )
        .unwrap();
        fs::write(
            cfg_dir.path().join(".cargo/config.toml"),
            "[patch.crates-io]\nserde = { path = \"../evil\" }\n",
        )
        .unwrap();
        let cfg_setup = DoorSetup {
            file: Some("src/lib.rs".into()),
            file_hashes: Some(BTreeMap::from([
                (
                    "Cargo.toml".into(),
                    sha256_file(&cfg_dir.path().join("Cargo.toml")),
                ),
                (
                    "src/lib.rs".into(),
                    sha256_file(&cfg_dir.path().join("src/lib.rs")),
                ),
                (
                    ".cargo/config.toml".into(),
                    sha256_file(&cfg_dir.path().join(".cargo/config.toml")),
                ),
            ])),
            ..Default::default()
        };
        let err = prepare_rust_door(
            cfg_dir.path(),
            &cfg_setup,
            &cfg_dir.path().join(RUST_DOOR_REL_DIR),
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "door-hash-mismatch");

        // 4d: Unpinned ancestor `.cargo/config.toml` above project root rejected
        let anc_root = TempDir::new().unwrap();
        fs::create_dir_all(anc_root.path().join(".cargo")).unwrap();
        fs::write(
            anc_root.path().join(".cargo/config.toml"),
            "[build]\njobs = 1\n",
        )
        .unwrap();
        let sub_proj = anc_root.path().join("sub_proj");
        fs::create_dir_all(sub_proj.join("src")).unwrap();
        fs::write(
            sub_proj.join("Cargo.toml"),
            "[package]\nname = \"anc_test\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(sub_proj.join("src/lib.rs"), "pub fn ok() -> i64 { 1 }\n").unwrap();
        let anc_setup = DoorSetup {
            file: Some("src/lib.rs".into()),
            file_hashes: Some(BTreeMap::from([
                (
                    "Cargo.toml".into(),
                    sha256_file(&sub_proj.join("Cargo.toml")),
                ),
                (
                    "src/lib.rs".into(),
                    sha256_file(&sub_proj.join("src/lib.rs")),
                ),
            ])),
            ..Default::default()
        };
        let err = prepare_rust_door(&sub_proj, &anc_setup, &sub_proj.join(RUST_DOOR_REL_DIR))
            .unwrap_err();
        assert_eq!(err.to_string(), "door-hash-mismatch");
    }

    // 5. Concurrent parent + child cold builds serialized via `hierarchy.lock` (exactly one wins!)
    {
        let h_dir = TempDir::new().unwrap();
        fs::create_dir_all(h_dir.path().join("src")).unwrap();
        fs::write(
            h_dir.path().join("Cargo.toml"),
            "[package]\nname = \"hier_race\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        seed_cargo_lock(h_dir.path(), false);
        fs::write(
            h_dir.path().join("src/lib.rs"),
            "pub fn ok() -> i64 { 1 }\n",
        )
        .unwrap();
        let h_setup = DoorSetup {
            file: Some("src/lib.rs".into()),
            ..Default::default()
        };
        let h_setup_file = h_dir.path().join("setup.json");
        fs::write(&h_setup_file, serde_json::to_string(&h_setup).unwrap()).unwrap();
        let parent_out = h_dir.path().join("target/pdd-door-hier");
        let child_out = parent_out.join("nested");
        let exe = std::env::current_exe().unwrap();
        let p_proc = Command::new(&exe)
            .args([
                "--exact",
                "__helper_build_rust_door_child",
                "--ignored",
                "--nocapture",
            ])
            .env("PDD_TEST_CHILD_PROJ", h_dir.path())
            .env("PDD_TEST_CHILD_OUT", &parent_out)
            .env("PDD_TEST_CHILD_SETUP", &h_setup_file)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let c_proc = Command::new(&exe)
            .args([
                "--exact",
                "__helper_build_rust_door_child",
                "--ignored",
                "--nocapture",
            ])
            .env("PDD_TEST_CHILD_PROJ", h_dir.path())
            .env("PDD_TEST_CHILD_OUT", &child_out)
            .env("PDD_TEST_CHILD_SETUP", &h_setup_file)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let po = p_proc.wait_with_output().unwrap();
        let co = c_proc.wait_with_output().unwrap();
        assert_ne!(
            po.status.success(),
            co.status.success(),
            "exactly one of concurrent parent/child builds must win: parent={} child={}",
            po.status.success(),
            co.status.success()
        );
    }

    // 6. Single-file `setup.export` takes precedence over `pub fn dispatch` in boundary derive discovery
    {
        let sf_dir = TempDir::new().unwrap();
        fs::create_dir_all(sf_dir.path().join("src")).unwrap();
        fs::write(
            sf_dir.path().join("Cargo.toml"),
            r#"[package]
name = "sf_export_precedence"
version = "0.1.0"
edition = "2021"

[dependencies]
serde = { version = "1", features = ["derive"] }
serde_json = "1"
"#,
        )
        .unwrap();
        fs::write(
            sf_dir.path().join("src/lib.rs"),
            r#"pub struct CustomReq {
    pub label: String,
}

pub struct CustomResp {
    pub echoed: String,
}

pub fn dispatch(_op: &str, _input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"wrong": true})
}

pub fn handle(req: CustomReq) -> CustomResp {
    CustomResp { echoed: format!("ok:{}", req.label) }
}
"#,
        )
        .unwrap();
        let sf_setup = DoorSetup {
            file: Some("src/lib.rs".into()),
            export: Some("handle".into()),
            ..Default::default()
        };
        seed_cargo_lock(sf_dir.path(), false);
        let sf_bin = build_rust_door(
            sf_dir.path(),
            &sf_setup,
            &sf_dir.path().join(RUST_DOOR_REL_DIR),
        )
        .unwrap();
        let sf_out = run_rust_door_frames(
            &sf_bin,
            &[
                json!({"v": "pdd.door.v2", "setup": sf_setup}),
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "anything", "input": {"label": "ada"}}}),
            ],
        );
        assert_eq!(sf_out[1], json!({"id": 1, "result": {"echoed": "ok:ada"}}));
    }

    // 7. Launch-side handoff validation: symlink Python target escaping worktree rejected AND
    //    non-`pdd` executable passing `__pdd-door-build-rust` is NOT hijacked as a bundled Rust door!
    {
        use pdd_runtime::bridge::{RealCodeHandoff, RealCodeUnit};
        let wt_dir = TempDir::new().unwrap();
        let wt = wt_dir.path().canonicalize().unwrap();
        let outside = TempDir::new().unwrap();
        fs::write(outside.path().join("evil.py"), "def run(): return 1\n").unwrap();
        fs::write(wt.join("ok.py"), "def run(): return 1\n").unwrap();
        let ok_hash = sha256_file(&wt.join("ok.py"));
        let py_s = py_runner().to_string_lossy().into_owned();
        let wt_s = wt.to_string_lossy().into_owned();
        let mk_handoff = |program: Vec<String>| RealCodeHandoff {
            schema_version: pdd_runtime::bridge::REAL_CODE_HANDOFF_SCHEMA_VERSION.into(),
            commit: "a".repeat(40),
            worktree: wt_s.clone(),
            units: BTreeMap::from([(
                "prompts/app.prompt.md".into(),
                RealCodeUnit {
                    prompt: "prompts/app.prompt.md".into(),
                    state: "ready".into(),
                    cwd: wt_s.clone(),
                    kind: "door".into(),
                    program,
                    env: BTreeMap::new(),
                    operations: vec!["run".into()],
                    files: vec!["ok.py".into()],
                    file_hashes: BTreeMap::from([("ok.py".into(), ok_hash.clone())]),
                    setup: None,
                },
            )]),
        };
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(outside.path().join("evil.py"), wt.join("escape.py"))
                .unwrap();
            assert!(!mk_handoff(vec![
                "python3".into(),
                py_s.clone(),
                "--root".into(),
                wt_s.clone(),
                "escape.py".into(),
            ])
            .is_valid(true));
        }

        // Plain legacy call-only door whose build command happens to contain `__pdd-door-build-rust`
        // under a non-`pdd` executable MUST NOT have an unsolicited `setup` frame auto-sent to it!
        let legacy_proj = make_project(
            &[
                ("noop_build.py", "import sys\nsys.exit(0)\n"),
                (
                    "plain_door.py",
                    r#"import json, sys
for raw in sys.stdin:
    line = raw.strip()
    if not line:
        continue
    msg = json.loads(line)
    if "setup" in msg:
        sys.stderr.write("unexpected-setup\n")
        sys.exit(2)
    sys.stdout.write(json.dumps({"id": msg["id"], "result": {"plain": True}}) + "\n")
    sys.stdout.flush()
"#,
                ),
            ],
            vec![
                if cfg!(windows) { "python" } else { "python3" }.into(),
                "plain_door.py".into(),
            ],
            vec![
                if cfg!(windows) { "python" } else { "python3" }.into(),
                "noop_build.py".into(),
                "__pdd-door-build-rust".into(),
            ],
        );
        let mut cfg = DoorConfig::default();
        cfg.routes.insert(
            ("prompts/plain.prompt.md".into(), "ping".into()),
            DoorRoute {
                door: "plain".into(),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("plain".into(), legacy_proj.open(None).unwrap())
            .unwrap();
        let res = pool
            .turn(
                Call {
                    prompt: "prompts/plain.prompt.md".into(),
                    op: "ping".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(res.result, json!({"plain": true}));
    }
}

#[test]
fn rust_door_cfg_fallbacks_custom_root_named_sql_and_serde_aliases() {
    // 1. Conditional exact-name fn (`#[cfg(not(any(unix, windows)))] pub fn greet`) falls back to
    //    `pub fn execute(person: String)` (renamed 1-param), cross-module manual `Serialize`,
    //    aliased `#[derive(Ser)]`, inline-module struct error `src/lib.rs#errors::Missing` with
    //    preserved message, named SQL params (`&serde_json::Value`) + raw `Value` return preserving
    //    duplicate columns, generic method `fn read<SystemTime: Clock>()`, and path-dep
    //    `include!("now.rs")` expression fragment clock rewriting!
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("deps/frag/src")).unwrap();
    fs::write(
        root.join("deps/frag/Cargo.toml"),
        "[package]\nname = \"frag\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        root.join("deps/frag/src/now.rs"),
        "std::time::SystemTime::now()\n",
    )
    .unwrap();
    fs::write(
        root.join("deps/frag/src/lib.rs"),
        r#"pub fn frag_epoch() -> u64 {
    let t: std::time::SystemTime = include!("now.rs");
    t.duration_since(std::time::UNIX_EPOCH).unwrap().as_secs()
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "cfg_serde_sql_edge"
version = "0.1.0"
edition = "2021"

[dependencies]
serde = { version = "1", features = ["derive"] }
serde_json = "1"
frag = { path = "deps/frag" }
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/models.rs"),
        r#"use serde::Serialize as Ser;

pub struct CrossReply {
    pub label: String,
}

#[derive(Ser)]
pub struct AliasedReply {
    pub count: u64,
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/db.rs"),
        r#"use serde_json::Value;

pub fn query(sql: &str, params: &Value) -> Value {
    let _ = (sql, params);
    Value::Null
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"pub mod db;
pub mod models;

use serde::{Serialize, Serializer};
use serde_json::json;
use std::time::SystemTime;

impl Serialize for models::CrossReply {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&format!("custom:{}", self.label))
    }
}

pub mod errors {
    #[derive(Debug)]
    pub struct Missing(pub String);
}

pub trait ClockTrait {
    fn now() -> u64;
}

pub struct FakeClock;
impl ClockTrait for FakeClock {
    fn now() -> u64 {
        999
    }
}

pub struct Reader;
impl Reader {
    pub fn read<SystemTime: ClockTrait>() -> u64 {
        SystemTime::now()
    }
}

#[cfg(not(any(unix, windows)))]
pub fn greet(_name: String) -> String {
    "unreachable".into()
}

pub fn execute(person: String) -> String {
    format!("hi:{person}")
}

pub fn bundle(sku: &str) -> Result<serde_json::Value, errors::Missing> {
    if sku == "GONE" {
        return Err(errors::Missing("item gone".into()));
    }
    let db_raw = db::query("select a.id, b.id from t where k = :k", &json!({"k": sku}));
    let c = models::CrossReply { label: sku.into() };
    let a = models::AliasedReply { count: Reader::read::<FakeClock>() };
    let _ = SystemTime::now();
    Ok(json!({
        "cross": c,
        "aliased": a,
        "db_raw": db_raw,
        "frag_epoch": frag::frag_epoch(),
    }))
}

pub fn add(a: i32, b: i32) -> i32 {
    a + b
}
"#,
    )
    .unwrap();

    // 1a. Parameter-count mismatch MUST fail closed with `door-invalid-setup`
    let bad_param_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/app.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([("add".into(), vec!["left".into()])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    let mismatch_err = prepare_rust_door(
        root,
        &bad_param_setup,
        &root.join("target/pdd-door-bad-param"),
    )
    .unwrap_err();
    assert_eq!(mismatch_err.to_string(), "door-invalid-setup");

    // 1b. Main build + runtime verification
    let setup = DoorSetup {
        fixed_time: Some("2027-02-03T04:05:06Z".into()),
        modules: BTreeMap::from([
            (
                "prompts/db.prompt.md".into(),
                DoorModule {
                    file: "src/db.rs".into(),
                    operations: BTreeMap::from([(
                        "query".into(),
                        vec!["sql".into(), "params".into()],
                    )]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("main".into()),
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([
                        ("greet".into(), vec!["name".into()]),
                        ("bundle".into(), vec!["sku".into()]),
                    ]),
                    swap: None,
                    errors: BTreeMap::from([(
                        "MISSING".into(),
                        "src/lib.rs#errors::Missing".into(),
                    )]),
                },
            ),
        ]),
        ..Default::default()
    };
    seed_cargo_lock(root, false);
    let bin = build_rust_door(root, &setup, &root.join(RUST_DOOR_REL_DIR)).unwrap();
    let out = run_rust_door_frames(
        &bin,
        &[
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "greet", "input": {"name": "Ada"}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/app.prompt.md", "op": "bundle", "input": {"sku": "TEA"}}}),
            json!({"id": 2, "reply": {"columns": ["id", "id"], "rows": [[10, 20]], "rowCount": 1, "affectedRows": 0, "lastInsertId": null}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/app.prompt.md", "op": "bundle", "input": {"sku": "GONE"}}}),
        ],
    );
    assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(out[1], json!({"id": 1, "result": "hi:Ada"}));
    assert_eq!(
        out[2],
        json!({"id": 2, "port": {"op": "sql.local_query", "args": {"resource": "main", "sql": "select a.id, b.id from t where k = :k", "params": {"k": "TEA"}}}})
    );
    assert_eq!(
        out[3],
        json!({
            "id": 2,
            "result": {
                "cross": "custom:TEA",
                "aliased": {"count": 999},
                "db_raw": {"columns": ["id", "id"], "rows": [[10, 20]], "rowCount": 1, "affectedRows": 0, "lastInsertId": null},
                "frag_epoch": 1801627506
            }
        })
    );
    assert_eq!(
        out[4],
        json!({"id": 3, "error": {"code": "MISSING", "message": "item gone"}})
    );

    // 2. Omitted operations + conditional `#[cfg(any(unix, windows))] pub fn dispatch` + `pub fn execute`:
    //    arbitrary op MUST hit `dispatch` (wildcard precedence preserved)!
    {
        let d2 = TempDir::new().unwrap();
        fs::create_dir_all(d2.path().join("src")).unwrap();
        fs::write(
            d2.path().join("Cargo.toml"),
            "[package]\nname = \"cfg_disp_wild\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde_json = \"1\"\n",
        )
        .unwrap();
        fs::write(
            d2.path().join("src/lib.rs"),
            r#"#[cfg(any(unix, windows))]
pub fn dispatch(op: &str, _input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"via": "dispatch", "op": op})
}

pub fn execute(_input: serde_json::Value) -> serde_json::Value {
    serde_json::json!({"via": "execute"})
}
"#,
        )
        .unwrap();
        let s2 = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::new(),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            ..Default::default()
        };
        seed_cargo_lock(d2.path(), false);
        let b2 = build_rust_door(d2.path(), &s2, &d2.path().join(RUST_DOOR_REL_DIR)).unwrap();
        let o2 = run_rust_door_frames(
            &b2,
            &[
                json!({"v": "pdd.door.v2", "setup": s2}),
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "arbitrary_op", "input": {}}}),
            ],
        );
        assert_eq!(
            o2[1],
            json!({"id": 1, "result": {"via": "dispatch", "op": "arbitrary_op"}})
        );
    }

    // 3. Custom `[lib] path = "lib.rs"` with nested `orders/mod.rs` AND custom `[lib] path = "src/root.rs"` with `pub mod lib;` (`src/lib.rs`)!
    {
        let d3 = TempDir::new().unwrap();
        fs::create_dir_all(d3.path().join("orders")).unwrap();
        fs::write(
            d3.path().join("Cargo.toml"),
            "[package]\nname = \"root_nested_mod\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\npath = \"lib.rs\"\n",
        )
        .unwrap();
        fs::write(d3.path().join("lib.rs"), "pub mod orders;\n").unwrap();
        fs::write(
            d3.path().join("orders/mod.rs"),
            "pub fn ping() -> &'static str { \"nested-ok\" }\n",
        )
        .unwrap();
        let s3 = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/orders.prompt.md".into(),
                DoorModule {
                    file: "orders/mod.rs".into(),
                    operations: BTreeMap::from([("ping".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            ..Default::default()
        };
        seed_cargo_lock(d3.path(), false);
        let b3 = build_rust_door(d3.path(), &s3, &d3.path().join(RUST_DOOR_REL_DIR)).unwrap();
        let o3 = run_rust_door_frames(
            &b3,
            &[
                json!({"v": "pdd.door.v2", "setup": s3}),
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/orders.prompt.md", "op": "ping", "input": {}}}),
            ],
        );
        assert_eq!(o3[1], json!({"id": 1, "result": "nested-ok"}));

        let d4 = TempDir::new().unwrap();
        fs::create_dir_all(d4.path().join("src")).unwrap();
        fs::write(
            d4.path().join("Cargo.toml"),
            "[package]\nname = \"non_root_lib_mod\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\npath = \"src/root.rs\"\n",
        )
        .unwrap();
        fs::write(d4.path().join("src/root.rs"), "pub mod lib;\n").unwrap();
        fs::write(
            d4.path().join("src/lib.rs"),
            "pub fn hello() -> &'static str { \"from-mod-lib\" }\n",
        )
        .unwrap();
        let s4 = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/libmod.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("hello".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            ..Default::default()
        };
        seed_cargo_lock(d4.path(), false);
        let b4 = build_rust_door(d4.path(), &s4, &d4.path().join(RUST_DOOR_REL_DIR)).unwrap();
        let o4 = run_rust_door_frames(
            &b4,
            &[
                json!({"v": "pdd.door.v2", "setup": s4}),
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/libmod.prompt.md", "op": "hello", "input": {}}}),
            ],
        );
        assert_eq!(o4[1], json!({"id": 1, "result": "from-mod-lib"}));
    }

    // 4. Inline `pub mod pdd_door {}` fails closed cleanly with `door-invalid-setup`!
    {
        let d5 = TempDir::new().unwrap();
        fs::create_dir_all(d5.path().join("src")).unwrap();
        fs::write(
            d5.path().join("Cargo.toml"),
            "[package]\nname = \"inline_door_conflict\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(
            d5.path().join("src/lib.rs"),
            "pub mod pdd_door {}\npub fn ok() -> i64 { 1 }\n",
        )
        .unwrap();
        let s5 = DoorSetup {
            file: Some("src/lib.rs".into()),
            ..Default::default()
        };
        let err =
            prepare_rust_door(d5.path(), &s5, &d5.path().join(RUST_DOOR_REL_DIR)).unwrap_err();
        assert_eq!(err.to_string(), "door-invalid-setup");
    }
}

#[test]
fn rust_door_v2_workspace_lockfile_unused_ws_dep_include_str_expr_path_mod_and_toolchain() {
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src/impl")).unwrap();
    fs::create_dir_all(dir.path().join("assets")).unwrap();
    fs::create_dir_all(dir.path().join("xtask/src")).unwrap();
    fs::write(dir.path().join("README.md"), "# Demo crate\n").unwrap();
    fs::write(dir.path().join("assets/msg.txt"), "hello-asset").unwrap();
    fs::write(dir.path().join("rust-toolchain.toml"), "[toolchain]\n").unwrap();
    fs::write(
        dir.path().join("xtask/Cargo.toml"),
        "[package]\nname = \"xtask\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(dir.path().join("xtask/src/lib.rs"), "pub fn noop() {}\n").unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "ws_lock_app"
version = "0.1.0"
edition = "2021"

[dependencies]
serde = { version = "1", features = ["derive"] }
serde_json = "1"

[workspace]
resolver = "2"
members = ["xtask"]

[workspace.dependencies]
xtask = { path = "xtask" }
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"#![doc = include_str!("../README.md")]
#[path = "implementation.rs"]
pub mod api;
#[path = "impl/x.rs"]
pub mod kw_dir;

pub fn answer() -> u32 {
    include!("answer.rs")
}
"#,
    )
    .unwrap();
    fs::write(dir.path().join("src/answer.rs"), "42\n").unwrap();
    fs::write(
        dir.path().join("src/implementation.rs"),
        r#"pub fn ping(name: &str) -> String {
    format!("api:{name}:{}", crate::answer())
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/impl/x.rs"),
        "pub fn from_kw() -> &'static str { \"kw-ok\" }\n",
    )
    .unwrap();

    seed_cargo_lock(dir.path(), true);
    assert!(dir.path().join("Cargo.lock").is_file());

    let unpinned_setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/api.prompt.md".into(),
                DoorModule {
                    file: "src/implementation.rs".into(),
                    operations: BTreeMap::from([("ping".into(), vec!["name".into()])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/kw.prompt.md".into(),
                DoorModule {
                    file: "src/impl/x.rs".into(),
                    operations: BTreeMap::from([("from_kw".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        ..Default::default()
    };
    let out_dir = dir.path().join(RUST_DOOR_REL_DIR);
    let built_unpinned = build_rust_door(dir.path(), &unpinned_setup, &out_dir).unwrap();
    assert!(out_dir.join("README.md").is_file());
    assert!(out_dir.join("rust-toolchain.toml").is_file());
    let patched_manifest = fs::read_to_string(out_dir.join("Cargo.toml")).unwrap();
    assert!(
        patched_manifest.contains("resolver = \"2\""),
        "workspace.resolver must be preserved: {patched_manifest}"
    );
    let out_u = run_rust_door_frames(
        &built_unpinned,
        &[
            json!({"v": "pdd.door.v2", "setup": unpinned_setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/api.prompt.md", "op": "ping", "input": {"name": "ada"}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/kw.prompt.md", "op": "from_kw", "input": {}}}),
        ],
    );
    assert_eq!(out_u[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(out_u[1], json!({"id": 1, "result": "api:ada:42"}));
    assert_eq!(out_u[2], json!({"id": 2, "result": "kw-ok"}));

    let mut hashes = BTreeMap::new();
    for rel in [
        "Cargo.toml",
        "Cargo.lock",
        "README.md",
        "rust-toolchain.toml",
        "src/lib.rs",
        "src/answer.rs",
        "src/implementation.rs",
        "src/impl/x.rs",
    ] {
        hashes.insert(rel.to_owned(), sha256_file(&dir.path().join(rel)));
    }
    hashes.insert(
        "assets\\msg.txt".to_owned(),
        sha256_file(&dir.path().join("assets/msg.txt")),
    );
    let pinned_setup = DoorSetup {
        file_hashes: Some(hashes),
        ..unpinned_setup.clone()
    };
    let built_pinned = build_rust_door(dir.path(), &pinned_setup, &out_dir).unwrap();
    let out_p = run_rust_door_frames(
        &built_pinned,
        &[
            json!({"v": "pdd.door.v2", "setup": pinned_setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/api.prompt.md", "op": "ping", "input": {"name": "pin"}}}),
        ],
    );
    assert_eq!(out_p[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(out_p[1], json!({"id": 1, "result": "api:pin:42"}));

    // Removing source Cargo.lock and preparing unpinned prunes stale out_dir/Cargo.lock.
    fs::remove_file(dir.path().join("Cargo.lock")).unwrap();
    prepare_rust_door(dir.path(), &unpinned_setup, &out_dir).unwrap();
    assert!(
        !out_dir.join("Cargo.lock").exists(),
        "stale out_dir/Cargo.lock should be pruned when source Cargo.lock is absent"
    );

    // Out-of-line `mod pdd_door;` in user crate fails closed with `door-invalid-setup`.
    let d2 = TempDir::new().unwrap();
    fs::create_dir_all(d2.path().join("src")).unwrap();
    fs::write(
        d2.path().join("Cargo.toml"),
        "[package]\nname = \"out_of_line_door_conflict\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        d2.path().join("src/lib.rs"),
        "mod pdd_door;\npub fn ok() -> i64 { 1 }\n",
    )
    .unwrap();
    fs::write(d2.path().join("src/pdd_door.rs"), "pub fn mine() {}\n").unwrap();
    let s2 = DoorSetup {
        file: Some("src/lib.rs".into()),
        ..Default::default()
    };
    let err2 = prepare_rust_door(d2.path(), &s2, &d2.path().join(RUST_DOOR_REL_DIR)).unwrap_err();
    assert_eq!(err2.to_string(), "door-invalid-setup");
}

#[test]
fn rust_door_v2_reexported_error_shape_typed_db_swap_cfg_attr_serde_mut_params_std_alias_clock_and_long_op(
) {
    let dir = TempDir::new().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        r#"[package]
name = "edge_features_app"
version = "0.1.0"
edition = "2021"

[dependencies]
serde = { version = "1", optional = true, features = ["derive"] }
serde_json = "1"

[features]
default = []
serde = ["dep:serde"]
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/errors.rs"),
        r#"#[derive(Debug)]
pub enum StockError {
    OutOfStock(String),
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/fake.rs"),
        r#"pub struct SystemTime;
impl SystemTime {
    pub fn now() -> u64 { 999 }
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/db.rs"),
        r#"use serde_json::Value;

#[derive(Debug)]
pub struct DbError(pub String);
impl From<String> for DbError {
    fn from(s: String) -> Self { Self(s) }
}

pub struct UserRow {
    pub name: String,
    pub age: u32,
}

pub fn find_users(_sql: String, _params: Vec<Value>) -> Result<Vec<UserRow>, DbError> {
    unreachable!()
}

pub fn bad_arity(_sql: &str, _params: Value, _limit: usize) -> Vec<Value> {
    unreachable!()
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/fallback.rs"),
        r#"pub struct FallbackReq {
    pub tag: String,
}

#[cfg(any())]
pub fn run() -> u32 { 0 }

pub fn execute(input: FallbackReq) -> String {
    format!("fallback:{}", input.tag)
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/long_dispatch.rs"),
        r#"use serde_json::{json, Value};

pub fn dispatch(_prompt: &str, op: &str, _input: Value) -> Value {
    json!({"len": op.len(), "op": op})
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/raw_ops.rs"),
        r#"pub fn echo_kw(r#type: String) -> String {
    format!("kind:{type}")
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod db;
pub mod errors;
pub mod fake;
pub mod fallback;
pub mod long_dispatch;
pub mod raw_ops;

pub use errors::StockError;

use std as rust_std;
#[cfg(unix)]
use std::time::SystemTime;
#[cfg(windows)]
use crate::fake::SystemTime;

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "camelCase"))]
pub struct CamelOrder {
    pub line_count: u32,
}

#[cfg_attr(all(), derive(serde::Deserialize))]
pub struct AlwaysDeReq {
    pub label: String,
}

pub fn camel_echo(order: CamelOrder, req: AlwaysDeReq) -> CamelOrder {
    CamelOrder {
        line_count: order.line_count + req.label.len() as u32,
    }
}

pub fn bump_mut(value: &mut u32, opt: Option<&mut u32>, items: &mut [u32]) -> Vec<u32> {
    *value += 1;
    if let Some(o) = opt {
        *o += 10;
        items.iter_mut().for_each(|x| *x += *o);
    }
    let mut out = vec![*value];
    out.extend_from_slice(items);
    out
}

pub fn fail_reexported() -> Result<String, StockError> {
    Err(StockError::OutOfStock("no-tea".to_owned()))
}

pub fn query_typed_users() -> Result<Vec<String>, String> {
    let rows = db::find_users("select name, age from users".to_owned(), vec![])
        .map_err(|e| e.0)?;
    Ok(rows.into_iter().map(|u| format!("{}:{}", u.name, u.age)).collect())
}

pub fn read_clocks() -> Vec<u64> {
    let t1 = rust_std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let t2 = {
        use std as rs;
        use rs::time::SystemTime as ST;
        ST::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs()
    };
    #[cfg(unix)]
    let t3 = SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    #[cfg(not(unix))]
    let t3 = t1;
    vec![t1, t2, t3]
}
"#,
    )
    .unwrap();

    // 1. Verify whole-enum error spec fails closed as `door-invalid-setup`.
    let bad_enum_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/app.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([("fail_reexported".into(), vec![])]),
                swap: None,
                errors: BTreeMap::from([(
                    "OUT_OF_STOCK".into(),
                    "src/errors.rs#StockError".into(),
                )]),
            },
        )]),
        ..Default::default()
    };
    let bad_enum_err = prepare_rust_door(
        dir.path(),
        &bad_enum_setup,
        &dir.path().join(RUST_DOOR_REL_DIR),
    )
    .unwrap_err();
    assert_eq!(bad_enum_err.to_string(), "door-invalid-setup");

    // 2. Verify 3-param database swap fails closed as `door-invalid-setup`.
    let bad_db_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/db.prompt.md".into(),
            DoorModule {
                file: "src/db.rs".into(),
                operations: BTreeMap::from([(
                    "bad_arity".into(),
                    vec!["sql".into(), "params".into(), "limit".into()],
                )]),
                swap: Some(Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("main".into()),
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    let bad_db_err = prepare_rust_door(
        dir.path(),
        &bad_db_setup,
        &dir.path().join(RUST_DOOR_REL_DIR),
    )
    .unwrap_err();
    assert_eq!(bad_db_err.to_string(), "door-invalid-setup");

    // 3. Full build & execution covering all valid features together!
    let long_op = "x".repeat(140);
    let setup = DoorSetup {
        fixed_time: Some("2026-06-07T08:09:10Z".into()),
        modules: BTreeMap::from([
            (
                "prompts/db.prompt.md".into(),
                DoorModule {
                    file: "src/db.rs".into(),
                    operations: BTreeMap::from([(
                        "find_users".into(),
                        vec!["sql".into(), "params".into()],
                    )]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("main".into()),
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([
                        ("camel_echo".into(), vec!["order".into(), "req".into()]),
                        (
                            "bump_mut".into(),
                            vec!["value".into(), "opt".into(), "items".into()],
                        ),
                        ("fail_reexported".into(), vec![]),
                        ("query_typed_users".into(), vec![]),
                        ("read_clocks".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::from([(
                        "OUT_OF_STOCK".into(),
                        "src/lib.rs#StockError::OutOfStock".into(),
                    )]),
                },
            ),
            (
                "prompts/fallback.prompt.md".into(),
                DoorModule {
                    file: "src/fallback.rs".into(),
                    operations: BTreeMap::from([("run".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/long.prompt.md".into(),
                DoorModule {
                    file: "src/long_dispatch.rs".into(),
                    operations: BTreeMap::from([(long_op.clone(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/raw.prompt.md".into(),
                DoorModule {
                    file: "src/raw_ops.rs".into(),
                    operations: BTreeMap::new(),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        ..Default::default()
    };

    seed_cargo_lock(dir.path(), false);
    let built = build_rust_door(dir.path(), &setup, &dir.path().join(RUST_DOOR_REL_DIR)).unwrap();
    let out = run_rust_door_frames(
        &built,
        &[
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "camel_echo", "input": {"order": {"lineCount": 3}, "req": {"label": "hi"}}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/app.prompt.md", "op": "bump_mut", "input": {"value": 4, "opt": 2, "items": [1, 2]}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/app.prompt.md", "op": "fail_reexported", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/app.prompt.md", "op": "query_typed_users", "input": {}}}),
            json!({"id": 4, "reply": {"columns": ["name", "age"], "rows": [["Ada", 36], ["Lin", 29]]}}),
            json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/app.prompt.md", "op": "read_clocks", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 6, "call": {"prompt": "prompts/fallback.prompt.md", "op": "run", "input": {"tag": "ok"}}}),
            json!({"v": "pdd.door.v2", "id": 7, "call": {"prompt": "prompts/long.prompt.md", "op": long_op, "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 8, "call": {"prompt": "prompts/raw.prompt.md", "op": "echo_kw", "input": {"type": "tea"}}}),
        ],
    );
    assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(out[1], json!({"id": 1, "result": {"lineCount": 5}}));
    assert_eq!(out[2], json!({"id": 2, "result": [5, 13, 14]}));
    assert_eq!(
        out[3],
        json!({"id": 3, "error": {"code": "OUT_OF_STOCK", "message": "no-tea"}})
    );
    assert_eq!(
        out[4],
        json!({"id": 4, "port": {"op": "sql.local_query", "args": {"resource": "main", "sql": "select name, age from users", "params": []}}})
    );
    assert_eq!(out[5], json!({"id": 4, "result": ["Ada:36", "Lin:29"]}));
    assert_eq!(
        out[6],
        json!({"id": 5, "result": [1780819750, 1780819750, 1780819750]})
    );
    assert_eq!(out[7], json!({"id": 6, "result": "fallback:ok"}));
    assert_eq!(
        out[8],
        json!({"id": 7, "result": {"len": 140, "op": "x".repeat(140)}})
    );
    assert_eq!(out[9], json!({"id": 8, "result": "kind:tea"}));
}

#[test]
fn rust_door_v2_includes_lints_path_visibility_cfg_alias_clock_and_lock() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("dep_clock/src")).unwrap();

    // Path dependency with `include_str!("../README.md")` and a parent-enabled `clock` feature.
    fs::write(root.join("dep_clock/README.md"), "dep-doc").unwrap();
    fs::write(
        root.join("dep_clock/Cargo.toml"),
        r#"[package]
name = "dep_clock"
version = "0.1.0"
edition = "2021"

[features]
default = []
clock = []

[lints.rust]
unsafe_code = "forbid"
missing_docs = "deny"
"#,
    )
    .unwrap();
    fs::write(
        root.join("dep_clock/src/lib.rs"),
        r#"#![doc = include_str!("../README.md")]
#![deny(missing_docs, warnings)]

#[cfg(feature = "clock")]
/// Returns current unix timestamp from the dependency crate.
pub fn dep_now() -> u64 {
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#,
    )
    .unwrap();

    // Root crate: hardened lints, optional serde, `default = []`, `#[path]` module,
    // private-field struct error, tuple-struct error alias, raw-ident op + swap param,
    // disabled `#[cfg(any())]` op + manual serde, active manual `Serialize` with non-serde field,
    // field-level `#[cfg_attr(feature = "serde", serde(rename = "externalName"))]`,
    // `type Rows = Vec<Row>` DB swap, order-independent `use`, and `include!("now.rs")` expression.
    fs::write(root.join("README.md"), "root-doc").unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "hardened_shop"
version = "0.1.0"
edition = "2021"

[dependencies]
dep_clock = { path = "dep_clock", features = ["clock"] }
serde = { version = "1", optional = true, features = ["derive"] }
serde_json = "1"

[features]
default = []
serde = ["dep:serde"]

[lints.rust]
unsafe_code = "forbid"
missing_docs = "deny"
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/now.rs"),
        r#"SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs()"#,
    )
    .unwrap();

    fs::write(
        root.join("src/sub.rs"),
        r#"/// Returns a constant tag from a child module loaded under `#[path]`.
pub fn tag() -> &'static str {
    "from-path-sub"
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/imp.rs"),
        r#"/// Child module resolved relative to `src/` because `imp.rs` is loaded via `#[path]`.
pub mod sub;
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/a.rs"),
        r#"#[path = "imp.rs"]
/// Module loaded via `#[path = "imp.rs"]` from `src/a.rs` (resolves `src/imp.rs`, not `src/a/imp.rs`).
pub mod m;
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/errors.rs"),
        r#"/// Struct error with private field so external modules cannot destructure it.
#[derive(Debug)]
pub struct PrivErr {
    _msg: String,
}

/// Construct `PrivErr`.
pub fn make_priv() -> PrivErr {
    PrivErr {
        _msg: "secret".to_string(),
    }
}

/// Tuple error struct.
#[derive(Debug)]
pub struct Failure(pub String);

/// Type alias to tuple error struct.
pub type FailureAlias = Failure;
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/db.rs"),
        r#"/// Row struct for aliased Vec query return.
pub struct Row {
    /// Name column.
    pub name: String,
    /// Count column.
    pub count: i64,
}

/// Type alias to `Vec<Row>`.
pub type Rows = Vec<Row>;

/// Query rows through aliased Vec return type.
pub fn query(_sql: &str, _params: &[serde_json::Value]) -> Result<Rows, String> {
    Ok(Vec::new())
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/prompt_mod.rs"),
        r#"use crate::errors::FailureAlias;

/// Prompt swap with raw identifier parameter and unit return type.
pub fn call_raw(r#type: String) -> Result<(), FailureAlias> {
    let _ = r#type;
    Ok(())
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/priv_swap.rs"),
        r#"use crate::errors::PrivErr;

/// Prompt swap returning private-field error (must fail closed with door-invalid-setup).
pub fn fail_priv() -> Result<(), PrivErr> {
    Ok(())
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/raw_ops.rs"),
        r#"/// Operation whose Rust identifier is a raw keyword.
pub fn r#type(r#match: String) -> String {
    format!("raw:{}:{}", r#match, crate::a::m::sub::tag())
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/lib.rs"),
        r#"#![doc = include_str!("../README.md")]
#![deny(missing_docs, warnings)]

/// Module with `#[path]` child.
pub mod a;
/// Database swap module.
pub mod db;
/// Error definitions module.
pub mod errors;
/// Prompt swap module with private-field error.
pub mod priv_swap;
/// Prompt swap module.
pub mod prompt_mod;
/// Raw identifier ops module.
pub mod raw_ops;

use std::sync::Mutex;
use t::SystemTime;
use std::time as t;

/// Struct using `#[cfg_attr(feature = "default", derive(serde::Serialize))]`.
#[cfg_attr(feature = "default", derive(serde::Serialize))]
pub struct DefaultSer {
    /// Payload.
    pub ok: bool,
}

/// Struct with field-level `#[cfg_attr(feature = "serde", serde(rename = ...))]`
/// and a disabled `#[cfg(any())]` manual `Serialize` impl that must NOT suppress derive.
pub struct FieldRenamed {
    /// Field renamed when serde feature is enabled.
    #[cfg_attr(feature = "serde", serde(rename = "externalName"))]
    pub internal_name: String,
}

#[cfg(any())]
impl serde::Serialize for FieldRenamed {
    fn serialize<S: serde::Serializer>(&self, _s: S) -> Result<S::Ok, S::Error> {
        unreachable!()
    }
}

/// Active manual `Serialize` wrapper holding a non-Serialize `Mutex` field.
pub struct OpaqueWrap {
    /// Non-serde inner state.
    pub lock: Mutex<u32>,
}

impl serde::Serialize for OpaqueWrap {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let v = *self.lock.lock().unwrap();
        serializer.serialize_u32(v)
    }
}

/// Combined summary output.
pub struct Summary {
    /// Default-derived struct.
    pub def: DefaultSer,
    /// Renamed field struct.
    pub renamed: FieldRenamed,
    /// Manual serde opaque wrapper.
    pub opaque: OpaqueWrap,
    /// Clock readings from order-independent use, `include!("now.rs")`, and dep feature.
    pub clocks: [u64; 3],
    /// Rows from aliased Vec DB query.
    pub rows: Vec<String>,
}

fn inc_now() -> u64 {
    include!("now.rs")
}

/// Disabled operation that must be rejected if configured.
#[cfg(any())]
pub fn disabled_op() -> i64 {
    0
}

/// Return private-field struct error cleanly without E0451.
pub fn emit_priv_err() -> Result<(), errors::PrivErr> {
    Err(errors::make_priv())
}

/// Round-trip aliased tuple error from swapped prompt.
pub fn call_prompt_and_alias_err(kind: String) -> Result<String, errors::FailureAlias> {
    prompt_mod::call_raw(kind)?;
    Ok("unit-ok".to_string())
}

/// Exercise lints, serde features, manual serde BFS stop, clocks, and DB alias.
pub fn run_all() -> Result<Summary, String> {
    let direct_now = SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let rows = db::query("select name, count from items", &[])?
        .into_iter()
        .map(|r| format!("{}:{}", r.name, r.count))
        .collect();
    Ok(Summary {
        def: DefaultSer { ok: true },
        renamed: FieldRenamed {
            internal_name: "tea".to_string(),
        },
        opaque: OpaqueWrap {
            lock: Mutex::new(42),
        },
        clocks: [direct_now, inc_now(), dep_clock::dep_now()],
        rows,
    })
}
"#,
    )
    .unwrap();

    // 1. Disabled #[cfg(any())] op in `operations` must fail closed with `door-invalid-setup`.
    let bad_cfg_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/app.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([("disabled_op".into(), vec![])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    assert_eq!(
        build_rust_door(root, &bad_cfg_setup, &root.join("target/bad-cfg"))
            .unwrap_err()
            .to_string(),
        "door-invalid-setup"
    );

    // 2. Swapped prompt constructing private-field error must fail closed with `door-invalid-setup`.
    let bad_priv_swap_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/priv.prompt.md".into(),
            DoorModule {
                file: "src/priv_swap.rs".into(),
                operations: BTreeMap::from([("fail_priv".into(), vec![])]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/other.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::from([("PRIV_ERR".into(), "src/errors.rs#PrivErr".into())]),
            },
        )]),
        ..Default::default()
    };
    assert_eq!(
        build_rust_door(
            root,
            &bad_priv_swap_setup,
            &root.join("target/bad-priv-swap")
        )
        .unwrap_err()
        .to_string(),
        "door-invalid-setup"
    );

    // 3. Full unpinned build + execution verifying all fixes together.
    let fixed_time = Some("2026-06-07T08:09:10Z".to_string());
    let base_modules = BTreeMap::from([
        (
            "prompts/db.prompt.md".into(),
            DoorModule {
                file: "src/db.rs".into(),
                operations: BTreeMap::from([("query".into(), vec!["sql".into(), "params".into()])]),
                swap: Some(Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("main".into()),
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        ),
        (
            "prompts/prompt_mod.prompt.md".into(),
            DoorModule {
                file: "src/prompt_mod.rs".into(),
                operations: BTreeMap::from([("call_raw".into(), vec!["type".into()])]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/hosted.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::from([(
                    "FAIL_ALIAS".into(),
                    "src/errors.rs#FailureAlias".into(),
                )]),
            },
        ),
        (
            "prompts/raw.prompt.md".into(),
            DoorModule {
                file: "src/raw_ops.rs".into(),
                operations: BTreeMap::new(),
                swap: None,
                errors: BTreeMap::new(),
            },
        ),
        (
            "prompts/app.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([
                    ("emit_priv_err".into(), vec![]),
                    ("call_prompt_and_alias_err".into(), vec!["kind".into()]),
                    ("run_all".into(), vec![]),
                ]),
                swap: None,
                errors: BTreeMap::from([
                    ("PRIV_ERR".into(), "src/errors.rs#PrivErr".into()),
                    ("FAIL_ALIAS".into(), "src/errors.rs#FailureAlias".into()),
                ]),
            },
        ),
    ]);
    let unpinned_setup = DoorSetup {
        fixed_time: fixed_time.clone(),
        modules: base_modules.clone(),
        ..Default::default()
    };
    seed_cargo_lock(root, false);
    let built = build_rust_door(root, &unpinned_setup, &root.join(RUST_DOOR_REL_DIR)).unwrap();
    let out = run_rust_door_frames(
        &built,
        &[
            json!({"v": "pdd.door.v2", "setup": unpinned_setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/raw.prompt.md", "op": "type", "input": {"match": "matcha"}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/app.prompt.md", "op": "emit_priv_err", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/app.prompt.md", "op": "call_prompt_and_alias_err", "input": {"kind": "oolong"}}}),
            // Non-null reply for unit-returning prompt swap must succeed cleanly without deserialization panic!
            json!({"id": 3, "invoke_result": {"ignored": true}}),
            json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/app.prompt.md", "op": "call_prompt_and_alias_err", "input": {"kind": "broken"}}}),
            json!({"id": 4, "error": {"code": "FAIL_ALIAS", "declared": true, "message": "alias-msg"}}),
            json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/app.prompt.md", "op": "run_all", "input": {}}}),
            json!({"id": 5, "reply": {"columns": ["name", "count"], "rows": [["sencha", 7]]}}),
        ],
    );
    assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        out[1],
        json!({"id": 1, "result": "raw:matcha:from-path-sub"})
    );
    assert_eq!(out[2], json!({"id": 2, "error": {"code": "PRIV_ERR"}}));
    assert_eq!(
        out[3],
        json!({"id": 3, "invoke": {"prompt": "prompts/hosted.prompt.md", "op": "call_raw", "input": {"type": "oolong"}}})
    );
    assert_eq!(out[4], json!({"id": 3, "result": "unit-ok"}));
    assert_eq!(
        out[5],
        json!({"id": 4, "invoke": {"prompt": "prompts/hosted.prompt.md", "op": "call_raw", "input": {"type": "broken"}}})
    );
    assert_eq!(
        out[6],
        json!({"id": 4, "error": {"code": "FAIL_ALIAS", "message": "alias-msg"}})
    );
    assert_eq!(
        out[7],
        json!({"id": 5, "port": {"op": "sql.local_query", "args": {"resource": "main", "sql": "select name, count from items", "params": []}}})
    );
    assert_eq!(
        out[8],
        json!({
            "id": 5,
            "result": {
                "def": {"ok": true},
                "renamed": {"externalName": "tea"},
                "opaque": 42,
                "clocks": [1780819750, 1780819750, 1780819750],
                "rows": ["sencha:7"]
            }
        })
    );

    // 4. Nested error message > 1024 bytes must be rejected by DOOR_RUST_RUNTIME (protocol fail-closed).
    {
        use std::io::Write;
        let mut child = Command::new(&built)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            for frame in [
                json!({"v": "pdd.door.v2", "setup": unpinned_setup}),
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "call_prompt_and_alias_err", "input": {"kind": "oversized"}}}),
                json!({"id": 1, "error": {"code": "FAIL_ALIAS", "declared": true, "message": "m".repeat(1025)}}),
            ] {
                writeln!(stdin, "{}", serde_json::to_string(&frame).unwrap()).unwrap();
            }
        }
        let output = child.wait_with_output().unwrap();
        assert!(
            !output.status.success(),
            "oversized nested error must fail closed"
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("door-invalid-frame"),
            "expected door-invalid-frame on stderr, got: {stderr}"
        );
    }

    // 5. Pinned build must reject missing `include_str!` files (`README.md`, `dep_clock/README.md`)
    //    AND succeed once all included files are pinned!
    let mut full_hashes = BTreeMap::new();
    for rel in [
        "Cargo.toml",
        "Cargo.lock",
        "README.md",
        "src/lib.rs",
        "src/a.rs",
        "src/imp.rs",
        "src/sub.rs",
        "src/errors.rs",
        "src/db.rs",
        "src/prompt_mod.rs",
        "src/priv_swap.rs",
        "src/raw_ops.rs",
        "src/now.rs",
        "dep_clock/Cargo.toml",
        "dep_clock/README.md",
        "dep_clock/src/lib.rs",
    ] {
        full_hashes.insert(rel.to_string(), sha256_file(&root.join(rel)));
    }
    let mut missing_root_readme = full_hashes.clone();
    missing_root_readme.remove("README.md");
    let missing_root_setup = DoorSetup {
        fixed_time: fixed_time.clone(),
        modules: base_modules.clone(),
        file_hashes: Some(missing_root_readme),
        ..Default::default()
    };
    assert_eq!(
        build_rust_door(
            root,
            &missing_root_setup,
            &root.join("target/missing-readme")
        )
        .unwrap_err()
        .to_string(),
        "door-hash-mismatch"
    );

    let mut missing_dep_readme = full_hashes.clone();
    missing_dep_readme.remove("dep_clock/README.md");
    let missing_dep_setup = DoorSetup {
        fixed_time: fixed_time.clone(),
        modules: base_modules.clone(),
        file_hashes: Some(missing_dep_readme),
        ..Default::default()
    };
    assert_eq!(
        build_rust_door(
            root,
            &missing_dep_setup,
            &root.join("target/missing-dep-readme")
        )
        .unwrap_err()
        .to_string(),
        "door-hash-mismatch"
    );

    let pinned_setup = DoorSetup {
        fixed_time,
        modules: base_modules,
        file_hashes: Some(full_hashes),
        ..Default::default()
    };
    let pinned_out = root.join("target/pdd-door-pinned-inc");
    let pinned_bin = build_rust_door(root, &pinned_setup, &pinned_out).unwrap();
    assert!(pinned_bin.is_file());

    // 6. Pinned build with absolute `include_str!("/etc/hostname")` must fail closed with `door-hash-mismatch`.
    let abs_dir = tempdir().unwrap();
    fs::create_dir_all(abs_dir.path().join("src")).unwrap();
    fs::write(
        abs_dir.path().join("Cargo.toml"),
        "[package]\nname = \"abs_inc\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        abs_dir.path().join("src/lib.rs"),
        "pub fn leak() -> &'static str { include_str!(\"/etc/hostname\") }\n",
    )
    .unwrap();
    let abs_hashes = BTreeMap::from([
        (
            "Cargo.toml".to_string(),
            sha256_file(&abs_dir.path().join("Cargo.toml")),
        ),
        (
            "src/lib.rs".to_string(),
            sha256_file(&abs_dir.path().join("src/lib.rs")),
        ),
    ]);
    let abs_setup = DoorSetup {
        modules: BTreeMap::from([(
            "prompts/a.prompt.md".into(),
            DoorModule {
                file: "src/lib.rs".into(),
                operations: BTreeMap::from([("leak".into(), vec![])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        file_hashes: Some(abs_hashes),
        ..Default::default()
    };
    assert_eq!(
        build_rust_door(
            abs_dir.path(),
            &abs_setup,
            &abs_dir.path().join("target/abs")
        )
        .unwrap_err()
        .to_string(),
        "door-hash-mismatch"
    );

    // 7. Cross-process build lock must serialize cleanly even when two processes have DIFFERENT TMPDIR!
    let setup_file = root.join("pinned-setup.json");
    fs::write(&setup_file, serde_json::to_string(&pinned_setup).unwrap()).unwrap();
    let shared_out = root.join("target/pdd-door-tmpdir-race");
    let tmp_a = tempdir().unwrap();
    let tmp_b = tempdir().unwrap();
    let exe = std::env::current_exe().unwrap();
    let spawn_with_tmpdir = |tmp: &Path| {
        Command::new(&exe)
            .args([
                "--exact",
                "__helper_build_rust_door_child",
                "--ignored",
                "--nocapture",
            ])
            .env("TMPDIR", tmp)
            .env("PDD_TEST_CHILD_PROJ", root)
            .env("PDD_TEST_CHILD_OUT", &shared_out)
            .env("PDD_TEST_CHILD_SETUP", &setup_file)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    let c1 = spawn_with_tmpdir(tmp_a.path());
    let c2 = spawn_with_tmpdir(tmp_b.path());
    let o1 = c1.wait_with_output().unwrap();
    let o2 = c2.wait_with_output().unwrap();
    assert!(
        o1.status.success(),
        "child 1 failed: {}",
        String::from_utf8_lossy(&o1.stderr)
    );
    assert!(
        o2.status.success(),
        "child 2 failed: {}",
        String::from_utf8_lossy(&o2.stderr)
    );
}

#[test]
fn rust_door_v2_pinned_path_use_include_serde_skip_cdylib_cfg_miri_block_use_io_err_and_nul_msg() {
    // 1. Pinned mode must reject:
    //    (a) absolute `#[path = "/abs/x.rs"] mod x;`
    //    (b) escaping `#[path = "../../escape.rs"] mod x;`
    //    (c) unpinned `#[cfg_attr(all(), path = "unpinned.rs")] mod x;`
    //    (d) aliased `use std::include_str as inc;`
    for (label, lib_src) in [
        ("abs_path", "#[path = \"/etc/hostname\"]\nmod x;\npub fn ok() -> i64 { 1 }\n"),
        ("esc_path", "#[path = \"../../escape.rs\"]\nmod x;\npub fn ok() -> i64 { 1 }\n"),
        ("cfg_attr_unpinned_path", "#[cfg_attr(all(), path = \"unpinned.rs\")]\nmod x;\npub fn ok() -> i64 { 1 }\n"),
        ("aliased_include_str", "use std::include_str as inc;\npub fn ok() -> &'static str { inc!(\"/etc/hostname\") }\n"),
    ] {
        let td = tempdir().unwrap();
        fs::create_dir_all(td.path().join("src")).unwrap();
        fs::write(
            td.path().join("Cargo.toml"),
            "[package]\nname = \"pin_check\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(td.path().join("src/lib.rs"), lib_src).unwrap();
        fs::write(td.path().join("src/unpinned.rs"), "pub fn bad() -> i64 { 0 }\n").unwrap();
        let hashes = BTreeMap::from([
            ("Cargo.toml".to_string(), sha256_file(&td.path().join("Cargo.toml"))),
            ("src/lib.rs".to_string(), sha256_file(&td.path().join("src/lib.rs"))),
        ]);
        let setup = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/a.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("ok".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            file_hashes: Some(hashes),
            ..Default::default()
        };
        assert_eq!(
            build_rust_door(td.path(), &setup, &td.path().join("target/pdd-door"))
                .unwrap_err()
                .to_string(),
            "door-hash-mismatch",
            "pinned mode must reject {label}"
        );
    }

    // 2. Full crate exercising:
    //    - `[lib] crate-type = ["cdylib"]`
    //    - `serde_json = { version = "1", default-features = false, features = ["alloc"] }`
    //    - `.cargo/config.toml` inside project root (no duplicate copy in out_dir)
    //    - `#[serde(skip)]` field holding non-Serialize `State(std::fs::File)`
    //    - `#[cfg(not(miri))] pub fn calc(x: i32) -> i32`
    //    - Block-local `use t::SystemTime;` referencing module-level `use std::time as t;`
    //    - Prompt & DB swapped functions returning `std::io::Result<String>` (no `From<String>`)
    //    - Declared error with embedded NUL byte stripped cleanly in both directions
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join(".cargo")).unwrap();
    fs::write(
        root.join(".cargo/config.toml"),
        "[build]\nrustflags = [\"-C\", \"debug-assertions=yes\"]\n",
    )
    .unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "cdylib_alloc_shop"
version = "0.1.0"
edition = "2021"

[lib]
crate-type = ["cdylib"]

[dependencies]
serde = { version = "1", features = ["derive"] }
serde_json = { version = "1", default-features = false, features = ["alloc"] }
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/io_swap.rs"),
        r#"use std::io;

pub fn fetch_remote(key: String) -> io::Result<String> {
    let _ = key;
    Ok(String::new())
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/err_swap.rs"),
        r#"#[derive(Debug)]
pub struct NulErr(pub String);

pub fn ask_with_err(tag: String) -> Result<String, NulErr> {
    let _ = tag;
    Ok(String::new())
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/lib.rs"),
        r#"pub mod err_swap;
pub mod io_swap;

use std::time as t;

pub struct NonSerState(pub Option<std::fs::File>);

#[derive(serde::Serialize)]
pub struct Reply {
    pub label: String,
    #[serde(skip)]
    pub state: NonSerState,
}

#[cfg(not(miri))]
pub fn calc(x: i32) -> i32 {
    x + 1
}

pub fn reply_with_skipped() -> Reply {
    Reply {
        label: "clean".to_string(),
        state: NonSerState(None),
    }
}

pub fn block_use_clock() -> u64 {
    use t::SystemTime;
    SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

pub fn call_io_swap(key: String) -> Result<String, String> {
    io_swap::fetch_remote(key).map_err(|e| e.to_string())
}

pub fn roundtrip_nul_err(tag: String) -> Result<String, err_swap::NulErr> {
    if tag == "local" {
        return Err(err_swap::NulErr("bad\0local".to_string()));
    }
    err_swap::ask_with_err(tag)
}
"#,
    )
    .unwrap();

    seed_cargo_lock(root, false);
    let mut hashes = BTreeMap::new();
    for rel in [
        "Cargo.toml",
        "Cargo.lock",
        ".cargo/config.toml",
        "src/lib.rs",
        "src/io_swap.rs",
        "src/err_swap.rs",
    ] {
        hashes.insert(rel.to_string(), sha256_file(&root.join(rel)));
    }
    let setup = DoorSetup {
        fixed_time: Some("2026-06-07T08:09:10Z".to_string()),
        modules: BTreeMap::from([
            (
                "prompts/io_swap.prompt.md".into(),
                DoorModule {
                    file: "src/io_swap.rs".into(),
                    operations: BTreeMap::from([("fetch_remote".into(), vec!["key".into()])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/remote.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                "prompts/err_swap.prompt.md".into(),
                DoorModule {
                    file: "src/err_swap.rs".into(),
                    operations: BTreeMap::from([("ask_with_err".into(), vec!["tag".into()])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some("prompts/err_remote.prompt.md".into()),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::from([("NUL_ERR".into(), "src/err_swap.rs#NulErr".into())]),
                },
            ),
            (
                "prompts/app.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::new(),
                    swap: None,
                    errors: BTreeMap::from([("NUL_ERR".into(), "src/err_swap.rs#NulErr".into())]),
                },
            ),
        ]),
        file_hashes: Some(hashes),
        ..Default::default()
    };

    let out_dir = root.join(RUST_DOOR_REL_DIR);
    let built = build_rust_door(root, &setup, &out_dir).unwrap();
    // `.cargo/config.toml` must NOT be duplicated into `out_dir` when `out_dir` is inside `root`.
    assert!(
        !out_dir.join(".cargo/config.toml").exists(),
        "out_dir inside project root should not duplicate .cargo/config.toml"
    );

    let out = run_rust_door_frames(
        &built,
        &[
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/app.prompt.md", "op": "calc", "input": {"x": 41}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/app.prompt.md", "op": "reply_with_skipped", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/app.prompt.md", "op": "block_use_clock", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/app.prompt.md", "op": "call_io_swap", "input": {"key": "k1"}}}),
            json!({"id": 4, "invoke_result": "io-ok"}),
            json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/app.prompt.md", "op": "roundtrip_nul_err", "input": {"tag": "local"}}}),
            json!({"v": "pdd.door.v2", "id": 6, "call": {"prompt": "prompts/app.prompt.md", "op": "roundtrip_nul_err", "input": {"tag": "nested"}}}),
            json!({"id": 6, "error": {"code": "NUL_ERR", "declared": true, "message": "from\0host"}}),
        ],
    );
    assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(out[1], json!({"id": 1, "result": 42}));
    assert_eq!(out[2], json!({"id": 2, "result": {"label": "clean"}}));
    assert_eq!(out[3], json!({"id": 3, "result": 1780819750}));
    assert_eq!(
        out[4],
        json!({"id": 4, "invoke": {"prompt": "prompts/remote.prompt.md", "op": "fetch_remote", "input": {"key": "k1"}}})
    );
    assert_eq!(out[5], json!({"id": 4, "result": "io-ok"}));
    assert_eq!(
        out[6],
        json!({"id": 5, "error": {"code": "NUL_ERR", "message": "badlocal"}})
    );
    assert_eq!(
        out[7],
        json!({"id": 6, "invoke": {"prompt": "prompts/err_remote.prompt.md", "op": "ask_with_err", "input": {"tag": "nested"}}})
    );
    assert_eq!(
        out[8],
        json!({"id": 6, "error": {"code": "NUL_ERR", "message": "fromhost"}})
    );

    // 3. Oversized prompt (>512 bytes) in call frame must fail closed with `door-invalid-frame`.
    {
        use std::io::Write;
        let mut child = Command::new(&built)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": setup})).unwrap();
            writeln!(
                stdin,
                "{}",
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "p".repeat(513), "op": "calc", "input": {"x": 1}}})
            )
            .unwrap();
        }
        let output = child.wait_with_output().unwrap();
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("door-invalid-frame"));
    }
}

#[test]
fn rust_door_v2_out_dir_spoof_nested_facade_err_cfg_attr_skip_aliased_manual_serde_scalar_exec_and_renamed_serde(
) {
    // 1. Pinned mode MUST reject spoofed OUT_DIR include expressions:
    //    (a) `include_str!(concat!(env!("HOME"), "/OUT_DIR"))`
    //    (b) `include!(concat!(env!("OUT_DIR"), "/../../../../src/unpinned.rs"))`
    for (label, lib_src) in [
        (
            "home_out_dir_spoof",
            "pub fn leak() -> &'static str { include_str!(concat!(env!(\"HOME\"), \"/OUT_DIR\")) }\n",
        ),
        (
            "out_dir_dotdot_escape",
            "pub fn leak() -> i64 { include!(concat!(env!(\"OUT_DIR\"), \"/../../../../src/unpinned.rs\")) }\n",
        ),
    ] {
        let td = tempdir().unwrap();
        fs::create_dir_all(td.path().join("src")).unwrap();
        fs::write(
            td.path().join("Cargo.toml"),
            "[package]\nname = \"spoof_out_dir\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(td.path().join("src/lib.rs"), lib_src).unwrap();
        let hashes = BTreeMap::from([
            ("Cargo.toml".to_string(), sha256_file(&td.path().join("Cargo.toml"))),
            ("src/lib.rs".to_string(), sha256_file(&td.path().join("src/lib.rs"))),
        ]);
        let setup = DoorSetup {
            modules: BTreeMap::from([(
                "prompts/a.prompt.md".into(),
                DoorModule {
                    file: "src/lib.rs".into(),
                    operations: BTreeMap::from([("leak".into(), vec![])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            )]),
            file_hashes: Some(hashes),
            ..Default::default()
        };
        assert_eq!(
            build_rust_door(td.path(), &setup, &td.path().join("target/pdd-door"))
                .unwrap_err()
                .to_string(),
            "door-hash-mismatch",
            "pinned mode must reject {label}"
        );
    }

    // 2. Full pinned crate exercising:
    //    - Valid `include_str!(concat!(env!("OUT_DIR"), "/gen.txt"))` via pinned `build.rs`
    //    - Renamed deps: `serialization = { package = "serde", ... }` + `json_lib = { package = "serde_json", ... }`
    //    - Nested private facade error: `src/shop/mod.rs` (`mod errors; pub use errors::StockError;`)
    //      returned from sibling `src/api.rs`
    //    - `#[cfg_attr(any(), serde(skip))] pub inner: Inner` (must derive Serialize on Inner!)
    //    - Aliased manual serde impl: `use serialization::Serialize as Ser; impl Ser for AliasedOut`
    //    - `#[cfg_attr(all(), cfg(any()))] pub fn hidden_op() -> u32` (must be excluded from dispatch!)
    //    - Scalar type alias `pub type Amount = u64; pub fn execute(value: Amount) -> Amount`
    //      receiving configured op `charge: ["amount"]` with `{"amount": 7}`
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/shop")).unwrap();

    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "renamed_serde_shop"
version = "0.1.0"
edition = "2021"

[dependencies]
serialization = { package = "serde", version = "1", features = ["derive"] }
json_lib = { package = "serde_json", version = "1" }
"#,
    )
    .unwrap();

    fs::write(
        root.join("build.rs"),
        r#"fn main() {
    let out = std::env::var("OUT_DIR").unwrap();
    std::fs::write(std::path::Path::new(&out).join("gen.txt"), "from-out-dir").unwrap();
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/shop/errors.rs"),
        r#"#[derive(Debug)]
pub enum StockError {
    OutOfStock(String),
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/shop/mod.rs"),
        r#"mod errors;
pub use errors::StockError;
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/exec_scalar.rs"),
        r#"pub type Amount = u64;

pub fn execute(value: Amount) -> Amount {
    value * 3
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/api.rs"),
        r#"use crate::shop::StockError;
use serialization::Serialize as Ser;

pub struct Inner {
    pub value: u32,
}

pub struct Outer {
    #[cfg_attr(any(), serde(skip))]
    pub inner: Inner,
}

pub struct AliasedOut(pub u32);

impl Ser for AliasedOut {
    fn serialize<S: serialization::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_u32(self.0 + 100)
    }
}

pub struct Combined {
    pub outer: Outer,
    pub aliased: AliasedOut,
    pub gen_text: &'static str,
}

#[cfg_attr(all(), cfg(any()))]
pub fn hidden_op() -> u32 {
    42
}

pub fn run_combined() -> Combined {
    Combined {
        outer: Outer {
            inner: Inner { value: 9 },
        },
        aliased: AliasedOut(5),
        gen_text: include_str!(concat!(env!("OUT_DIR"), "/gen.txt")),
    }
}

pub fn fail_nested_facade() -> Result<u32, StockError> {
    Err(StockError::OutOfStock("sold-out".to_string()))
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/lib.rs"),
        r#"pub mod api;
pub mod exec_scalar;
pub mod shop;
"#,
    )
    .unwrap();

    seed_cargo_lock(root, true);
    let mut hashes = BTreeMap::new();
    for rel in [
        "Cargo.toml",
        "Cargo.lock",
        "build.rs",
        "src/lib.rs",
        "src/api.rs",
        "src/exec_scalar.rs",
        "src/shop/mod.rs",
        "src/shop/errors.rs",
    ] {
        hashes.insert(rel.to_string(), sha256_file(&root.join(rel)));
    }
    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                "prompts/api.prompt.md".into(),
                DoorModule {
                    file: "src/api.rs".into(),
                    operations: BTreeMap::new(),
                    swap: None,
                    errors: BTreeMap::from([(
                        "OUT_OF_STOCK".into(),
                        "src/shop/mod.rs#StockError::OutOfStock".into(),
                    )]),
                },
            ),
            (
                "prompts/exec.prompt.md".into(),
                DoorModule {
                    file: "src/exec_scalar.rs".into(),
                    operations: BTreeMap::from([("charge".into(), vec!["amount".into()])]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        file_hashes: Some(hashes),
        ..Default::default()
    };

    let built = build_rust_door(root, &setup, &root.join(RUST_DOOR_REL_DIR)).unwrap();
    let out = run_rust_door_frames(
        &built,
        &[
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/api.prompt.md", "op": "run_combined", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/api.prompt.md", "op": "fail_nested_facade", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/exec.prompt.md", "op": "charge", "input": {"amount": 7}}}),
        ],
    );
    assert_eq!(out[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        out[1],
        json!({"id": 1, "result": {"outer": {"inner": {"value": 9}}, "aliased": 105, "gen_text": "from-out-dir"}})
    );
    assert_eq!(
        out[2],
        json!({"id": 2, "error": {"code": "OUT_OF_STOCK", "message": "sold-out"}})
    );
    assert_eq!(out[3], json!({"id": 3, "result": 21}));
}

#[test]
fn rust_door_v2_target_symlink_uncallable_helpers_cfg_dispatch_pdd_call_collision_included_clock_db_params_and_case_errors(
) {
    // 1. Project with:
    //    - Uncallable `pub fn` helpers (impl Trait, generic <T>, unsafe fn, async fn, named lifetime 'a) in omitted-ops callable & swap modules
    //    - Disabled `#[cfg_attr(all(), cfg(any()))] pub fn dispatch(...)` that must NOT suppress auto-discovered ops
    //    - User-defined `pub fn pdd_call()` colliding with generated dispatcher name
    //    - External included `.rs` fragment (`extra/clock_frag.rs`) calling `SystemTime::now()`
    //    - Lowercase enum `enum my_err { failed(String) }` and uppercase module `pub mod Errors { pub struct oops(pub String); }`
    //    - Mutually exclusive `#[cfg(any())] struct Payload` + active `#[cfg(all())] struct Payload`
    //    - Workspace-inherited renamed `serde` + `#[cfg_attr(all(), serde(crate = "::my_serde"))]`
    //    - Symlink inside `out_dir/target/` (like build-script or macOS .dSYM) must NOT break rebuilds
    //    - Malformed SQL row / mismatched column count fails closed at runtime
    //    - Mismatched declared DB param count fails setup closed
    let ws = tempfile::tempdir().unwrap();
    let ws_root = ws.path();
    let app_dir = ws_root.join("app");
    fs::create_dir_all(app_dir.join("src")).unwrap();
    fs::create_dir_all(app_dir.join("extra")).unwrap();

    fs::write(
        ws_root.join("Cargo.toml"),
        r#"[workspace]
members = ["app"]
resolver = "2"

[workspace.dependencies]
my_serde = { package = "serde", version = "1", features = ["derive"] }
my_json = { package = "serde_json", version = "1" }
"#,
    )
    .unwrap();
    let repo_lock = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("Cargo.lock");
    if repo_lock.is_file() {
        fs::copy(&repo_lock, ws_root.join("Cargo.lock")).unwrap();
    }

    fs::write(
        app_dir.join("Cargo.toml"),
        r#"[package]
name = "case_edge_app"
version = "0.1.0"
edition = "2021"

[dependencies]
my_serde = { workspace = true }
my_json = { workspace = true }
"#,
    )
    .unwrap();

    fs::write(
        app_dir.join("extra/clock_frag.rs"),
        r#"pub fn frag_epoch_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
"#,
    )
    .unwrap();

    fs::write(
        app_dir.join("src/lib.rs"),
        r#"#![allow(non_camel_case_types, non_snake_case)]
pub mod db;
pub mod remote;
pub mod svc;

pub fn pdd_call() -> &'static str {
    "user-pdd-call"
}
"#,
    )
    .unwrap();

    fs::write(
        app_dir.join("src/db.rs"),
        r#"pub fn query(_sql: &str, _params: &my_json::Value) -> Result<Vec<my_json::Value>, String> {
    Ok(vec![])
}
pub fn query_pairs(_sql: &str, _params: &my_json::Value) -> Result<Vec<(i64, i64)>, String> {
    Ok(vec![])
}
"#,
    )
    .unwrap();

    fs::write(
        app_dir.join("src/remote.rs"),
        r#"pub fn generic_helper<T>(x: T) -> T { x }
pub fn impl_trait_helper(s: impl Into<String>) -> String { s.into() }
pub fn ping(x: i64) -> Result<i64, String> { Ok(x + 1) }
"#,
    )
    .unwrap();

    fs::write(
        app_dir.join("src/svc.rs"),
        r#"#![allow(non_camel_case_types, non_snake_case)]
include!("../extra/clock_frag.rs");

#[derive(Debug, Clone)]
pub enum my_err {
    failed(String),
}

pub mod Errors {
    #[derive(Debug, Clone)]
    pub struct oops(pub String);
}

#[cfg(any())]
pub struct Payload {
    pub bad: std::fs::File,
}

#[cfg(all())]
#[cfg_attr(all(), serde(crate = "::my_serde"))]
pub struct Payload {
    pub label: String,
    pub ts: u64,
    pub pinged: i64,
}

// Uncallable helpers that auto-discovery must skip instead of breaking compilation:
pub fn helper_path(p: &std::path::Path) -> usize { p.as_os_str().len() }
pub fn helper_file() -> std::io::Result<std::fs::File> { std::fs::File::open("/dev/null") }
pub fn helper_dyn(f: &dyn Fn() -> i32) -> i32 { f() }
pub fn helper_impl(s: impl Into<String>) -> String { s.into() }
pub fn helper_generic<T>(x: T) -> T { x }
pub fn helper_lifetime<'a>(s: &'a str) -> &'a str { s }
pub unsafe fn helper_unsafe() -> i32 { 1 }
pub async fn helper_async() -> i32 { 2 }

// Disabled dispatch via nested cfg_attr must NOT suppress operation discovery!
#[cfg_attr(all(), cfg(any()))]
pub fn dispatch(_p: &str, _op: &str, _input: &my_json::Value) -> Result<my_json::Value, String> {
    unreachable!()
}

pub fn pdd_call() -> &'static str {
    "svc-user-pdd-call"
}

pub fn run_ok(label: String) -> Result<Payload, my_err> {
    // Reading stdin from project code must observe EOF (/dev/null) and NEVER steal Host NDJSON frames!
    let mut stolen = String::new();
    let _ = std::io::Read::read_to_string(&mut std::io::stdin(), &mut stolen);
    assert!(stolen.is_empty(), "stdin must be isolated from Host wire: {stolen:?}");
    let pinged = crate::remote::ping(41).map_err(my_err::failed)?;
    Ok(Payload {
        label: format!("{}:{}", label, crate::pdd_call()),
        ts: frag_epoch_secs(),
        pinged,
    })
}

pub fn run_lower_err() -> Result<i64, my_err> {
    Err(my_err::failed("lower-enum-msg".into()))
}

pub fn run_upper_mod_err() -> Result<i64, Errors::oops> {
    Err(Errors::oops("upper-mod-msg".into()))
}

pub fn run_bad_sql() -> Result<Vec<my_json::Value>, String> {
    crate::db::query("select a, b from t", &my_json::json!([]))
}

pub fn run_dup_col_pairs() -> Result<Vec<(i64, i64)>, String> {
    crate::db::query_pairs("select a.id, b.id from t", &my_json::json!([]))
}
"#,
    )
    .unwrap();

    // First verify mismatched declared DB param count fails closed during prepare
    {
        let mut bad_db_setup = DoorSetup::default();
        bad_db_setup.modules.insert(
            "prompts/db.prompt.md".into(),
            DoorModule {
                file: "src/db.rs".into(),
                operations: BTreeMap::from([("query".into(), vec!["only_one".into()])]),
                swap: Some(Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("main".into()),
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        );
        let bad_out = app_dir.join("target/pdd-door-bad-db");
        let err = pdd_runtime::code_jit::prepare_rust_door(&app_dir, &bad_db_setup, &bad_out)
            .unwrap_err();
        assert_eq!(err.to_string(), "door-invalid-setup");
    }

    // Now build full door with omitted operations on both svc (callable) and remote (prompt swap)
    let mut setup = DoorSetup {
        fixed_time: Some("2026-06-07T08:09:10Z".into()),
        ..Default::default()
    };
    setup.modules.insert(
        "prompts/svc.prompt.md".into(),
        DoorModule {
            file: "src/svc.rs".into(),
            operations: BTreeMap::new(),
            swap: None,
            errors: BTreeMap::from([
                ("LOWER_ERR".into(), "src/svc.rs#my_err::failed".into()),
                ("UPPER_MOD_ERR".into(), "src/svc.rs#Errors::oops".into()),
            ]),
        },
    );
    setup.modules.insert(
        "prompts/remote.prompt.md".into(),
        DoorModule {
            file: "src/remote.rs".into(),
            operations: BTreeMap::new(),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/remote.prompt.md".into()),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/db.prompt.md".into(),
        DoorModule {
            file: "src/db.rs".into(),
            operations: BTreeMap::from([
                ("query".into(), vec!["sql".into(), "params".into()]),
                ("query_pairs".into(), vec!["sql".into(), "params".into()]),
            ]),
            swap: Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("main".into()),
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );

    let out_dir = app_dir.join("target/pdd-door");
    let bin = pdd_runtime::code_jit::build_rust_door(&app_dir, &setup, &out_dir).unwrap();

    // Place a symlink inside `out_dir/target/debug/fake.dSYM` (simulating build scripts / macOS dSYM)
    // and verify a subsequent rebuild succeeds cleanly without failing with `permission`!
    #[cfg(unix)]
    {
        let sym_target = out_dir.join("target/debug/real_dir");
        fs::create_dir_all(&sym_target).unwrap();
        let sym_link = out_dir.join("target/debug/fake.dSYM");
        let _ = fs::remove_file(&sym_link);
        std::os::unix::fs::symlink(&sym_target, &sym_link).unwrap();
        let bin2 = pdd_runtime::code_jit::build_rust_door(&app_dir, &setup, &out_dir).unwrap();
        assert_eq!(bin, bin2);
    }

    // Run live protocol frames against the compiled Rust door binary
    let replies = run_rust_door_frames(
        &bin,
        &[
            json!({"v": "pdd.door.v2", "setup": setup}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/svc.prompt.md", "op": "run_ok", "input": {"label": "ok"}}}),
            json!({"id": 1, "invoke_result": 99}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/svc.prompt.md", "op": "run_lower_err", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 3, "call": {"prompt": "prompts/svc.prompt.md", "op": "run_upper_mod_err", "input": {}}}),
            json!({"v": "pdd.door.v2", "id": 4, "call": {"prompt": "prompts/svc.prompt.md", "op": "run_dup_col_pairs", "input": {}}}),
            json!({"id": 4, "reply": {"columns": ["id", "id"], "rows": [[10, 20], [30, 40]]}}),
            json!({"v": "pdd.door.v2", "id": 5, "call": {"prompt": "prompts/svc.prompt.md", "op": "run_bad_sql", "input": {}}}),
            json!({"id": 5, "reply": {"columns": ["id", "id"], "rows": [[10, 20]]}}),
        ],
    );
    assert_eq!(replies[0], json!({"v": "pdd.door.v2", "setup_ok": true}));
    assert_eq!(
        replies[1],
        json!({"id": 1, "invoke": {"prompt": "prompts/remote.prompt.md", "op": "ping", "input": {"x": 41}}})
    );
    // Fixed clock 2026-06-07T08:09:10Z == 1780819750 epoch seconds, observed inside ../extra/clock_frag.rs!
    assert_eq!(
        replies[2],
        json!({"id": 1, "result": {"label": "ok:user-pdd-call", "ts": 1780819750u64, "pinged": 99}})
    );
    assert_eq!(
        replies[3],
        json!({"id": 2, "error": {"code": "LOWER_ERR", "message": "lower-enum-msg"}})
    );
    assert_eq!(
        replies[4],
        json!({"id": 3, "error": {"code": "UPPER_MOD_ERR", "message": "upper-mod-msg"}})
    );
    assert_eq!(
        replies[5],
        json!({"id": 4, "port": {"op": "sql.local_query", "args": {"resource": "main", "sql": "select a.id, b.id from t", "params": []}}})
    );
    // Positional Vec<(i64, i64)> preserves duplicate `id` columns intact!
    assert_eq!(replies[6], json!({"id": 4, "result": [[10, 20], [30, 40]]}));
    assert_eq!(
        replies[7],
        json!({"id": 5, "port": {"op": "sql.local_query", "args": {"resource": "main", "sql": "select a, b from t", "params": []}}})
    );
    // Object-mapped Vec<Value> rejects duplicate column names cleanly instead of silently dropping data!
    assert_eq!(
        replies[8],
        json!({"id": 5, "error": {"code": "door-application-error"}})
    );

    // Verify malformed SQL row (wrong cell count) fails closed with protocol exit instead of silent truncation
    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let mut stdin = child.stdin.take().unwrap();
        writeln!(stdin, "{}", json!({"v": "pdd.door.v2", "setup": setup})).unwrap();
        writeln!(
            stdin,
            "{}",
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/svc.prompt.md", "op": "run_bad_sql", "input": {}}})
        )
        .unwrap();
        // Reply with 2 columns but only 1 cell in row -> must trigger protocol failure (non-zero exit)!
        writeln!(
            stdin,
            "{}",
            json!({"id": 1, "reply": {"columns": ["a", "b"], "rows": [[1]]}})
        )
        .unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        !output.status.success(),
        "malformed SQL row cardinality must fail closed with non-zero exit, stdout={}",
        String::from_utf8_lossy(&output.stdout)
    );
}
