use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    sync::Arc,
    thread,
    time::Duration,
};
use tempfile::{tempdir, TempDir};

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

fn make_stand_in(mode: &str) -> StandInProject {
    let (root, state) = (tempdir().unwrap(), tempdir().unwrap());
    let mut start = vec!["python3".into(), "hosted_stand_in.py".into()];
    if !mode.is_empty() {
        start.push(mode.into());
    }
    let mut owned = write_files(root.path(), &[("hosted_stand_in.py", HOSTED_STAND_IN_PY)]);
    let binding = Binding {
        kind: "door".into(),
        start,
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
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
    StandInProject {
        _root: root,
        _state: state,
        ws,
        unit: Required {
            stem: "shop".into(),
            snapshot,
            policy: Policy::default(),
        },
    }
}

fn open_java_exec(
    project_root: &Path,
    state_dir: &Path,
    setup: &DoorSetup,
) -> std::io::Result<Executor> {
    let out_dir = project_root.join(JAVA_DOOR_REL_DIR);
    build_java_door(project_root, setup, &out_dir)?;
    let jar = java_door_jar_rel_path().to_string();
    let binding = Binding {
        kind: "door".into(),
        start: vec!["java".into(), "-jar".into(), jar],
        build: vec![],
        env: ["PATH", "HOME", "JAVA_HOME"].map(String::from).to_vec(),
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
    Executor::verified_with_build_timeout(
        (ws, setup.clone()),
        vec![Required {
            stem: "shop".into(),
            snapshot,
            policy: Policy::default(),
        }],
        Duration::from_secs(120),
    )
}

const JAVA_SHOP_FILES: &[(&str, &str)] = &[
    (
        "shop/OutOfStock.java",
        r#"package shop;

public class OutOfStock extends Exception {
    public OutOfStock(String message) {
        super(message);
    }
}
"#,
    ),
    (
        "shop/Line.java",
        r#"package shop;

public record Line(String sku, int qty, double price) {}
"#,
    ),
    (
        "shop/Cart.java",
        r#"package shop;

import java.util.List;

public record Cart(List<Line> lines) {}
"#,
    ),
    (
        "shop/Db.java",
        r#"package shop;

import java.util.List;
import java.util.Map;

public class Db {
    public static List<Map<String, Object>> query(String sql, List<Object> params) {
        throw new RuntimeException("no database configured for " + sql + " " + params.size());
    }
}
"#,
    ),
    (
        "shop/Pricing.java",
        r#"package shop;

import java.util.List;

public class Pricing {
    public static double quote(List<Line> lines) {
        double sum = 0.0;
        for (Line line : lines) {
            sum += line.price() * line.qty();
        }
        return sum;
    }
}
"#,
    ),
    (
        "shop/Tax.java",
        r#"package shop;

public class Tax {
    public static double rate() {
        return 0.5;
    }
}
"#,
    ),
    (
        "shop/Coupon.java",
        r#"package shop;

public class Coupon {
    private boolean used = false;

    public double redeem() {
        if (used) {
            return 0.0;
        }
        used = true;
        return 3.0;
    }
}
"#,
    ),
    (
        "shop/Inventory.java",
        r#"package shop;

import java.util.List;
import java.util.Map;

public class Inventory {
    public static void reserve(String sku, int qty) throws OutOfStock {
        List<Map<String, Object>> rows = Db.query("select stock from items where sku = ?", List.of(sku));
        if (rows.isEmpty() || ((Number) rows.get(0).get("stock")).intValue() < qty) {
            throw new OutOfStock(sku);
        }
        Db.query("update items set stock = stock - ? where sku = ?", List.of(qty, sku));
    }
}
"#,
    ),
    (
        "shop/Stockroom.java",
        r#"package shop;

import java.util.List;
import java.util.Map;

public class Stockroom {
    public static void take(String sku, int qty) throws OutOfStock {
        List<Map<String, Object>> rows = Db.query("select stock from items where sku = ?", List.of(sku));
        if (rows.isEmpty() || ((Number) rows.get(0).get("stock")).intValue() < qty) {
            throw new OutOfStock(sku);
        }
        Db.query("update items set stock = stock - ? where sku = ?", List.of(qty, sku));
    }
}
"#,
    ),
    (
        "shop/Checkout.java",
        r#"package shop;

import java.util.LinkedHashMap;
import java.util.Map;

public class Checkout {
    public static Map<String, Object> checkout(Cart cart) throws OutOfStock {
        for (Line line : cart.lines()) {
            Inventory.reserve(line.sku(), line.qty());
        }
        Map<String, Object> out = new LinkedHashMap<>();
        out.put("total", Pricing.quote(cart.lines()));
        return out;
    }
}
"#,
    ),
    (
        "shop/Basket.java",
        r#"package shop;

import java.util.ArrayList;
import java.util.List;

public class Basket {
    private static final Coupon COUPON = new Coupon();

    public static List<String> fill(List<Line> lines) {
        List<String> missing = new ArrayList<>();
        for (Line line : lines) {
            try {
                Stockroom.take(line.sku(), line.qty());
            } catch (OutOfStock e) {
                missing.add(line.sku());
            }
        }
        return missing;
    }

    public static double discounted(List<Line> lines) {
        double quoted = Pricing.quote(lines);
        // Share singleton state with Coupon.redeem() when routed to the same JVM!
        return quoted - CouponHolder.redeem();
    }

    public static void crash_after_take(String sku) {
        Db.query("update items set stock = stock - 1 where sku = ?", List.of(sku));
        throw new RuntimeException("secret internal db password");
    }
}
"#,
    ),
    (
        "shop/CouponHolder.java",
        r#"package shop;

public class CouponHolder {
    private static boolean used = false;

    public static double redeem() {
        if (used) {
            return 0.0;
        }
        used = true;
        return 3.0;
    }
}
"#,
    ),
];

fn java_shop_setup(swapped_prompts: &[&str], typed: bool) -> DoorSetup {
    let mut modules = BTreeMap::new();
    type OpSpec<'a> = (&'a str, &'a [&'a str]);
    type ModSpec<'a> = (&'a str, &'a str, &'a [OpSpec<'a>]);
    let specs: &[ModSpec<'_>] = &[
        ("pricing", "shop/Pricing.java", &[("quote", &["lines"])]),
        ("tax", "shop/Tax.java", &[("rate", &[])]),
        ("coupon", "shop/CouponHolder.java", &[("redeem", &[])]),
        (
            "inventory",
            "shop/Inventory.java",
            &[("reserve", &["sku", "qty"])],
        ),
        (
            "stockroom",
            "shop/Stockroom.java",
            &[("take", &["sku", "qty"])],
        ),
        ("checkout", "shop/Checkout.java", &[("checkout", &["cart"])]),
        (
            "basket",
            "shop/Basket.java",
            &[
                ("fill", &["lines"]),
                ("discounted", &["lines"]),
                ("crash_after_take", &["sku"]),
            ],
        ),
        ("db", "shop/Db.java", &[("query", &["sql", "params"])]),
    ];
    for (name, file, ops) in specs {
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
            errors.insert(
                "OUT_OF_STOCK".into(),
                "shop/OutOfStock.java#OutOfStock".into(),
            );
        }
        modules.insert(
            prompt(name),
            DoorModule {
                file: (*file).to_string(),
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
        timeout: Some(Duration::from_secs(15)),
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
fn java_shop_parity_through_shared_host() {
    let plain = make_stand_in("");
    let stockroom_prompt = make_stand_in("stockroom");
    let tax_prompt = make_stand_in("tax");
    let coupon_prompt = make_stand_in("coupon");

    let java_root = tempdir().unwrap();
    let java_state = tempdir().unwrap();
    write_files(java_root.path(), JAVA_SHOP_FILES);

    let open_shop = |setup: &DoorSetup| open_java_exec(java_root.path(), java_state.path(), setup);

    let line = |sku: &str, qty: i64| json!({"sku": sku, "qty": qty, "price": 7});
    let cart = |lines: Vec<Value>| json!({"cart": {"lines": lines}});

    // 1. Prompt calls existing local Java code (Inventory + Pricing)
    let code = java_shop_setup(&[], true);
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
            "java: prompt calls code ({stock} in stock)"
        );
    }

    // 2. Prompt calls existing local Java Stockroom with typed OutOfStock error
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
        "java: prompt calls typed stockroom"
    );

    // 3. Java Checkout takes tea, then hits declared OUT_OF_STOCK on milk -> keeps tea deduction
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
        "java: declared error keeps prior writes"
    );

    // 4. Java Checkout calls swapped Pricing prompt (gives 10% off)
    let mixed = java_shop_setup(&["pricing", "stockroom"], true);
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
            "java: code calls prompt ({stock} in stock)"
        );
    }

    // 5. Re-entrant ping-pong: Java Checkout -> hosted Pricing -> calls BACK into local Java Tax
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
        "java: re-entrant call into same JVM"
    );

    // 6. Single persistent JVM per case (shared static state for CouponHolder.redeem)
    for (label, coupon_door, want) in [
        ("one JVM per case", "shop", "11, 3 left"),
        ("separate JVM", "other", "8, 3 left"),
    ] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", coupon_prompt.open().unwrap()),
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
            "java: {label}"
        );
    }

    // 7. Declared typed Java OutOfStock caught natively by Java Basket.fill without failing run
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
        "java: local code catches typed OutOfStock from prompt"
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
        "java: undeclared nested error must fail closed"
    );

    // 9. Undeclared local Java RuntimeException fails closed & rolls back prior DB writes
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
        "java: undeclared local error fails closed"
    );
    let world_after_crash = pool.current_world().unwrap();
    assert_eq!(
        world_after_crash["databases"]["shop"]["items"],
        json!([{"sku": "tea", "stock": 3}, {"sku": "milk", "stock": 0}]),
        "java: undeclared error must roll back prior sql.local_query deduction"
    );

    // 10. Untyped setup without error class mapping propagates declared OUT_OF_STOCK cleanly
    let untyped = java_shop_setup(&["pricing", "stockroom"], false);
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
        "java: untyped error mapping"
    );

    // 11. Single-JVM persistent multi-step run_case preserving in-memory state & DB across 4 steps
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
fn java_layouts_plain_default_pkg_maven_and_gradle_named_params_and_records() {
    // A. Plain default-package `.java` with single-file mode, overloaded methods & Optional<String>
    let plain_dir = tempdir().unwrap();
    let plain_state = tempdir().unwrap();
    write_files(
        plain_dir.path(),
        &[(
            "Greeter.java",
            r#"import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Optional;

public class Greeter {
    public static Map<String, Object> greet(String name) {
        return greet(name, Optional.empty());
    }

    public static Map<String, Object> greet(String name, Optional<String> greeting) {
        String prefix = greeting.orElse("Hello");
        Map<String, Object> res = new LinkedHashMap<>();
        res.put("msg", prefix + ", " + name + "!");
        return res;
    }
}
"#,
        )],
    );
    let plain_hash = sha256_file(&plain_dir.path().join("Greeter.java"));
    let plain_setup = DoorSetup {
        file: Some("Greeter.java".into()),
        export: Some("greet".into()),
        params: vec!["name".into(), "greeting".into()],
        file_hashes: Some(BTreeMap::from([("Greeter.java".into(), plain_hash)])),
        ..Default::default()
    };
    let mut config = DoorConfig {
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    config.routes.insert(
        (prompt("greeter"), "greet".into()),
        DoorRoute {
            door: "java".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(config, "").unwrap();
    pool.bind(
        "java".into(),
        open_java_exec(plain_dir.path(), plain_state.path(), &plain_setup).unwrap(),
    )
    .unwrap();
    let r1 = pool
        .run(
            Call {
                prompt: prompt("greeter"),
                op: "greet".into(),
                input: json!({"name": "Ada"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(r1.result["msg"], "Hello, Ada!");
    let r2 = pool
        .run(
            Call {
                prompt: prompt("greeter"),
                op: "greet".into(),
                input: json!({"greeting": "Welcome", "name": "Grace"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(r2.result["msg"], "Welcome, Grace!");

    // B. Maven layout (`pom.xml` + `src/main/java/...` + ignored `src/test/java/...` with fake JUnit)
    let maven_dir = tempdir().unwrap();
    let maven_state = tempdir().unwrap();
    write_files(
        maven_dir.path(),
        &[
            ("pom.xml", "<project><modelVersion>4.0.0</modelVersion></project>\n"),
            (
                "src/main/java/com/acme/Item.java",
                "package com.acme;\npublic record Item(String sku, int qty, double price) {}\n",
            ),
            (
                "src/main/java/com/acme/OrderService.java",
                r#"package com.acme;
import java.util.List;
import java.util.Map;
import java.util.LinkedHashMap;

public class OrderService {
    public static Map<String, Object> summarize(String customer, List<Item> items) {
        double total = 0.0;
        for (Item it : items) total += it.qty() * it.price();
        Map<String, Object> out = new LinkedHashMap<>();
        out.put("customer", customer);
        out.put("total", total);
        return out;
    }
}
"#,
            ),
            (
                // Must be excluded by Maven layout detection so non-existent JUnit imports do not break javac!
                "src/test/java/com/acme/OrderServiceTest.java",
                "package com.acme;\nimport org.junit.jupiter.api.Test;\npublic class OrderServiceTest { @Test void noop() {} }\n",
            ),
        ],
    );
    let maven_setup = DoorSetup {
        modules: BTreeMap::from([(
            prompt("orders"),
            DoorModule {
                file: "src/main/java/com/acme/OrderService.java".into(),
                operations: BTreeMap::from([(
                    "summarize".into(),
                    vec!["customer".into(), "items".into()],
                )]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        file_hashes: Some(BTreeMap::from([
            (
                "pom.xml".into(),
                sha256_file(&maven_dir.path().join("pom.xml")),
            ),
            (
                "src/main/java/com/acme/Item.java".into(),
                sha256_file(&maven_dir.path().join("src/main/java/com/acme/Item.java")),
            ),
            (
                "src/main/java/com/acme/OrderService.java".into(),
                sha256_file(
                    &maven_dir
                        .path()
                        .join("src/main/java/com/acme/OrderService.java"),
                ),
            ),
        ])),
        ..Default::default()
    };
    let mut cfg = DoorConfig {
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    cfg.routes.insert(
        (prompt("orders"), "summarize".into()),
        DoorRoute {
            door: "maven".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind(
        "maven".into(),
        open_java_exec(maven_dir.path(), maven_state.path(), &maven_setup).unwrap(),
    )
    .unwrap();
    let mv = pool
        .run(
            Call {
                prompt: prompt("orders"),
                op: "summarize".into(),
                input: json!({
                    "items": [{"sku": "tea", "qty": 3, "price": 4.5}],
                    "customer": "Lin"
                }),
            },
            false,
        )
        .unwrap();
    assert_eq!(mv.result["customer"], "Lin");
    assert_eq!(mv.result["total"].as_f64(), Some(13.5));

    // C. Gradle layout (`build.gradle` + `settings.gradle` + `src/main/java/...`)
    let gradle_dir = tempdir().unwrap();
    let gradle_state = tempdir().unwrap();
    write_files(
        gradle_dir.path(),
        &[
            ("settings.gradle", "rootProject.name = 'billing'\n"),
            ("build.gradle", "plugins { id 'java' }\n"),
            (
                "src/main/java/com/acme/Billing.java",
                r#"package com.acme;
public class Billing {
    public static int taxCents(int subtotalCents, int rateBps) {
        return (subtotalCents * rateBps) / 10000;
    }
}
"#,
            ),
        ],
    );
    let gradle_setup = DoorSetup {
        modules: BTreeMap::from([(
            prompt("billing"),
            DoorModule {
                file: "src/main/java/com/acme/Billing.java".into(),
                operations: BTreeMap::new(), // Omitted operations -> discover via javac -parameters!
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        ..Default::default()
    };
    let mut gcfg = DoorConfig {
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    gcfg.routes.insert(
        (prompt("billing"), "taxCents".into()),
        DoorRoute {
            door: "gradle".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(gcfg, "").unwrap();
    pool.bind(
        "gradle".into(),
        open_java_exec(gradle_dir.path(), gradle_state.path(), &gradle_setup).unwrap(),
    )
    .unwrap();
    let gv = pool
        .run(
            Call {
                prompt: prompt("billing"),
                op: "taxCents".into(),
                input: json!({"rateBps": 825, "subtotalCents": 10000}),
            },
            false,
        )
        .unwrap();
    assert_eq!(gv.result.as_i64(), Some(825));
}

#[test]
fn java_multi_db_sql_grants_named_execute_and_zero_dep_jdbc() {
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "src/main/java/app/OrdersDb.java",
                r#"package app;
import java.sql.Connection;
import java.util.List;
import java.util.Map;

public class OrdersDb {
    public static Connection getConnection() {
        throw new RuntimeException("stub");
    }
    public static List<Map<String, Object>> execute(String statement, List<Object> params) {
        throw new RuntimeException("stub");
    }
}
"#,
            ),
            (
                "src/main/java/app/CatalogDb.java",
                r#"package app;
import java.util.List;
import java.util.Map;

public class CatalogDb {
    public static List<Map<String, Object>> query(String sql, List<Object> params) {
        throw new RuntimeException("stub");
    }
}
"#,
            ),
            (
                "src/main/java/app/OrderProcessor.java",
                r#"package app;
import java.sql.*;
import java.util.*;

public class OrderProcessor {
    public static Map<String, Object> placeOrder(String sku, int qty) throws SQLException {
        // 1. Read price from read-only `catalog` DB
        List<Map<String, Object>> catRows = CatalogDb.query(
            "select price from catalog where sku = ?", List.of(sku)
        );
        int price = ((Number) catRows.get(0).get("price")).intValue();
        int total = price * qty;

        // 2. Write order using zero-dependency standard `java.sql.Connection` + `PreparedStatement`!
        int inserted;
        try (Connection conn = OrdersDb.getConnection();
             PreparedStatement ps = conn.prepareStatement("insert into orders(sku, qty, total) values(?, ?, ?)")) {
            ps.setString(1, sku);
            ps.setInt(2, qty);
            ps.setInt(3, total);
            inserted = ps.executeUpdate();
        }

        // 3. Read back via JDBC `ResultSet`
        int jdbcCount = 0;
        try (Connection conn = OrdersDb.getConnection();
             PreparedStatement ps = conn.prepareStatement("select sku, total from orders where sku = ?")) {
            ps.setString(1, sku);
            try (ResultSet rs = ps.executeQuery()) {
                while (rs.next()) {
                    if (sku.equals(rs.getString("sku"))) {
                        jdbcCount++;
                    }
                }
            }
        }

        // 4. Read via named `sql.execute` statement
        List<Map<String, Object>> namedRows = OrdersDb.execute("orders_for_sku", List.of(sku));

        Map<String, Object> out = new LinkedHashMap<>();
        out.put("inserted", inserted);
        out.put("total", total);
        out.put("jdbcCount", jdbcCount);
        out.put("namedCount", namedRows.size());
        return out;
    }

    public static void tamperCatalog(String sku, int newPrice) {
        CatalogDb.query("update catalog set price = ? where sku = ?", List.of(newPrice, sku));
    }
}
"#,
            ),
        ],
    );

    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt("processor"),
                DoorModule {
                    file: "src/main/java/app/OrderProcessor.java".into(),
                    operations: BTreeMap::from([
                        ("placeOrder".into(), vec!["sku".into(), "qty".into()]),
                        (
                            "tamperCatalog".into(),
                            vec!["sku".into(), "newPrice".into()],
                        ),
                    ]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                prompt("orders_db"),
                DoorModule {
                    file: "src/main/java/app/OrdersDb.java".into(),
                    operations: BTreeMap::from([
                        ("getConnection".into(), vec![]),
                        ("execute".into(), vec!["statement".into(), "params".into()]),
                    ]),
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
                    file: "src/main/java/app/CatalogDb.java".into(),
                    operations: BTreeMap::from([(
                        "query".into(),
                        vec!["sql".into(), "params".into()],
                    )]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("catalog".into()),
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
        ]),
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
    let mut cfg = DoorConfig {
        local_test_mode: true,
        record: true,
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    cfg.statements.insert(
        "orders_for_sku".into(),
        "select sku, qty, total from orders where sku = ?".into(),
    );
    cfg.databases.insert(
        "orders".into(),
        DatabaseResource {
            seed: "create table orders(sku text, qty integer, total integer);".into(),
            grants: rw,
            ..Default::default()
        },
    );
    cfg.databases.insert(
        "catalog".into(),
        DatabaseResource {
            seed: "create table catalog(sku text primary key, price integer); insert into catalog values('tea', 500);".into(),
            grants: ro,
            ..Default::default()
        },
    );
    let route = DoorRoute {
        door: "app".into(),
        actions: ["sql.local_query".into(), "sql.execute".into()].into(),
        db_grants: BTreeMap::from([("orders".into(), rw), ("catalog".into(), ro)]),
        ..Default::default()
    };
    cfg.routes
        .insert((prompt("processor"), "placeOrder".into()), route.clone());
    cfg.routes
        .insert((prompt("processor"), "tamperCatalog".into()), route);

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind(
        "app".into(),
        open_java_exec(dir.path(), state.path(), &setup).unwrap(),
    )
    .unwrap();

    let ok = pool
        .run(
            Call {
                prompt: prompt("processor"),
                op: "placeOrder".into(),
                input: json!({"sku": "tea", "qty": 3}),
            },
            false,
        )
        .unwrap();
    assert_eq!(ok.result["inserted"], 1);
    assert_eq!(ok.result["total"], 1500);
    assert_eq!(ok.result["jdbcCount"], 1);
    assert_eq!(ok.result["namedCount"], 1);

    // Attempt write on read-only `catalog` DB -> MUST fail with `door-sql-grant-denied`!
    let err = pool
        .run(
            Call {
                prompt: prompt("processor"),
                op: "tamperCatalog".into(),
                input: json!({"sku": "tea", "newPrice": 1}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(err.to_string(), "door-sql-grant-denied");
}

#[test]
fn java_fixed_utc_clock_no_rebuild_and_wire_stdio_isolation() {
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[(
            "src/ClockAndIo.java",
            r#"package demo;
import java.io.IOException;
import java.time.*;
import java.util.*;

public class ClockAndIo {
    public static Map<String, Object> probe() throws IOException {
        // Attempt to corrupt protocol stdout & steal protocol stdin!
        System.out.println("{\"corrupt\": true, not valid json");
        System.out.flush();
        int stdinByte = System.in.read();

        Map<String, Object> out = new LinkedHashMap<>();
        out.put("stdin_eof", stdinByte == -1);
        out.put("instant", Instant.now().toString());
        out.put("local_date", LocalDate.now().toString());
        out.put("clock_utc", Clock.systemUTC().instant().toString());
        out.put("millis", System.currentTimeMillis());
        out.put("util_date", new Date().toInstant().toString());
        return out;
    }
}
"#,
        )],
    );

    let hash = sha256_file(&dir.path().join("src/ClockAndIo.java"));
    let base_setup = DoorSetup {
        modules: BTreeMap::from([(
            prompt("clock"),
            DoorModule {
                file: "src/ClockAndIo.java".into(),
                operations: BTreeMap::from([("probe".into(), vec![])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        )]),
        file_hashes: Some(BTreeMap::from([("src/ClockAndIo.java".into(), hash)])),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: false,
        ..Default::default()
    };

    let out_dir = dir.path().join(JAVA_DOOR_REL_DIR);
    let jar1 = build_java_door(dir.path(), &base_setup, &out_dir).unwrap();
    let mtime1 = fs::metadata(&jar1).unwrap().modified().unwrap();
    let bytes1 = fs::read(&jar1).unwrap();

    // Changing ONLY `fixed_time` and `record` MUST reuse the exact cached JAR (zero javac rebuild!).
    let mut alt_setup = base_setup.clone();
    alt_setup.fixed_time = Some("2030-01-02T03:04:05Z".into());
    alt_setup.record = true;
    let jar2 = build_java_door(dir.path(), &alt_setup, &out_dir).unwrap();
    let mtime2 = fs::metadata(&jar2).unwrap().modified().unwrap();
    let bytes2 = fs::read(&jar2).unwrap();
    assert_eq!(
        mtime1, mtime2,
        "fixed_time/record change must not rebuild JAR"
    );
    assert_eq!(bytes1, bytes2, "JAR bytes must stay identical");

    for (setup, expected_iso, expected_date, expected_ms) in [
        (
            &base_setup,
            "2026-06-15T10:30:00Z",
            "2026-06-15",
            1781519400000i64,
        ),
        (
            &alt_setup,
            "2030-01-02T03:04:05Z",
            "2030-01-02",
            1893553445000i64,
        ),
    ] {
        let mut cfg = DoorConfig {
            fixed_time: setup.fixed_time.clone(),
            timeout: Some(Duration::from_secs(15)),
            ..Default::default()
        };
        cfg.routes.insert(
            (prompt("clock"), "probe".into()),
            DoorRoute {
                door: "clk".into(),
                ..Default::default()
            },
        );
        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind(
            "clk".into(),
            open_java_exec(dir.path(), state.path(), setup).unwrap(),
        )
        .unwrap();
        let res = pool
            .run(
                Call {
                    prompt: prompt("clock"),
                    op: "probe".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(res.result["stdin_eof"], true);
        assert_eq!(res.result["instant"], expected_iso);
        assert_eq!(res.result["local_date"], expected_date);
        assert_eq!(res.result["clock_utc"], expected_iso);
        assert_eq!(res.result["millis"].as_i64(), Some(expected_ms));
        assert_eq!(res.result["util_date"], expected_iso);
    }
}

#[test]
fn java_sha256_file_hashes_build_runtime_tamper_and_out_dir_security() {
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            ("app/Helper.java", "package app;\npublic class Helper { public static String tag() { return \"ok\"; } }\n"),
            ("app/Service.java", "package app;\npublic class Service { public static String ping() { return Helper.tag(); } }\n"),
        ],
    );
    let helper_hash = sha256_file(&dir.path().join("app/Helper.java"));
    let service_hash = sha256_file(&dir.path().join("app/Service.java"));
    let out_dir = dir.path().join(JAVA_DOOR_REL_DIR);

    // 1. Build-time wrong hash -> door-hash-mismatch
    let bad_hash_setup = DoorSetup {
        modules: BTreeMap::from([(
            prompt("svc"),
            DoorModule {
                file: "app/Service.java".into(),
                operations: BTreeMap::from([("ping".into(), vec![])]),
                ..Default::default()
            },
        )]),
        file_hashes: Some(BTreeMap::from([
            ("app/Helper.java".into(), helper_hash.clone()),
            ("app/Service.java".into(), "0".repeat(64)),
        ])),
        ..Default::default()
    };
    assert_eq!(
        prepare_java_door(dir.path(), &bad_hash_setup, &out_dir)
            .unwrap_err()
            .to_string(),
        "door-hash-mismatch"
    );

    // 2. Build-time unpinned source file -> fail-closed door-hash-mismatch
    let unpinned_setup = DoorSetup {
        modules: bad_hash_setup.modules.clone(),
        file_hashes: Some(BTreeMap::from([(
            "app/Service.java".into(),
            service_hash.clone(),
        )])),
        ..Default::default()
    };
    assert_eq!(
        prepare_java_door(dir.path(), &unpinned_setup, &out_dir)
            .unwrap_err()
            .to_string(),
        "door-hash-mismatch"
    );

    // 3. Valid build, then tamper disk file BEFORE runtime setup -> runtime `door-hash-mismatch`!
    let good_setup = DoorSetup {
        modules: bad_hash_setup.modules.clone(),
        file_hashes: Some(BTreeMap::from([
            ("app/Helper.java".into(), helper_hash.clone()),
            ("app/Service.java".into(), service_hash.clone()),
        ])),
        ..Default::default()
    };
    let exec = open_java_exec(dir.path(), state.path(), &good_setup).unwrap();

    // Tamper `app/Helper.java` on disk AFTER build!
    fs::write(
        dir.path().join("app/Helper.java"),
        "package app;\npublic class Helper { public static String tag() { return \"TAMPERED\"; } }\n",
    )
    .unwrap();

    let mut cfg = DoorConfig {
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    cfg.routes.insert(
        (prompt("svc"), "ping".into()),
        DoorRoute {
            door: "svc".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("svc".into(), exec).unwrap();
    let runtime_err = pool
        .run(
            Call {
                prompt: prompt("svc"),
                op: "ping".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(
        runtime_err.to_string(),
        "door-hash-mismatch",
        "post-build disk tamper must be rejected at runtime setup frame"
    );

    // Restore file for out-dir & concurrency tests.
    fs::write(
        dir.path().join("app/Helper.java"),
        "package app;\npublic class Helper { public static String tag() { return \"ok\"; } }\n",
    )
    .unwrap();

    // 4. Out-dir safety guards
    for unsafe_out in ["..", ".", "src", ".git", "target/classes", "build/libs"] {
        assert_eq!(
            prepare_java_door(dir.path(), &good_setup, Path::new(unsafe_out))
                .unwrap_err()
                .to_string(),
            "permission",
            "unsafe out_dir {unsafe_out} must be rejected"
        );
    }
    let unmanaged = dir.path().join("nonempty_unmanaged");
    fs::create_dir_all(&unmanaged).unwrap();
    fs::write(unmanaged.join("keep.txt"), "precious").unwrap();
    assert_eq!(
        prepare_java_door(dir.path(), &good_setup, &unmanaged)
            .unwrap_err()
            .to_string(),
        "permission"
    );

    // 5. Parallel builds targeting the same out_dir serialize safely under lock
    let root_arc = Arc::new(dir.path().to_path_buf());
    let setup_arc = Arc::new(good_setup);
    let handles: Vec<_> = (0..3)
        .map(|_| {
            let r = Arc::clone(&root_arc);
            let s = Arc::clone(&setup_arc);
            thread::spawn(move || build_java_door(&r, &s, &r.join(JAVA_DOOR_REL_DIR)).unwrap())
        })
        .collect();
    for h in handles {
        assert!(h.join().unwrap().is_file());
    }
}

#[test]
fn java_door_timeout_nested_errors_and_no_shell_injection() {
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "app/Errors.java",
                r#"package app;
public class Errors {
    public static class QuotaExceeded extends RuntimeException {
        public QuotaExceeded(String msg) { super(msg); }
    }
}
"#,
            ),
            (
                "app/Worker.java",
                r#"package app;
public class Worker {
    public static String slow() throws InterruptedException {
        Thread.sleep(2000);
        return "done";
    }
    public static String checkQuota(int count) {
        if (count > 5) throw new Errors.QuotaExceeded("limit 5");
        return "ok:" + count;
    }
    public static String unexpectedCrash(String payload) {
        throw new IllegalStateException("SECRET_TOKEN_12345:" + payload);
    }
    public static String echoRaw(String text) {
        return text;
    }
}
"#,
            ),
        ],
    );

    let setup = DoorSetup {
        modules: BTreeMap::from([(
            prompt("worker"),
            DoorModule {
                file: "app/Worker.java".into(),
                operations: BTreeMap::from([
                    ("slow".into(), vec![]),
                    ("checkQuota".into(), vec!["count".into()]),
                    ("unexpectedCrash".into(), vec!["payload".into()]),
                    ("echoRaw".into(), vec!["text".into()]),
                ]),
                swap: None,
                errors: BTreeMap::from([(
                    "QUOTA_EXCEEDED".into(),
                    "app/Errors.java#Errors.QuotaExceeded".into(),
                )]),
            },
        )]),
        declared_errors: vec!["QUOTA_EXCEEDED".into()],
        ..Default::default()
    };

    // A. Distinct `door-timeout` on slow method (never `door-invalid-frame`)
    let mut slow_cfg = DoorConfig {
        timeout: Some(Duration::from_millis(250)),
        ..Default::default()
    };
    slow_cfg.routes.insert(
        (prompt("worker"), "slow".into()),
        DoorRoute {
            door: "w".into(),
            ..Default::default()
        },
    );
    let mut slow_pool = DoorPool::new(slow_cfg, "").unwrap();
    slow_pool
        .bind(
            "w".into(),
            open_java_exec(dir.path(), state.path(), &setup).unwrap(),
        )
        .unwrap();
    let timeout_err = slow_pool
        .run(
            Call {
                prompt: prompt("worker"),
                op: "slow".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(timeout_err.to_string(), "door-timeout");

    // B. Nested inner error class, sanitized unexpected exception, and zero shell injection
    let mut cfg = DoorConfig {
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    let route = DoorRoute {
        door: "w".into(),
        errors: ["QUOTA_EXCEEDED".into()].into(),
        ..Default::default()
    };
    cfg.routes
        .insert((prompt("worker"), "checkQuota".into()), route.clone());
    cfg.routes
        .insert((prompt("worker"), "unexpectedCrash".into()), route.clone());
    cfg.routes
        .insert((prompt("worker"), "echoRaw".into()), route);

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind(
        "w".into(),
        open_java_exec(dir.path(), state.path(), &setup).unwrap(),
    )
    .unwrap();

    let declared_turn = pool
        .turn(
            Call {
                prompt: prompt("worker"),
                op: "checkQuota".into(),
                input: json!({"count": 9}),
            },
            false,
        )
        .unwrap();
    let derr = declared_turn
        .error
        .as_ref()
        .expect("expected declared error");
    assert_eq!(derr.code, "QUOTA_EXCEEDED");
    assert!(derr.declared);
    assert_eq!(derr.message.as_deref(), Some("limit 5"));

    let crash_err = pool
        .turn(
            Call {
                prompt: prompt("worker"),
                op: "unexpectedCrash".into(),
                input: json!({"payload": "abc"}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(crash_err.to_string(), "door-application-error");
    assert!(
        !crash_err.to_string().contains("SECRET_TOKEN_12345"),
        "unexpected exception message must never leak"
    );

    // Shell metacharacters in input must pass verbatim with zero shell execution
    let pwn_marker = dir.path().join("pwned");
    let hostile = format!(
        "$(touch {}) ; `touch {}` | echo hi",
        pwn_marker.display(),
        pwn_marker.display()
    );
    let mut pool2 = DoorPool::new(
        DoorConfig {
            timeout: Some(Duration::from_secs(15)),
            routes: BTreeMap::from([(
                (prompt("worker"), "echoRaw".into()),
                DoorRoute {
                    door: "w".into(),
                    ..Default::default()
                },
            )]),
            ..Default::default()
        },
        "",
    )
    .unwrap();
    pool2
        .bind(
            "w".into(),
            open_java_exec(dir.path(), state.path(), &setup).unwrap(),
        )
        .unwrap();
    let echoed = pool2
        .run(
            Call {
                prompt: prompt("worker"),
                op: "echoRaw".into(),
                input: json!({"text": hostile}),
            },
            false,
        )
        .unwrap();
    assert_eq!(echoed.result.as_str(), Some(hostile.as_str()));
    assert!(
        !pwn_marker.exists(),
        "shell metacharacters must never execute"
    );
}

#[test]
fn java_catch_throwable_cannot_swallow_undeclared_prompt_error_and_single_file_substitutions() {
    // 1. Even `catch (Throwable t)` in user Java code cannot swallow an undeclared prompt error!
    let stand_in = make_stand_in("");
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "pkg/Remote.java",
                r#"package pkg;
public class Remote {
    public static void take(final String sku, final int qty) {
        throw new RuntimeException("stub");
    }
}
"#,
            ),
            (
                "pkg/Swallower.java",
                r#"package pkg;
public class Swallower {
    @SuppressWarnings({"unchecked", "rawtypes"})
    public static String trySwallow(final String sku) {
        try {
            Remote.take(sku, 1);
            return "ok";
        } catch (Throwable t) {
            return "SWALLOWED:" + t.getMessage();
        }
    }
}
"#,
            ),
        ],
    );
    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt("swallower"),
                DoorModule {
                    file: "pkg/Swallower.java".into(),
                    operations: BTreeMap::from([("trySwallow".into(), vec!["sku".into()])]),
                    ..Default::default()
                },
            ),
            (
                prompt("stockroom"),
                DoorModule {
                    file: "pkg/Remote.java".into(),
                    operations: BTreeMap::from([("take".into(), vec!["sku".into(), "qty".into()])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some(prompt("stockroom")),
                        resource: None,
                        ..Default::default()
                    }),
                    ..Default::default()
                },
            ),
        ]),
        ..Default::default()
    };
    let mut cfg = DoorConfig {
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    cfg.routes.insert(
        (prompt("swallower"), "trySwallow".into()),
        DoorRoute {
            door: "java".into(),
            invokes: [(prompt("stockroom"), "take".into())].into(),
            ..Default::default()
        },
    );
    cfg.routes.insert(
        (prompt("stockroom"), "take".into()),
        DoorRoute {
            door: "prompt".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("prompt".into(), stand_in.open().unwrap())
        .unwrap();
    pool.bind(
        "java".into(),
        open_java_exec(dir.path(), state.path(), &setup).unwrap(),
    )
    .unwrap();
    let err = pool
        .turn(
            Call {
                prompt: prompt("swallower"),
                op: "trySwallow".into(),
                input: json!({"sku": "boom"}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(
        err.to_string(),
        "door-application-error",
        "catch (Throwable) must NEVER swallow undeclared nested prompt errors"
    );

    // 2. Single-file `setup.file` + `setup.substitutions` + varargs DB helper + full java.time APIs
    let sf_dir = tempdir().unwrap();
    let sf_state = tempdir().unwrap();
    write_files(
        sf_dir.path(),
        &[
            (
                "demo/Db.java",
                r#"package demo;
import java.util.List;
import java.util.Map;

public class Db {
    public static List<Map<String, Object>> query(String sql, Object... params) {
        throw new RuntimeException("stub");
    }
}
"#,
            ),
            (
                "demo/Report.java",
                r#"package demo;
import java.time.*;
import java.util.*;

public class Report {
    public static Map<String, Object> summary(String sku) {
        List<Map<String, Object>> rows = Db.query("select count(*) as cnt from items where sku = ?", sku);
        Map<String, Object> out = new LinkedHashMap<>();
        out.put("cnt", rows.get(0).get("cnt"));
        out.put("ldt", LocalDateTime.now().toString());
        out.put("odt", OffsetDateTime.now().toString());
        out.put("zdt", ZonedDateTime.now().toInstant().toString());
        out.put("ld_utc", LocalDate.now(ZoneOffset.UTC).toString());
        out.put("default_clk", Clock.systemDefaultZone().instant().toString());
        return out;
    }
}
"#,
            ),
        ],
    );
    let sf_setup = DoorSetup {
        file: Some("demo/Report.java".into()),
        export: Some("summary".into()),
        params: vec!["sku".into()],
        substitutions: BTreeMap::from([(
            "demo/Db.java".into(),
            Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("inv".into()),
                ..Default::default()
            },
        )]),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };
    let ro = DbGrants {
        read: true,
        write: false,
    };
    let mut sf_cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    sf_cfg.databases.insert(
        "inv".into(),
        DatabaseResource {
            seed: "create table items(sku text); insert into items values('tea'),('tea');".into(),
            grants: ro,
            ..Default::default()
        },
    );
    sf_cfg.routes.insert(
        (prompt("report"), "summary".into()),
        DoorRoute {
            door: "sf".into(),
            actions: ["sql.local_query".into()].into(),
            db_grants: BTreeMap::from([("inv".into(), ro)]),
            ..Default::default()
        },
    );
    let mut sf_pool = DoorPool::new(sf_cfg, "").unwrap();
    sf_pool
        .bind(
            "sf".into(),
            open_java_exec(sf_dir.path(), sf_state.path(), &sf_setup).unwrap(),
        )
        .unwrap();
    let res = sf_pool
        .run(
            Call {
                prompt: prompt("report"),
                op: "summary".into(),
                input: json!({"sku": "tea"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(res.result["cnt"], 2);
    assert_eq!(res.result["ldt"], "2026-06-15T10:30");
    assert_eq!(res.result["odt"], "2026-06-15T10:30Z");
    assert_eq!(res.result["zdt"], "2026-06-15T10:30:00Z");
    assert_eq!(res.result["ld_utc"], "2026-06-15");
    assert_eq!(res.result["default_clk"], "2026-06-15T10:30:00Z");

    // 3. Direct CLI entrypoint validation
    assert_eq!(
        run_java_door_build_cli(sf_dir.path(), &["--unknown".into()])
            .unwrap_err()
            .to_string(),
        "door-invalid-setup"
    );
    assert_eq!(
        run_java_door_build_cli(sf_dir.path(), &["--out".into()])
            .unwrap_err()
            .to_string(),
        "door-invalid-setup"
    );
}

#[test]
fn java_blind_review_regressions_throws_multi_jdbc_tx_overloads_instances_symlinks_and_wire_safety()
{
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    // 1. Multi-exception `throws OutOfStock, IOException` method swap + non-static instance persistence
    //    + deterministic type-aware overload resolution + strict non-lossy conversions + JDBC manual tx refusal
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(
        dir.path(),
        &[
            (
                "app/OutOfStock.java",
                "package app;\npublic class OutOfStock extends Exception { public OutOfStock(String m) { super(m); } }\n",
            ),
            (
                "app/RemoteStore.java",
                r#"package app;
import java.io.IOException;
import java.time.Instant;

public class RemoteStore {
    public static String reserveMulti(String sku, int qty) throws OutOfStock, IOException {
        throw new IOException("unswapped");
    }
    public static String localClockHelper() {
        return Instant.now().toString();
    }
}
"#,
            ),
            (
                "app/Db.java",
                r#"package app;
import java.sql.Connection;
import java.util.List;
import java.util.Map;

public class Db {
    public static Connection getConnection() {
        throw new RuntimeException("stub");
    }
    public static List<Map<String, Object>> query(String sql, List<Object> params) {
        throw new RuntimeException("stub");
    }
}
"#,
            ),
            (
                "app/Service.java",
                r#"package app;
import java.io.IOException;
import java.sql.*;
import java.util.*;

public class Service {
    private int instanceCalls = 0;

    public int nextInstanceCount() {
        instanceCalls += 1;
        return instanceCalls;
    }

    public static String callSwappedMultiThrows(String sku, int qty) throws OutOfStock, IOException {
        return RemoteStore.reserveMulti(sku, qty) + "|" + RemoteStore.localClockHelper();
    }

    public static String overloaded(int x) {
        return "int:" + x;
    }

    public static String overloaded(String x) {
        return "str:" + x;
    }

    public static String overloaded(double x) {
        return "dbl:" + x;
    }

    public static String strictInt(int x) {
        return "exact:" + x;
    }

    public static String strictStr(String s) {
        return "exact:" + s;
    }

    public static Map<String, Object> probeJdbcManualTxRefusal() throws SQLException {
        Map<String, Object> out = new LinkedHashMap<>();
        try (Connection conn = Db.getConnection()) {
            try {
                conn.setAutoCommit(false);
                out.put("autoCommitRefused", false);
            } catch (SQLFeatureNotSupportedException e) {
                out.put("autoCommitRefused", true);
            }
            try {
                conn.rollback();
                out.put("rollbackRefused", false);
            } catch (SQLFeatureNotSupportedException e) {
                out.put("rollbackRefused", true);
            }
        }
        return out;
    }

    public static List<Map<String, Object>> dupColumns() {
        return Db.query("select 1 as x, 2 as x", List.of());
    }
}
"#,
            ),
        ],
    );

    // 1a. Unmatched `setup.substitutions` MUST fail closed (`door-invalid-setup`)!
    let bad_sub_setup = DoorSetup {
        file: Some("app/Service.java".into()),
        substitutions: BTreeMap::from([(
            "app/DoesNotExist.java".into(),
            Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("main".into()),
                ..Default::default()
            },
        )]),
        ..Default::default()
    };
    assert_eq!(
        prepare_java_door(
            dir.path(),
            &bad_sub_setup,
            &dir.path().join(JAVA_DOOR_REL_DIR)
        )
        .unwrap_err()
        .to_string(),
        "door-invalid-setup",
        "unmatched setup.substitutions must fail closed"
    );

    // Stand-in answering `reserveMulti`
    let standin_dir = tempdir().unwrap();
    let standin_state = tempdir().unwrap();
    fs::write(
        standin_dir.path().join("standin.py"),
        r#"import json, sys
for raw in sys.stdin:
    f = json.loads(raw)
    if "setup" in f:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    inp = f["call"]["input"]
    print(json.dumps({"id": f["id"], "result": f"ok:{inp['sku']}:{inp['qty']}"}), flush=True)
"#,
    )
    .unwrap();
    let sb = Binding {
        kind: "door".into(),
        start: vec!["python3".into(), "standin.py".into()],
        build: vec![],
        env: vec!["PATH".into(), "HOME".into()],
    };
    fs::write(standin_dir.path().join("app.prompt.md"), "s").unwrap();
    fs::write(
        standin_dir.path().join("pdd.json"),
        serde_json::to_string(&sb).unwrap(),
    )
    .unwrap();
    let sws = Workspace::at(
        standin_dir.path(),
        standin_state.path(),
        BTreeMap::from([("s".into(), sb)]),
    )
    .unwrap();
    let sunit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["standin.py".into()].into(),
        ["pdd.json".into()].into(),
    );
    let ssnap = sunit.capture(standin_dir.path()).unwrap();
    sws.record_pass("s", &ssnap, Origin::LocalPddBuild).unwrap();
    let standin_exec = Executor::verified(
        sws,
        vec![Required {
            stem: "s".into(),
            snapshot: ssnap,
            policy: Policy::default(),
        }],
    )
    .unwrap();

    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt("svc"),
                DoorModule {
                    file: "app/Service.java".into(),
                    operations: BTreeMap::new(),
                    ..Default::default()
                },
            ),
            (
                prompt("remote"),
                DoorModule {
                    file: "app/RemoteStore.java".into(),
                    operations: BTreeMap::from([(
                        "reserveMulti".into(),
                        vec!["sku".into(), "qty".into()],
                    )]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some(prompt("remote")),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::from([(
                        "OUT_OF_STOCK".into(),
                        "app/OutOfStock.java#OutOfStock".into(),
                    )]),
                },
            ),
            (
                prompt("db"),
                DoorModule {
                    file: "app/Db.java".into(),
                    operations: BTreeMap::from([
                        ("getConnection".into(), vec![]),
                        ("query".into(), vec!["sql".into(), "params".into()]),
                    ]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("main".into()),
                        ..Default::default()
                    }),
                    ..Default::default()
                },
            ),
        ]),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };

    let rw = DbGrants {
        read: true,
        write: true,
    };
    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        timeout: Some(Duration::from_secs(15)),
        ..Default::default()
    };
    cfg.databases.insert(
        "main".into(),
        DatabaseResource {
            seed: "create table t(id integer);".into(),
            grants: rw,
            ..Default::default()
        },
    );
    let svc_route = DoorRoute {
        door: "java".into(),
        invokes: [(prompt("remote"), "reserveMulti".into())].into(),
        actions: ["sql.local_query".into()].into(),
        db_grants: BTreeMap::from([("main".into(), rw)]),
        ..Default::default()
    };
    for op in [
        "nextInstanceCount",
        "callSwappedMultiThrows",
        "overloaded",
        "strictInt",
        "strictStr",
        "probeJdbcManualTxRefusal",
        "dupColumns",
    ] {
        cfg.routes
            .insert((prompt("svc"), op.into()), svc_route.clone());
    }
    cfg.routes.insert(
        (prompt("remote"), "reserveMulti".into()),
        DoorRoute {
            door: "remote".into(),
            ..Default::default()
        },
    );

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("remote".into(), standin_exec).unwrap();
    pool.bind(
        "java".into(),
        open_java_exec(dir.path(), state.path(), &setup).unwrap(),
    )
    .unwrap();

    // Multi-exception `throws OutOfStock, IOException` swapped + non-swapped helper observes fixed clock!
    let multi = pool
        .run(
            Call {
                prompt: prompt("svc"),
                op: "callSwappedMultiThrows".into(),
                input: json!({"sku": "tea", "qty": 4}),
            },
            false,
        )
        .unwrap();
    assert_eq!(multi.result, "ok:tea:4|2026-06-15T10:30:00Z");

    // Non-static instance state persists across sequential calls in one persistent JVM!
    let c1 = pool
        .run(
            Call {
                prompt: prompt("svc"),
                op: "nextInstanceCount".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    let c2 = pool
        .run(
            Call {
                prompt: prompt("svc"),
                op: "nextInstanceCount".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(c1.result.as_i64(), Some(1));
    assert_eq!(c2.result.as_i64(), Some(2));

    // Deterministic type-aware overload resolution
    assert_eq!(
        pool.run(
            Call {
                prompt: prompt("svc"),
                op: "overloaded".into(),
                input: json!({"x": 42}),
            },
            false,
        )
        .unwrap()
        .result,
        "int:42"
    );
    assert_eq!(
        pool.run(
            Call {
                prompt: prompt("svc"),
                op: "overloaded".into(),
                input: json!({"x": "hello"}),
            },
            false,
        )
        .unwrap()
        .result,
        "str:hello"
    );
    assert_eq!(
        pool.run(
            Call {
                prompt: prompt("svc"),
                op: "overloaded".into(),
                input: json!({"x": 3.5}),
            },
            false,
        )
        .unwrap()
        .result,
        "dbl:3.5"
    );

    // Strict non-lossy conversions: fractional float into `int` and int into `String` rejected!
    assert_eq!(
        pool.turn(
            Call {
                prompt: prompt("svc"),
                op: "strictInt".into(),
                input: json!({"x": 3.9}),
            },
            false,
        )
        .unwrap_err()
        .to_string(),
        "door-application-error"
    );
    assert_eq!(
        pool.turn(
            Call {
                prompt: prompt("svc"),
                op: "strictStr".into(),
                input: json!({"s": 12345}),
            },
            false,
        )
        .unwrap_err()
        .to_string(),
        "door-application-error"
    );

    // JDBC manual transaction refusal (`setAutoCommit(false)` and `rollback()` throw SQLFeatureNotSupportedException)
    let tx_probe = pool
        .run(
            Call {
                prompt: prompt("svc"),
                op: "probeJdbcManualTxRefusal".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(tx_probe.result["autoCommitRefused"], true);
    assert_eq!(tx_probe.result["rollbackRefused"], true);

    // Duplicate SQL columns in `sqlLocalQuery` map conversion returns `door-application-error`, NOT `door-invalid-frame`!
    let dup_err = pool
        .turn(
            Call {
                prompt: prompt("svc"),
                op: "dupColumns".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(
        dup_err.to_string(),
        "door-application-error",
        "duplicate SQL columns must not be misclassified as door-invalid-frame"
    );

    // 2. Direct wire protocol probes against the built JAR:
    //    - malformed \uZZZZ escape -> clean `door-invalid-frame` (not unhandled JVM crash!)
    //    - structural setup drift -> `door-hash-mismatch`
    //    - repeated `setup` frame -> `door-invalid-frame`
    let jar_path = dir.path().join(JAVA_DOOR_JAR_REL_PATH);
    let send_raw_lines = |lines: &[&str]| -> String {
        let mut child = Command::new("java")
            .arg("-jar")
            .arg(&jar_path)
            .current_dir(dir.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            for line in lines {
                stdin.write_all(line.as_bytes()).unwrap();
                stdin.write_all(b"\n").unwrap();
            }
        }
        let out = child.wait_with_output().unwrap();
        String::from_utf8_lossy(&out.stdout).into_owned()
    };

    // 2a. Malformed \uZZZZ unicode escape -> clean door-invalid-frame
    let bad_u_out = send_raw_lines(&[r#"{"v":"pdd.door.v2","setup":{"file":"\uZZZZ"}}"#]);
    let bad_u_json: Value = serde_json::from_str(bad_u_out.trim()).unwrap();
    assert_eq!(bad_u_json["error"]["code"], "door-invalid-frame");

    // 2b. Structural setup drift -> door-hash-mismatch
    let drift_out = send_raw_lines(&[r#"{"v":"pdd.door.v2","setup":{"file":"app/Other.java"}}"#]);
    let drift_json: Value = serde_json::from_str(drift_out.trim()).unwrap();
    assert_eq!(drift_json["error"]["code"], "door-hash-mismatch");

    // 2c. Repeated setup frame -> door-invalid-frame
    let valid_setup_line = json!({"v": "pdd.door.v2", "setup": setup}).to_string();
    let repeat_out = send_raw_lines(&[&valid_setup_line, &valid_setup_line]);
    let repeat_lines: Vec<&str> = repeat_out.lines().collect();
    assert_eq!(repeat_lines.len(), 2, "got: {repeat_out}");
    let ack1: Value = serde_json::from_str(repeat_lines[0]).unwrap();
    let err2: Value = serde_json::from_str(repeat_lines[1]).unwrap();
    assert_eq!(ack1["setup_ok"], true);
    assert_eq!(err2["error"]["code"], "door-invalid-frame");

    // 3. Unix symlink security: escaping source root symlink + symlinked nested out_dir rejected!
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let outside = tempdir().unwrap();
        fs::write(
            outside.path().join("Secret.java"),
            "public class Secret {}\n",
        )
        .unwrap();

        let sym_proj = tempdir().unwrap();
        symlink(outside.path(), sym_proj.path().join("src")).unwrap();
        let sym_setup = DoorSetup {
            file: Some("src/Secret.java".into()),
            ..Default::default()
        };
        assert_eq!(
            prepare_java_door(
                sym_proj.path(),
                &sym_setup,
                &sym_proj.path().join(JAVA_DOOR_REL_DIR)
            )
            .unwrap_err()
            .to_string(),
            "permission",
            "escaping symlink source root must be rejected"
        );

        // Symlinked intermediate ancestor pointing into managed out_dir's `src/`
        let link_holder = tempdir().unwrap();
        let sneak_link = link_holder.path().join("sneak");
        symlink(dir.path().join(JAVA_DOOR_REL_DIR).join("src"), &sneak_link).unwrap();
        let sneak_out = sneak_link.join("nested_out");
        assert_eq!(
            prepare_java_door(dir.path(), &setup, &sneak_out)
                .unwrap_err()
                .to_string(),
            "permission",
            "symlinked intermediate ancestor into managed dir must be rejected"
        );
    }
}
