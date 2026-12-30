// Prompt: prompts/cli/code-space-jit.prompt.md

use pdd_core::code_jit::*;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader, Write},
    path::Path,
    process::{Command, Stdio},
    sync::{Arc, Mutex},
    thread,
};
use tempfile::TempDir;

fn sha256_file(path: &Path) -> String {
    hex::encode(Sha256::digest(fs::read(path).unwrap()))
}

fn write_files(root: &Path, files: &[(&str, &str)]) -> BTreeMap<String, String> {
    let mut hashes = BTreeMap::new();
    for (rel, body) in files {
        let p = root.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&p, body).unwrap();
        hashes.insert((*rel).to_owned(), sha256_file(&p));
    }
    hashes
}

fn open_door_exec(
    project_root: &Path,
    state_dir: &Path,
    start: Vec<String>,
    setup: Option<&DoorSetup>,
) -> Executor {
    #[allow(unused_mut)]
    let mut env_keys: Vec<String> = ["PATH", "HOME"].map(String::from).to_vec();
    #[cfg(windows)]
    env_keys.extend(
        [
            "SystemRoot",
            "TEMP",
            "TMP",
            "LOCALAPPDATA",
            "USERPROFILE",
            "COMSPEC",
        ]
        .map(String::from),
    );
    let binding = Binding {
        kind: "door".into(),
        start,
        build: vec![],
        env: env_keys,
    };
    fs::write(project_root.join("app.prompt.md"), "shop").unwrap();
    fs::write(project_root.join("source"), "v1").unwrap();
    fs::write(
        project_root.join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )
    .unwrap();
    let ws = Workspace::at(
        project_root,
        state_dir,
        BTreeMap::from([("shop".into(), binding)]),
    )
    .unwrap();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit.capture(project_root).unwrap();
    ws.record_pass("shop", &snapshot, Origin::LocalPddBuild)
        .unwrap();
    let req = vec![Required {
        stem: "shop".into(),
        snapshot,
        policy: Policy::default(),
    }];
    match setup {
        Some(s) => Executor::verified((ws, s.clone()), req).unwrap(),
        None => Executor::verified(ws, req).unwrap(),
    }
}

fn make_stand_in_python(dir: &Path, script: &str) -> Executor {
    fs::create_dir_all(dir).unwrap();
    let state_dir = dir.parent().unwrap().join(format!(
        "{}_state",
        dir.file_name().unwrap().to_string_lossy()
    ));
    fs::create_dir_all(&state_dir).unwrap();
    fs::write(dir.join("stand_in.py"), script).unwrap();
    let py = if cfg!(windows) { "python" } else { "python3" };
    open_door_exec(dir, &state_dir, vec![py.into(), "stand_in.py".into()], None)
}

fn run_raw_door_frames(bin: &Path, cwd: &Path, frames: &[Value]) -> (Vec<Value>, String, i32) {
    let mut child = Command::new(bin)
        .current_dir(cwd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        for f in frames {
            writeln!(stdin, "{}", serde_json::to_string(f).unwrap()).unwrap();
        }
    }
    let stdout = child.stdout.take().unwrap();
    let mut replies = Vec::new();
    for line in BufReader::new(stdout).lines() {
        let line = line.unwrap();
        if !line.trim().is_empty() {
            replies.push(serde_json::from_str(&line).unwrap());
        }
    }
    let out = child.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    (replies, stderr, out.status.code().unwrap_or(-1))
}

#[test]
fn cpp_shop_full_parity_reentrant_multidb_clock_errors_and_stdout_isolation() {
    let tmp = TempDir::new().unwrap();
    let proj = tmp.path().join("cpp_shop");
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&state_dir).unwrap();

    // Real multi-file C++17 project with CMakeLists.txt, include dir, namespaces, std::optional,
    // default args, declared exception class, noisy stdout + stdin attempts, fixed clock, and main().
    let hashes = write_files(
        &proj,
        &[
            (
                "CMakeLists.txt",
                r#"
cmake_minimum_required(VERSION 3.16)
project(cpp_shop CXX)
set(CMAKE_CXX_STANDARD 17)
include_directories(${CMAKE_CURRENT_SOURCE_DIR}/include)
add_compile_definitions(SHOP_BRAND_TAG=77)
"#,
            ),
            (
                "include/errors.hpp",
                r#"#pragma once
#include <stdexcept>
#include <string>

namespace shop {
struct OutOfStock : std::runtime_error {
    explicit OutOfStock(const std::string& msg) : std::runtime_error(msg) {}
};
}
"#,
            ),
            (
                "include/shop.hpp",
                r#"#pragma once
#include "pdd_door.hpp"
#include <optional>
#include <string>

namespace shop {
pdd::Json db_query(const std::string& sql, const pdd::Json& params);
int quote_total(const pdd::Json& lines, std::optional<std::string> coupon);
int apply_coupon(const std::string& code, int subtotal);
pdd::Json take_item(const std::string& sku, int qty);
pdd::Json checkout(const pdd::Json& cart, std::optional<std::string> coupon = std::nullopt);
}
"#,
            ),
            (
                "src/db.cpp",
                r#"#include "shop.hpp"
namespace shop {
pdd::Json db_query(const std::string& sql, const pdd::Json& params) {
    (void)sql;
    (void)params;
    return pdd::Json::object();
}
}
"#,
            ),
            (
                "src/pricing.cpp",
                r#"#include "shop.hpp"
namespace shop {
int quote_total(const pdd::Json& lines, std::optional<std::string> coupon) {
    (void)lines;
    (void)coupon;
    return 999999; // replaced by prompt swap
}
}
"#,
            ),
            (
                "src/coupons.cpp",
                r#"#include "shop.hpp"
#include <iostream>

namespace shop {
int apply_coupon(const std::string& code, int subtotal) {
    // Noisy stdout must be isolated from wire FD!
    std::cout << "DEBUG noisy coupon stdout: " << code << "\n" << std::flush;
    if (code == "SAVE10") {
        return subtotal - 100;
    }
    return subtotal;
}
}
"#,
            ),
            (
                "src/stockroom.cpp",
                r#"#include "shop.hpp"
#include "errors.hpp"
#include <cstdio>
#include <stdexcept>

namespace shop {
pdd::Json take_item(const std::string& sku, int qty) {
    std::printf("DEBUG stockroom stdout sku=%s qty=%d\n", sku.c_str(), qty);
    std::fflush(stdout);
    if (sku == "BOOM") {
        throw std::runtime_error("secret internal db password");
    }
    pdd::Json row_res = db_query(
        "SELECT qty FROM stock WHERE sku = ?",
        pdd::Json::array({pdd::Json(sku)})
    );
    if (row_res["rows"].size() == 0) {
        throw OutOfStock("unknown sku: " + sku);
    }
    int avail = static_cast<int>(row_res["rows"][0][0].as_int());
    if (avail < qty) {
        throw OutOfStock("shortage for " + sku);
    }
    db_query(
        "UPDATE stock SET qty = qty - ? WHERE sku = ?",
        pdd::Json::array({pdd::Json(qty), pdd::Json(sku)})
    );
    return pdd::Json::object({
        {"sku", pdd::Json(sku)},
        {"remaining", pdd::Json(avail - qty)}
    });
}
}
"#,
            ),
            (
                "src/checkout.cpp",
                r#"#include "shop.hpp"
#include "errors.hpp"
#include <chrono>
#include <cstdio>
#include <ctime>
#include <iostream>

namespace shop {
static int g_turn_counter = 0;

pdd::Json checkout(const pdd::Json& cart, std::optional<std::string> coupon) {
    // Attempt noisy stdout AND stdin read — neither may interfere with wire FD!
    std::cout << "noisy checkout log\n" << std::flush;
    int ch = std::getchar();
    (void)ch;

    g_turn_counter += 1;
    int total = quote_total(cart, coupon);

    // Read read-only catalog DB directly via pdd::sql_local_query
    pdd::Json cat = pdd::sql_local_query(
        "catalog",
        "SELECT price FROM items WHERE sku = ?",
        pdd::Json::array({pdd::Json("tea")})
    );
    int catalog_price = static_cast<int>(cat["rows"][0][0].as_int());

    // Also exercise allowlisted `sql.execute` statement!
    pdd::Json stmt_res = pdd::sql_execute(
        "orders",
        "list_stock",
        pdd::Json::array({pdd::Json("tea")})
    );
    int stmt_qty = static_cast<int>(stmt_res[0]["qty"].as_int());

    // Reserve each cart line; catch declared OutOfStock without failing the run!
    bool backordered = false;
    std::string shortage_msg;
    for (size_t i = 0; i < cart.size(); ++i) {
        std::string sku = cart[i]["sku"].as_string();
        int qty = static_cast<int>(cart[i]["qty"].as_int());
        try {
            take_item(sku, qty);
        } catch (const OutOfStock& e) {
            backordered = true;
            shortage_msg = e.what();
        }
    }

    auto now_tp = std::chrono::system_clock::now();
    int64_t chrono_epoch = std::chrono::duration_cast<std::chrono::seconds>(
        now_tp.time_since_epoch()
    ).count();
    int64_t c_epoch = static_cast<int64_t>(std::time(nullptr));
    std::string host_clock = pdd::clock_now();

    return pdd::Json::object({
        {"total", pdd::Json(total)},
        {"turn", pdd::Json(g_turn_counter)},
        {"catalog_price", pdd::Json(catalog_price)},
        {"stmt_qty_before", pdd::Json(stmt_qty)},
        {"backordered", pdd::Json(backordered)},
        {"shortage_msg", pdd::Json(shortage_msg)},
        {"chrono_epoch", pdd::Json(chrono_epoch)},
        {"c_epoch", pdd::Json(c_epoch)},
        {"clock_now", pdd::Json(host_clock)},
        {"brand_tag", pdd::Json(SHOP_BRAND_TAG)}
    });
}

pdd::Json try_illegal_catalog_write(const std::string& sku, int price) {
    return pdd::sql_local_query(
        "catalog",
        "UPDATE items SET price = ? WHERE sku = ?",
        pdd::Json::array({pdd::Json(price), pdd::Json(sku)})
    );
}
}

// Legacy project main() must be renamed cleanly during staging so pdd_door links!
int main() {
    return 0;
}
"#,
            ),
        ],
    );

    let mut setup = DoorSetup {
        file_hashes: Some(hashes),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: true,
        ..Default::default()
    };
    setup.modules.insert(
        "prompts/checkout.prompt.md".into(),
        DoorModule {
            file: "src/checkout.cpp".into(),
            operations: BTreeMap::from([
                ("checkout".into(), vec!["cart".into(), "coupon".into()]),
                (
                    "try_illegal_catalog_write".into(),
                    vec!["sku".into(), "price".into()],
                ),
            ]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/pricing.prompt.md".into(),
        DoorModule {
            file: "src/pricing.cpp".into(),
            operations: BTreeMap::from([(
                "quote_total".into(),
                vec!["lines".into(), "coupon".into()],
            )]),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/pricing.prompt.md".into()),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/coupons.prompt.md".into(),
        DoorModule {
            file: "src/coupons.cpp".into(),
            operations: BTreeMap::from([(
                "apply_coupon".into(),
                vec!["code".into(), "subtotal".into()],
            )]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/db.prompt.md".into(),
        DoorModule {
            file: "src/db.cpp".into(),
            operations: BTreeMap::from([("db_query".into(), vec!["sql".into(), "params".into()])]),
            swap: Some(Substitution {
                kind: "database".into(),
                resource: Some("orders".into()),
                prompt: None,
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/stockroom.prompt.md".into(),
        DoorModule {
            file: "src/stockroom.cpp".into(),
            operations: BTreeMap::from([("take_item".into(), vec!["sku".into(), "qty".into()])]),
            swap: None,
            errors: BTreeMap::from([(
                "OUT_OF_STOCK".into(),
                "include/errors.hpp#shop::OutOfStock".into(),
            )]),
        },
    );

    let out_dir = proj.join(CPP_DOOR_REL_DIR);
    let report = build_cpp_door_with_report(&proj, &setup, &out_dir).unwrap();
    assert!(report.is_cpp);
    assert!(report.binary_path.is_file());
    assert!(report.include_dirs.iter().any(|d| d == "include"));
    assert!(report.defines.contains(&"SHOP_BRAND_TAG=77".to_owned()));
    assert!(!report.recompiled_units.is_empty());

    // Prompt stand-in for `prompts/pricing.prompt.md` that calls back RE-ENTRANTLY into
    // `prompts/coupons.prompt.md` (running inside the SAME persistent C++ door process!).
    let pricing_exec = make_stand_in_python(
        &tmp.path().join("stand_in"),
        r#"import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    cid = req["id"]
    inp = req["call"]["input"]
    subtotal = sum(item["qty"] * 500 for item in inp["lines"])
    coupon = inp.get("coupon")
    if coupon:
        print(json.dumps({"id": cid, "invoke": {
            "prompt": "prompts/coupons.prompt.md",
            "op": "apply_coupon",
            "input": {"code": coupon, "subtotal": subtotal}
        }}), flush=True)
        ans = json.loads(next(sys.stdin))
        subtotal = ans["invoke_result"]
    print(json.dumps({"id": cid, "result": subtotal}), flush=True)
"#,
    );

    let cpp_exec = open_door_exec(
        &proj,
        &state_dir,
        vec![cpp_door_binary_rel_path().into()],
        Some(&setup),
    );

    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: true,
        ..Default::default()
    };
    cfg.statements.insert(
        "list_stock".into(),
        "SELECT qty FROM stock WHERE sku = ?".into(),
    );
    cfg.databases.insert(
        "orders".into(),
        DatabaseResource {
            seed: "CREATE TABLE stock (sku TEXT PRIMARY KEY, qty INTEGER NOT NULL);
                   INSERT INTO stock VALUES ('tea', 5), ('milk', 1);"
                .into(),
            grants: DbGrants {
                read: true,
                write: true,
            },
            ..Default::default()
        },
    );
    cfg.databases.insert(
        "catalog".into(),
        DatabaseResource {
            seed: "CREATE TABLE items (sku TEXT PRIMARY KEY, price INTEGER NOT NULL);
                   INSERT INTO items VALUES ('tea', 500), ('milk', 300);"
                .into(),
            grants: DbGrants {
                read: true,
                write: false,
            },
            ..Default::default()
        },
    );
    cfg.setups.insert("cpp".into(), setup.clone());
    cfg.routes.insert(
        ("prompts/checkout.prompt.md".into(), "checkout".into()),
        DoorRoute {
            door: "cpp".into(),
            invokes: BTreeSet::from([("prompts/pricing.prompt.md".into(), "quote_total".into())]),
            actions: BTreeSet::from([
                "sql.local_query".into(),
                "sql.execute".into(),
                "clock.now".into(),
            ]),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::from([
                (
                    "orders".into(),
                    DbGrants {
                        read: true,
                        write: true,
                    },
                ),
                (
                    "catalog".into(),
                    DbGrants {
                        read: true,
                        write: false,
                    },
                ),
            ]),
        },
    );
    cfg.routes.insert(
        (
            "prompts/checkout.prompt.md".into(),
            "try_illegal_catalog_write".into(),
        ),
        DoorRoute {
            door: "cpp".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::from([(
                "catalog".into(),
                DbGrants {
                    read: true,
                    write: false,
                },
            )]),
        },
    );
    cfg.routes.insert(
        ("prompts/pricing.prompt.md".into(), "quote_total".into()),
        DoorRoute {
            door: "pricing".into(),
            invokes: BTreeSet::from([("prompts/coupons.prompt.md".into(), "apply_coupon".into())]),
            actions: BTreeSet::new(),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::new(),
        },
    );
    cfg.routes.insert(
        ("prompts/coupons.prompt.md".into(), "apply_coupon".into()),
        DoorRoute {
            door: "cpp".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::new(),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::new(),
        },
    );
    cfg.routes.insert(
        ("prompts/stockroom.prompt.md".into(), "take_item".into()),
        DoorRoute {
            door: "cpp".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
            db_grants: BTreeMap::from([(
                "orders".into(),
                DbGrants {
                    read: true,
                    write: true,
                },
            )]),
        },
    );

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("cpp".into(), cpp_exec).unwrap();
    pool.bind("pricing".into(), pricing_exec).unwrap();

    // 1. Persistent 3-step case:
    //    Step 1: checkout with coupon SAVE10 (re-entrant C++ -> pricing prompt -> C++ coupons!)
    //    Step 2: checkout with omitted optional coupon + milk shortage caught by OutOfStock catch block
    //    Step 3: direct stockroom::take_item returning declared OUT_OF_STOCK error (case keeps running!)
    let case_report = pool
        .run_case(
            vec![
                Call {
                    prompt: "prompts/checkout.prompt.md".into(),
                    op: "checkout".into(),
                    // Named parameters supplied in reversed key order!
                    input: json!({
                        "coupon": "SAVE10",
                        "cart": [{"sku": "tea", "qty": 2}]
                    }),
                },
                Call {
                    prompt: "prompts/checkout.prompt.md".into(),
                    op: "checkout".into(),
                    // Omitted std::optional<std::string> coupon!
                    input: json!({
                        "cart": [{"sku": "tea", "qty": 1}, {"sku": "milk", "qty": 5}]
                    }),
                },
                Call {
                    prompt: "prompts/stockroom.prompt.md".into(),
                    op: "take_item".into(),
                    input: json!({"sku": "milk", "qty": 99}),
                },
            ],
            false,
        )
        .unwrap();

    assert!(case_report.persistent_process);
    assert_eq!(case_report.transaction, "retain");
    assert_eq!(case_report.steps.len(), 3);

    // Step 1 assertions
    let s1 = &case_report.steps[0];
    assert!(s1.setup_sent);
    assert!(s1.recorded);
    assert_eq!(s1.clock.as_deref(), Some("2026-06-15T10:30:00Z"));
    assert_eq!(s1.result["total"], 900); // 2 * 500 - 100 (SAVE10 via re-entrant coupons.cpp!)
    assert_eq!(s1.result["turn"], 1);
    assert_eq!(s1.result["catalog_price"], 500);
    assert_eq!(s1.result["stmt_qty_before"], 5);
    assert_eq!(s1.result["backordered"], false);
    assert_eq!(s1.result["chrono_epoch"], 1781519400);
    assert_eq!(s1.result["c_epoch"], 1781519400);
    assert_eq!(s1.result["clock_now"], "2026-06-15T10:30:00Z");
    assert_eq!(s1.result["brand_tag"], 77);
    let rec1 = s1.recording.as_ref().expect("recording populated");
    assert!(!rec1.calls.is_empty());
    assert!(!rec1.db_calls.is_empty());

    // Step 2 assertions (persistent in-memory g_turn_counter == 2; tea decremented from 5->3->2; OutOfStock caught!)
    let s2 = &case_report.steps[1];
    assert_eq!(s2.result["turn"], 2);
    assert_eq!(s2.result["stmt_qty_before"], 3);
    assert_eq!(s2.result["total"], 3000); // (1 + 5) * 500, no coupon
    assert_eq!(s2.result["backordered"], true);
    assert_eq!(s2.result["shortage_msg"], "shortage for milk");

    // Step 3 assertions (declared C++ exception mapped cleanly to OUT_OF_STOCK)
    let s3 = &case_report.steps[2];
    let err3 = s3.error.as_ref().expect("declared error expected");
    assert_eq!(err3.code, "OUT_OF_STOCK");
    assert!(err3.declared);
    assert_eq!(err3.message.as_deref(), Some("shortage for milk"));

    // 2. Write on read-only `catalog` DB must be denied with `door-sql-grant-denied`!
    // (`run_case` tears down persistent door processes on completion, so re-bind for negative turns.)
    let cpp_exec_neg = open_door_exec(
        &proj,
        &state_dir,
        vec![cpp_door_binary_rel_path().into()],
        Some(&setup),
    );
    pool.bind("cpp".into(), cpp_exec_neg).unwrap();
    let grant_err = pool
        .turn(
            Call {
                prompt: "prompts/checkout.prompt.md".into(),
                op: "try_illegal_catalog_write".into(),
                input: json!({"sku": "tea", "price": 1}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(grant_err.to_string(), "door-sql-grant-denied");

    // 3. Undeclared C++ exception (`BOOM`) must be sanitized to `door-application-error`
    //    and NEVER leak `"secret internal db password"`!
    pool.shutdown();
    let cpp_exec_boom = open_door_exec(
        &proj,
        &state_dir,
        vec![cpp_door_binary_rel_path().into()],
        Some(&setup),
    );
    pool.bind("cpp".into(), cpp_exec_boom).unwrap();
    let app_err = pool
        .turn(
            Call {
                prompt: "prompts/stockroom.prompt.md".into(),
                op: "take_item".into(),
                input: json!({"sku": "BOOM", "qty": 1}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(app_err.to_string(), "door-application-error");
    assert!(!app_err.to_string().contains("secret"));

    // 4. Changing ONLY `fixed_time` & `record` runs against the SAME warm binary (0 rebuilds!)
    let mut updated_setup = setup.clone();
    updated_setup.fixed_time = Some("2027-01-01T00:00:00Z".into());
    updated_setup.record = false;
    let warm_report = build_cpp_door_with_report(&proj, &updated_setup, &out_dir).unwrap();
    assert!(
        warm_report.recompiled_units.is_empty(),
        "changing only fixed_time/record must not recompile any unit: {:?}",
        warm_report.recompiled_units
    );
    let (replies, _stderr, exit_code) = run_raw_door_frames(
        &warm_report.binary_path,
        &proj,
        &[
            json!({"v": "pdd.door.v2", "setup": updated_setup}),
            json!({
                "v": "pdd.door.v2",
                "id": 1,
                "call": {
                    "prompt": "prompts/coupons.prompt.md",
                    "op": "apply_coupon",
                    "input": {"code": "SAVE10", "subtotal": 1000}
                }
            }),
        ],
    );
    assert_eq!(exit_code, 0);
    assert_eq!(replies[0]["setup_ok"], true);
    assert_eq!(replies[1]["result"], 900);
}

#[test]
fn cpp_swapped_prompt_declared_error_rethrows_typed_exception_to_cpp_caller() {
    let tmp = TempDir::new().unwrap();
    let proj = tmp.path().join("cpp_rethrow");
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&state_dir).unwrap();

    let hashes = write_files(
        &proj,
        &[
            (
                "include/errors.hpp",
                "#pragma once\n#include <stdexcept>\n#include <string>\nstruct OutOfStock : std::runtime_error { explicit OutOfStock(const std::string& m) : std::runtime_error(m) {} };\n",
            ),
            (
                "src/stockroom.cpp",
                "#include \"errors.hpp\"\n#include <string>\nint take(const std::string& sku) { (void)sku; return 1; }\n",
            ),
            (
                "src/checkout.cpp",
                r#"#include "errors.hpp"
#include "pdd_door.hpp"
#include <string>
int take(const std::string& sku);

pdd::Json buy(const std::string& sku) {
    try {
        int r = take(sku);
        return pdd::Json::object({{"status", "ok"}, {"qty", r}});
    } catch (const OutOfStock& e) {
        return pdd::Json::object({{"status", "caught_typed"}, {"msg", std::string(e.what())}});
    }
}
"#,
            ),
        ],
    );

    let mut setup = DoorSetup {
        file_hashes: Some(hashes),
        ..Default::default()
    };
    setup.modules.insert(
        "prompts/checkout.prompt.md".into(),
        DoorModule {
            file: "src/checkout.cpp".into(),
            operations: BTreeMap::from([("buy".into(), vec!["sku".into()])]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/stockroom.prompt.md".into(),
        DoorModule {
            file: "src/stockroom.cpp".into(),
            operations: BTreeMap::from([("take".into(), vec!["sku".into()])]),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/stockroom.prompt.md".into()),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::from([(
                "OUT_OF_STOCK".into(),
                "include/errors.hpp#OutOfStock".into(),
            )]),
        },
    );

    build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
    let cpp_exec = open_door_exec(
        &proj,
        &state_dir,
        vec![cpp_door_binary_rel_path().into()],
        Some(&setup),
    );
    let stand_in = make_stand_in_python(
        &tmp.path().join("stock_prompt"),
        r#"import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    cid = req["id"]
    print(json.dumps({
        "id": cid,
        "error": {"code": "OUT_OF_STOCK", "declared": True, "message": "prompt says empty"}
    }), flush=True)
"#,
    );

    let mut cfg = DoorConfig::default();
    cfg.setups.insert("cpp".into(), setup);
    cfg.routes.insert(
        ("prompts/checkout.prompt.md".into(), "buy".into()),
        DoorRoute {
            door: "cpp".into(),
            invokes: BTreeSet::from([("prompts/stockroom.prompt.md".into(), "take".into())]),
            actions: BTreeSet::new(),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::new(),
        },
    );
    cfg.routes.insert(
        ("prompts/stockroom.prompt.md".into(), "take".into()),
        DoorRoute {
            door: "stock_prompt".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::new(),
            errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
            db_grants: BTreeMap::new(),
        },
    );

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("cpp".into(), cpp_exec).unwrap();
    pool.bind("stock_prompt".into(), stand_in).unwrap();

    let check = pool
        .turn(
            Call {
                prompt: "prompts/checkout.prompt.md".into(),
                op: "buy".into(),
                input: json!({"sku": "milk"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check.declared_error.as_deref(), Some("OUT_OF_STOCK"));
    assert_eq!(check.transaction, "retain");
    assert_eq!(check.result["status"], "caught_typed");
    assert_eq!(check.result["msg"], "prompt says empty");
}

#[test]
fn c_shop_full_parity_makefile_multidb_clock_declared_errors_and_persistence() {
    let tmp = TempDir::new().unwrap();
    let proj = tmp.path().join("c_shop");
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&state_dir).unwrap();

    // Pure C11 multi-file project with Makefile (-Iinclude -DAPP_VER=99), enum errors,
    // prompt swap, DB swap, persistent static counter, fixed clock, and stdout noise.
    let hashes = write_files(
        &proj,
        &[
            (
                "Makefile",
                "CFLAGS := -std=c11 -Iinclude -DAPP_VER=99\n\nall:\n\t@echo not-executed\n",
            ),
            (
                "include/errors.h",
                r#"#ifndef C_SHOP_ERRORS_H
#define C_SHOP_ERRORS_H
typedef enum {
    ERR_OK = 0,
    ERR_OUT_OF_STOCK = 101
} StockError;
#endif
"#,
            ),
            (
                "include/shop.h",
                r#"#ifndef C_SHOP_H
#define C_SHOP_H
#include "pdd_door.h"
#include "errors.h"

pdd_json_t* db_query(const char* sql, const pdd_json_t* params);
int pricing_quote(const pdd_json_t* lines, const char* coupon);
int coupons_apply(const char* code, int subtotal);
StockError stockroom_take(const char* sku, int qty);
pdd_json_t* checkout_run(const pdd_json_t* cart, const char* coupon);
pdd_json_t* catalog_bad_write(const char* sku, int price);
#endif
"#,
            ),
            (
                "src/db.c",
                r#"#include "shop.h"
pdd_json_t* db_query(const char* sql, const pdd_json_t* params) {
    (void)sql;
    (void)params;
    return pdd_json_object();
}
"#,
            ),
            (
                "src/pricing.c",
                r#"#include "shop.h"
int pricing_quote(const pdd_json_t* lines, const char* coupon) {
    (void)lines;
    (void)coupon;
    return 888888; /* swapped to prompt */
}
"#,
            ),
            (
                "src/coupons.c",
                r#"#include "shop.h"
#include <stdio.h>
#include <string.h>

int coupons_apply(const char* code, int subtotal) {
    printf("DEBUG c coupon stdout: %s\n", code ? code : "(null)");
    fflush(stdout);
    if (code && strcmp(code, "C50") == 0) {
        return subtotal - 50;
    }
    return subtotal;
}
"#,
            ),
            (
                "src/stockroom.c",
                r#"#include "shop.h"
#include <string.h>

StockError stockroom_take(const char* sku, int qty) {
    pdd_json_t* params = pdd_json_array();
    pdd_json_array_push(params, pdd_json_string(sku));
    pdd_json_t* res = db_query("SELECT qty FROM stock WHERE sku = ?", params);
    pdd_json_free(params);
    const pdd_json_t* rows = pdd_json_object_get(res, "rows");
    if (pdd_json_array_len(rows) == 0) {
        pdd_json_free(res);
        pdd_door_set_error_id(ERR_OUT_OF_STOCK, "missing sku");
        return ERR_OUT_OF_STOCK;
    }
    int avail = (int)pdd_json_as_int(pdd_json_array_get(pdd_json_array_get(rows, 0), 0), 0);
    pdd_json_free(res);
    if (avail < qty) {
        pdd_door_set_error_id(ERR_OUT_OF_STOCK, "not enough units");
        return ERR_OUT_OF_STOCK;
    }
    pdd_json_t* up = pdd_json_array();
    pdd_json_array_push(up, pdd_json_int(qty));
    pdd_json_array_push(up, pdd_json_string(sku));
    pdd_json_t* ures = db_query("UPDATE stock SET qty = qty - ? WHERE sku = ?", up);
    pdd_json_free(up);
    pdd_json_free(ures);
    return ERR_OK;
}
"#,
            ),
            (
                "src/checkout.c",
                r#"#include "shop.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static int g_c_turns = 0;

pdd_json_t* checkout_run(const pdd_json_t* cart, const char* coupon) {
    printf("DEBUG noisy C checkout stdout\n");
    fflush(stdout);
    (void)getchar();

    g_c_turns += 1;
    int total = pricing_quote(cart, coupon);

    int backordered = 0;
    size_t n = pdd_json_array_len(cart);
    for (size_t i = 0; i < n; ++i) {
        const pdd_json_t* line = pdd_json_array_get(cart, i);
        const char* sku = pdd_json_as_string(pdd_json_object_get(line, "sku"));
        int qty = (int)pdd_json_as_int(pdd_json_object_get(line, "qty"), 0);
        StockError st = stockroom_take(sku, qty);
        if (st == ERR_OUT_OF_STOCK || pdd_door_last_error_id() == ERR_OUT_OF_STOCK) {
            backordered = 1;
            pdd_door_clear_error();
        }
    }

    pdd_json_t* cparams = pdd_json_array();
    pdd_json_array_push(cparams, pdd_json_string("tea"));
    pdd_json_t* cres = pdd_door_sql_local_query("catalog", "SELECT price FROM items WHERE sku = ?", cparams);
    pdd_json_free(cparams);
    int tea_price = (int)pdd_json_as_int(
        pdd_json_array_get(pdd_json_array_get(pdd_json_object_get(cres, "rows"), 0), 0),
        0
    );
    pdd_json_free(cres);

    time_t t_now = time(NULL);
    char* host_clock = pdd_door_clock_now();

    pdd_json_t* out = pdd_json_object();
    pdd_json_object_set(out, "total", pdd_json_int(total));
    pdd_json_object_set(out, "turn", pdd_json_int(g_c_turns));
    pdd_json_object_set(out, "backordered", pdd_json_bool(backordered));
    pdd_json_object_set(out, "tea_price", pdd_json_int(tea_price));
    pdd_json_object_set(out, "time_epoch", pdd_json_int((int64_t)t_now));
    pdd_json_object_set(out, "clock_now", pdd_json_string(host_clock ? host_clock : ""));
    pdd_json_object_set(out, "app_ver", pdd_json_int(APP_VER));
    free(host_clock);
    return out;
}

pdd_json_t* catalog_bad_write(const char* sku, int price) {
    pdd_json_t* p = pdd_json_array();
    pdd_json_array_push(p, pdd_json_int(price));
    pdd_json_array_push(p, pdd_json_string(sku));
    pdd_json_t* res = pdd_door_sql_local_query("catalog", "UPDATE items SET price = ? WHERE sku = ?", p);
    pdd_json_free(p);
    return res;
}
"#,
            ),
        ],
    );

    let mut setup = DoorSetup {
        file_hashes: Some(hashes),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: true,
        ..Default::default()
    };
    setup.modules.insert(
        "prompts/checkout.prompt.md".into(),
        DoorModule {
            file: "src/checkout.c".into(),
            operations: BTreeMap::from([
                ("checkout_run".into(), vec!["cart".into(), "coupon".into()]),
                (
                    "catalog_bad_write".into(),
                    vec!["sku".into(), "price".into()],
                ),
            ]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/pricing.prompt.md".into(),
        DoorModule {
            file: "src/pricing.c".into(),
            operations: BTreeMap::from([(
                "pricing_quote".into(),
                vec!["lines".into(), "coupon".into()],
            )]),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/pricing.prompt.md".into()),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/coupons.prompt.md".into(),
        DoorModule {
            file: "src/coupons.c".into(),
            operations: BTreeMap::from([(
                "coupons_apply".into(),
                vec!["code".into(), "subtotal".into()],
            )]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/db.prompt.md".into(),
        DoorModule {
            file: "src/db.c".into(),
            operations: BTreeMap::from([("db_query".into(), vec!["sql".into(), "params".into()])]),
            swap: Some(Substitution {
                kind: "database".into(),
                resource: Some("orders".into()),
                prompt: None,
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/stockroom.prompt.md".into(),
        DoorModule {
            file: "src/stockroom.c".into(),
            operations: BTreeMap::from([(
                "stockroom_take".into(),
                vec!["sku".into(), "qty".into()],
            )]),
            swap: None,
            errors: BTreeMap::from([(
                "OUT_OF_STOCK".into(),
                "include/errors.h#ERR_OUT_OF_STOCK".into(),
            )]),
        },
    );

    let out_dir = proj.join(CPP_DOOR_REL_DIR);
    let report = build_cpp_door_with_report(&proj, &setup, &out_dir).unwrap();
    assert!(!report.is_cpp, "pure C project must compile as C, not C++");
    assert!(report.c_compiler.is_some());
    assert!(report.cpp_compiler.is_none());
    assert!(report.defines.contains(&"APP_VER=99".to_owned()));

    let pricing_exec = make_stand_in_python(
        &tmp.path().join("stand_in"),
        r#"import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    cid = req["id"]
    inp = req["call"]["input"]
    subtotal = sum(item["qty"] * 400 for item in inp["lines"])
    coupon = inp.get("coupon")
    if coupon:
        print(json.dumps({"id": cid, "invoke": {
            "prompt": "prompts/coupons.prompt.md",
            "op": "coupons_apply",
            "input": {"code": coupon, "subtotal": subtotal}
        }}), flush=True)
        ans = json.loads(next(sys.stdin))
        subtotal = ans["invoke_result"]
    print(json.dumps({"id": cid, "result": subtotal}), flush=True)
"#,
    );

    let c_exec = open_door_exec(
        &proj,
        &state_dir,
        vec![cpp_door_binary_rel_path().into()],
        Some(&setup),
    );

    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: true,
        ..Default::default()
    };
    cfg.databases.insert(
        "orders".into(),
        DatabaseResource {
            seed: "CREATE TABLE stock (sku TEXT PRIMARY KEY, qty INTEGER NOT NULL);
                   INSERT INTO stock VALUES ('tea', 4), ('milk', 0);"
                .into(),
            grants: DbGrants {
                read: true,
                write: true,
            },
            ..Default::default()
        },
    );
    cfg.databases.insert(
        "catalog".into(),
        DatabaseResource {
            seed: "CREATE TABLE items (sku TEXT PRIMARY KEY, price INTEGER NOT NULL);
                   INSERT INTO items VALUES ('tea', 400);"
                .into(),
            grants: DbGrants {
                read: true,
                write: false,
            },
            ..Default::default()
        },
    );
    cfg.setups.insert("c".into(), setup.clone());
    cfg.routes.insert(
        ("prompts/checkout.prompt.md".into(), "checkout_run".into()),
        DoorRoute {
            door: "c".into(),
            invokes: BTreeSet::from([("prompts/pricing.prompt.md".into(), "pricing_quote".into())]),
            actions: BTreeSet::from(["sql.local_query".into(), "clock.now".into()]),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::from([
                (
                    "orders".into(),
                    DbGrants {
                        read: true,
                        write: true,
                    },
                ),
                (
                    "catalog".into(),
                    DbGrants {
                        read: true,
                        write: false,
                    },
                ),
            ]),
        },
    );
    cfg.routes.insert(
        (
            "prompts/checkout.prompt.md".into(),
            "catalog_bad_write".into(),
        ),
        DoorRoute {
            door: "c".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::from([(
                "catalog".into(),
                DbGrants {
                    read: true,
                    write: false,
                },
            )]),
        },
    );
    cfg.routes.insert(
        ("prompts/pricing.prompt.md".into(), "pricing_quote".into()),
        DoorRoute {
            door: "pricing".into(),
            invokes: BTreeSet::from([("prompts/coupons.prompt.md".into(), "coupons_apply".into())]),
            actions: BTreeSet::new(),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::new(),
        },
    );
    cfg.routes.insert(
        ("prompts/coupons.prompt.md".into(), "coupons_apply".into()),
        DoorRoute {
            door: "c".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::new(),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::new(),
        },
    );
    cfg.routes.insert(
        (
            "prompts/stockroom.prompt.md".into(),
            "stockroom_take".into(),
        ),
        DoorRoute {
            door: "c".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::from(["sql.local_query".into()]),
            errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
            db_grants: BTreeMap::from([(
                "orders".into(),
                DbGrants {
                    read: true,
                    write: true,
                },
            )]),
        },
    );

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("c".into(), c_exec).unwrap();
    pool.bind("pricing".into(), pricing_exec).unwrap();

    let case_report = pool
        .run_case(
            vec![
                Call {
                    prompt: "prompts/checkout.prompt.md".into(),
                    op: "checkout_run".into(),
                    input: json!({
                        "coupon": "C50",
                        "cart": [{"sku": "tea", "qty": 2}]
                    }),
                },
                Call {
                    prompt: "prompts/checkout.prompt.md".into(),
                    op: "checkout_run".into(),
                    input: json!({
                        "cart": [{"sku": "milk", "qty": 1}]
                    }),
                },
                Call {
                    prompt: "prompts/stockroom.prompt.md".into(),
                    op: "stockroom_take".into(),
                    input: json!({"sku": "milk", "qty": 1}),
                },
            ],
            false,
        )
        .unwrap();

    assert!(case_report.persistent_process);
    assert_eq!(case_report.transaction, "retain");
    assert_eq!(case_report.steps[0].result["total"], 750); // 2 * 400 - 50
    assert_eq!(case_report.steps[0].result["turn"], 1);
    assert_eq!(case_report.steps[0].result["backordered"], false);
    assert_eq!(case_report.steps[0].result["tea_price"], 400);
    assert_eq!(case_report.steps[0].result["time_epoch"], 1781519400);
    assert_eq!(
        case_report.steps[0].result["clock_now"],
        "2026-06-15T10:30:00Z"
    );
    assert_eq!(case_report.steps[0].result["app_ver"], 99);

    // Step 2: persistent g_c_turns == 2 and ERR_OUT_OF_STOCK caught & cleared!
    assert_eq!(case_report.steps[1].result["turn"], 2);
    assert_eq!(case_report.steps[1].result["backordered"], true);

    // Step 3: direct stockroom_take returns declared OUT_OF_STOCK!
    let err3 = case_report.steps[2].error.as_ref().unwrap();
    assert_eq!(err3.code, "OUT_OF_STOCK");
    assert!(err3.declared);

    // Read-only catalog write denied (re-bind after `run_case` process teardown)
    let c_exec_neg = open_door_exec(
        &proj,
        &state_dir,
        vec![cpp_door_binary_rel_path().into()],
        Some(&setup),
    );
    pool.bind("c".into(), c_exec_neg).unwrap();
    let denied = pool
        .turn(
            Call {
                prompt: "prompts/checkout.prompt.md".into(),
                op: "catalog_bad_write".into(),
                input: json!({"sku": "tea", "price": 1}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(denied.to_string(), "door-sql-grant-denied");
}

#[test]
fn single_file_c_and_cpp_and_mixed_c_plus_cpp_projects() {
    // 1. Single-file C project
    {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join("single_c");
        fs::create_dir_all(&proj).unwrap();
        let hashes = write_files(
            &proj,
            &[(
                "math.c",
                "int add_scaled(int a, int b, int scale) { return (a + b) * scale; }\n",
            )],
        );
        let setup = DoorSetup {
            file: Some("math.c".into()),
            export: Some("add_scaled".into()),
            params: vec!["a".into(), "b".into(), "scale".into()],
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let bin = build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
        let (replies, _, code) = run_raw_door_frames(
            &bin,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({
                    "v": "pdd.door.v2",
                    "id": 1,
                    "call": {
                        "prompt": "prompts/math.prompt.md",
                        "op": "add_scaled",
                        "input": {"scale": 3, "b": 4, "a": 2}
                    }
                }),
            ],
        );
        assert_eq!(code, 0);
        assert_eq!(replies[0]["setup_ok"], true);
        assert_eq!(replies[1]["result"], 18);
    }

    // 2. Single-file C++ project with default parameter
    {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join("single_cpp");
        fs::create_dir_all(&proj).unwrap();
        let hashes = write_files(
            &proj,
            &[(
                "greeter.cpp",
                r#"#include <string>
std::string greet(const std::string& name, std::string prefix = "Hello") {
    return prefix + ", " + name + "!";
}
"#,
            )],
        );
        let setup = DoorSetup {
            file: Some("greeter.cpp".into()),
            export: Some("greet".into()),
            params: vec!["name".into(), "prefix".into()],
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let bin = build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
        let (replies, _, code) = run_raw_door_frames(
            &bin,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({
                    "v": "pdd.door.v2",
                    "id": 1,
                    "call": {
                        "prompt": "prompts/greeter.prompt.md",
                        "op": "greet",
                        "input": {"name": "Ada"}
                    }
                }),
                json!({
                    "v": "pdd.door.v2",
                    "id": 2,
                    "call": {
                        "prompt": "prompts/greeter.prompt.md",
                        "op": "greet",
                        "input": {"prefix": "Hi", "name": "Grace"}
                    }
                }),
            ],
        );
        assert_eq!(code, 0);
        assert_eq!(replies[1]["result"], "Hello, Ada!");
        assert_eq!(replies[2]["result"], "Hi, Grace!");
    }

    // 3. Mixed C + C++ repository linked together in a single persistent pdd_door binary
    {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join("mixed_c_cpp");
        fs::create_dir_all(&proj).unwrap();
        let hashes = write_files(
            &proj,
            &[
                (
                    "src/c_tax.h",
                    "#pragma once\n#ifdef __cplusplus\nextern \"C\" {\n#endif\nint c_compute_tax(int cents);\n#ifdef __cplusplus\n}\n#endif\n",
                ),
                (
                    "src/c_tax.c",
                    "#include \"c_tax.h\"\nint c_compute_tax(int cents) { return cents / 10; }\n",
                ),
                (
                    "src/cpp_bill.cpp",
                    "#include \"c_tax.h\"\n#include \"pdd_door.hpp\"\npdd::Json bill(int subtotal) { int tax = c_compute_tax(subtotal); return pdd::Json::object({{\"subtotal\", subtotal}, {\"tax\", tax}, {\"total\", subtotal + tax}}); }\n",
                ),
            ],
        );
        let mut setup = DoorSetup {
            file_hashes: Some(hashes),
            ..Default::default()
        };
        setup.modules.insert(
            "prompts/tax.prompt.md".into(),
            DoorModule {
                file: "src/c_tax.c".into(),
                operations: BTreeMap::from([("c_compute_tax".into(), vec!["cents".into()])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        );
        setup.modules.insert(
            "prompts/bill.prompt.md".into(),
            DoorModule {
                file: "src/cpp_bill.cpp".into(),
                operations: BTreeMap::from([("bill".into(), vec!["subtotal".into()])]),
                swap: None,
                errors: BTreeMap::new(),
            },
        );
        let report =
            build_cpp_door_with_report(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
        assert!(report.is_cpp);
        assert!(report.c_compiler.is_some());
        assert!(report.cpp_compiler.is_some());
        let (replies, _, code) = run_raw_door_frames(
            &report.binary_path,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({
                    "v": "pdd.door.v2",
                    "id": 1,
                    "call": {"prompt": "prompts/tax.prompt.md", "op": "c_compute_tax", "input": {"cents": 500}}
                }),
                json!({
                    "v": "pdd.door.v2",
                    "id": 2,
                    "call": {"prompt": "prompts/bill.prompt.md", "op": "bill", "input": {"subtotal": 1000}}
                }),
            ],
        );
        assert_eq!(code, 0);
        assert_eq!(replies[1]["result"], 50);
        assert_eq!(replies[2]["result"]["total"], 1100);
    }
}

#[test]
fn sha256_hash_mismatch_guards_incremental_cache_parallel_lock_and_out_dir_safety() {
    let tmp = TempDir::new().unwrap();
    let proj = tmp.path().join("hash_proj");
    fs::create_dir_all(&proj).unwrap();

    let hashes = write_files(
        &proj,
        &[
            ("include/helper.hpp", "#pragma once\nint helper_val();\n"),
            (
                "src/helper.cpp",
                "#include \"helper.hpp\"\nint helper_val() { return 10; }\n",
            ),
            (
                "src/app.cpp",
                "#include \"helper.hpp\"\nint compute(int x) { return x + helper_val(); }\n",
            ),
        ],
    );

    let mut setup = DoorSetup {
        file_hashes: Some(hashes),
        ..Default::default()
    };
    setup.modules.insert(
        "prompts/app.prompt.md".into(),
        DoorModule {
            file: "src/app.cpp".into(),
            operations: BTreeMap::from([("compute".into(), vec!["x".into()])]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );

    // 1. Out-dir safety: reject project root, src/, target/pdd-door, and unmanaged non-empty dir!
    assert_eq!(
        prepare_cpp_door(&proj, &setup, &proj)
            .unwrap_err()
            .to_string(),
        "permission"
    );
    assert_eq!(
        prepare_cpp_door(&proj, &setup, &proj.join("src"))
            .unwrap_err()
            .to_string(),
        "permission"
    );
    assert_eq!(
        prepare_cpp_door(&proj, &setup, &proj.join("target/pdd-door"))
            .unwrap_err()
            .to_string(),
        "permission"
    );
    let unmanaged = proj.join("unmanaged_dir");
    fs::create_dir_all(&unmanaged).unwrap();
    fs::write(unmanaged.join("precious.txt"), "keep me").unwrap();
    assert_eq!(
        prepare_cpp_door(&proj, &setup, &unmanaged)
            .unwrap_err()
            .to_string(),
        "permission"
    );
    assert_eq!(
        fs::read_to_string(unmanaged.join("precious.txt")).unwrap(),
        "keep me"
    );

    // 2. Build-time SHA-256 mismatch MUST fail closed with `door-hash-mismatch`!
    let mut bad_hash_setup = setup.clone();
    bad_hash_setup.file_hashes.as_mut().unwrap().insert(
        "src/app.cpp".into(),
        "0000000000000000000000000000000000000000000000000000000000000000".into(),
    );
    let out_dir = proj.join(CPP_DOOR_REL_DIR);
    assert_eq!(
        build_cpp_door(&proj, &bad_hash_setup, &out_dir)
            .unwrap_err()
            .to_string(),
        "door-hash-mismatch"
    );

    // 3. Build-time unpinned included header MUST fail closed with `door-hash-mismatch`!
    let mut missing_hdr_pin = setup.clone();
    missing_hdr_pin
        .file_hashes
        .as_mut()
        .unwrap()
        .remove("include/helper.hpp");
    assert_eq!(
        build_cpp_door(&proj, &missing_hdr_pin, &out_dir)
            .unwrap_err()
            .to_string(),
        "door-hash-mismatch"
    );

    // 4. Parallel cold builds on the SAME `out_dir` serialize cleanly under our lock!
    let proj_arc = Arc::new(proj.clone());
    let setup_arc = Arc::new(setup.clone());
    let out_arc = Arc::new(out_dir.clone());
    let handles: Vec<_> = (0..3)
        .map(|_| {
            let p = Arc::clone(&proj_arc);
            let s = Arc::clone(&setup_arc);
            let o = Arc::clone(&out_arc);
            thread::spawn(move || build_cpp_door(&p, &s, &o))
        })
        .collect();
    for h in handles {
        assert!(h.join().unwrap().unwrap().is_file());
    }

    // Warm build recompiles ZERO units!
    let warm = build_cpp_door_with_report(&proj, &setup, &out_dir).unwrap();
    assert!(
        warm.recompiled_units.is_empty(),
        "warm build must recompile 0 units: {:?}",
        warm.recompiled_units
    );

    // 5. Runtime tampering AFTER build MUST fail closed on setup frame with `door-hash-mismatch`!
    fs::write(
        proj.join("src/helper.cpp"),
        "#include \"helper.hpp\"\nint helper_val() { return 999; }\n",
    )
    .unwrap();
    let (tampered_replies, _, _) = run_raw_door_frames(
        &warm.binary_path,
        &proj,
        &[json!({"v": "pdd.door.v2", "setup": setup})],
    );
    assert_eq!(tampered_replies.len(), 1);
    assert_eq!(tampered_replies[0]["error"]["code"], "door-hash-mismatch");

    // 6. Updating `file_hashes` for the 1 edited file triggers incremental recompile of ONLY
    //    `project/src/helper.cpp` + `pdd_shim/pdd_door_main.cpp` (leaving `src/app.cpp` and
    //    `pdd_door_runtime.c` cached)!
    let mut updated_setup = setup.clone();
    updated_setup.file_hashes.as_mut().unwrap().insert(
        "src/helper.cpp".into(),
        sha256_file(&proj.join("src/helper.cpp")),
    );
    let incr = build_cpp_door_with_report(&proj, &updated_setup, &out_dir).unwrap();
    assert!(incr
        .recompiled_units
        .iter()
        .any(|u| u == "project/src/helper.cpp"));
    assert!(
        !incr
            .recompiled_units
            .iter()
            .any(|u| u == "project/src/app.cpp"),
        "untouched src/app.cpp must stay cached: {:?}",
        incr.recompiled_units
    );
    assert!(
        !incr
            .recompiled_units
            .iter()
            .any(|u| u == "pdd_shim/pdd_door_runtime.c"),
        "runtime.c must stay cached: {:?}",
        incr.recompiled_units
    );

    let (ok_replies, _, code) = run_raw_door_frames(
        &incr.binary_path,
        &proj,
        &[
            json!({"v": "pdd.door.v2", "setup": updated_setup}),
            json!({
                "v": "pdd.door.v2",
                "id": 1,
                "call": {"prompt": "prompts/app.prompt.md", "op": "compute", "input": {"x": 5}}
            }),
        ],
    );
    assert_eq!(code, 0);
    assert_eq!(ok_replies[1]["result"], 1004);
}

#[test]
fn crash_signal_isolation_protocol_guards_and_cli_builder_entrypoint() {
    let tmp = TempDir::new().unwrap();
    let proj = tmp.path().join("crash_proj");
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&state_dir).unwrap();

    let hashes = write_files(
        &proj,
        &[(
            "src/faulty.c",
            r#"#include "pdd_door.h"
#include <signal.h>
#include <stdlib.h>

int write_then_crash(int mode) {
    pdd_json_t* p = pdd_json_array();
    pdd_json_array_push(p, pdd_json_string("should_rollback"));
    pdd_json_t* r = pdd_door_sql_local_query("orders", "INSERT INTO log(msg) VALUES (?)", p);
    pdd_json_free(p);
    pdd_json_free(r);
    if (mode == 1) {
        abort();
    }
    if (mode == 2) {
        raise(SIGSEGV);
    }
    return 42;
}

int count_logs(void) {
    pdd_json_t* p = pdd_json_array();
    pdd_json_t* r = pdd_door_sql_local_query("orders", "SELECT COUNT(*) FROM log", p);
    pdd_json_free(p);
    int cnt = (int)pdd_json_as_int(
        pdd_json_array_get(pdd_json_array_get(pdd_json_object_get(r, "rows"), 0), 0),
        -1
    );
    pdd_json_free(r);
    return cnt;
}
"#,
        )],
    );

    let mut setup = DoorSetup {
        file_hashes: Some(hashes),
        ..Default::default()
    };
    setup.modules.insert(
        "prompts/faulty.prompt.md".into(),
        DoorModule {
            file: "src/faulty.c".into(),
            operations: BTreeMap::from([
                ("write_then_crash".into(), vec!["mode".into()]),
                ("count_logs".into(), vec![]),
            ]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );

    // Exercise `run_cpp_door_build_cli` (the exact entrypoint invoked by `pdd __pdd-door-build-cpp`)!
    static ENV_LOCK: Mutex<()> = Mutex::new(());
    let _env_guard = ENV_LOCK.lock().unwrap();
    let setup_file = tmp.path().join("door-setup.json");
    fs::write(&setup_file, serde_json::to_vec(&setup).unwrap()).unwrap();
    std::env::set_var("PDD_DOOR_SETUP", &setup_file);
    run_cpp_door_build_cli(&proj, &[]).unwrap();
    // Reject escaping `--out` path
    assert_eq!(
        run_cpp_door_build_cli(&proj, &["--out".into(), "../escape".into()])
            .unwrap_err()
            .to_string(),
        "permission"
    );
    std::env::remove_var("PDD_DOOR_SETUP");
    drop(_env_guard);

    let bin = proj.join(cpp_door_binary_rel_path());
    assert!(bin.is_file());

    // 1. Signal crash (`SIGABRT` and `SIGSEGV`) must be isolated as `door-application-error`
    //    AND roll back DB writes!
    for crash_mode in [1, 2] {
        let exec = open_door_exec(
            &proj,
            &state_dir,
            vec![cpp_door_binary_rel_path().into()],
            Some(&setup),
        );
        let mut cfg = DoorConfig {
            local_test_mode: true,
            record: true,
            ..Default::default()
        };
        cfg.databases.insert(
            "orders".into(),
            DatabaseResource {
                seed: "CREATE TABLE log (msg TEXT NOT NULL);".into(),
                grants: DbGrants {
                    read: true,
                    write: true,
                },
                ..Default::default()
            },
        );
        cfg.setups.insert("c".into(), setup.clone());
        cfg.routes.insert(
            ("prompts/faulty.prompt.md".into(), "write_then_crash".into()),
            DoorRoute {
                door: "c".into(),
                invokes: BTreeSet::new(),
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
            ("prompts/faulty.prompt.md".into(), "count_logs".into()),
            DoorRoute {
                door: "c".into(),
                invokes: BTreeSet::new(),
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

        let mut pool = DoorPool::new(cfg, "").unwrap();
        pool.bind("c".into(), exec).unwrap();
        let err = pool
            .turn(
                Call {
                    prompt: "prompts/faulty.prompt.md".into(),
                    op: "write_then_crash".into(),
                    input: json!({"mode": crash_mode}),
                },
                false,
            )
            .unwrap_err();
        assert_eq!(
            err.to_string(),
            "door-application-error",
            "crash mode {crash_mode} must isolate cleanly as door-application-error"
        );
        // Re-bind a fresh door process onto the SAME pool & mounted scratch DB and call
        // `count_logs()` to prove the crash rolled back the pre-crash INSERT!
        pool.shutdown();
        let verify_exec = open_door_exec(
            &proj,
            &state_dir,
            vec![cpp_door_binary_rel_path().into()],
            Some(&setup),
        );
        pool.bind("c".into(), verify_exec).unwrap();
        let count_check = pool
            .turn(
                Call {
                    prompt: "prompts/faulty.prompt.md".into(),
                    op: "count_logs".into(),
                    input: json!({}),
                },
                false,
            )
            .unwrap();
        assert_eq!(
            count_check.result, 0,
            "DB write before crash mode {crash_mode} must have rolled back"
        );
    }

    // 2. Protocol frame guards: repeated setup, string id, duplicate keys, NUL key smuggling,
    //    id=0, non-monotonic id, >2^53-1 id -> door-invalid-frame; dropped/mismatched setup -> door-hash-mismatch
    let run_raw_lines = |lines: &[&str]| -> (Vec<Value>, String, i32) {
        let mut child = Command::new(&bin)
            .current_dir(&proj)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let mut stdin = child.stdin.take().unwrap();
            for l in lines {
                writeln!(stdin, "{l}").unwrap();
            }
        }
        let stdout = child.stdout.take().unwrap();
        let mut replies = Vec::new();
        for line in BufReader::new(stdout).lines() {
            let line = line.unwrap();
            if !line.trim().is_empty() {
                replies.push(serde_json::from_str(&line).unwrap());
            }
        }
        let out = child.wait_with_output().unwrap();
        (
            replies,
            String::from_utf8_lossy(&out.stderr).into_owned(),
            out.status.code().unwrap_or(-1),
        )
    };
    let setup_line = serde_json::to_string(&json!({"v": "pdd.door.v2", "setup": setup})).unwrap();

    for (label, bad_line) in [
        ("repeated_setup", setup_line.as_str()),
        (
            "string_id",
            r#"{"v":"pdd.door.v2","id":"1","call":{"prompt":"prompts/faulty.prompt.md","op":"count_logs","input":{}}}"#,
        ),
        (
            "duplicate_key",
            r#"{"v":"pdd.door.v2","id":1,"id":2,"call":{"prompt":"prompts/faulty.prompt.md","op":"count_logs","input":{}}}"#,
        ),
        (
            "nul_key_smuggling",
            r#"{"v":"pdd.door.v2","id\u0000x":1,"call":{"prompt":"prompts/faulty.prompt.md","op":"count_logs","input":{}}}"#,
        ),
        (
            "zero_id",
            r#"{"v":"pdd.door.v2","id":0,"call":{"prompt":"prompts/faulty.prompt.md","op":"count_logs","input":{}}}"#,
        ),
        (
            "overflow_safe_int_id",
            r#"{"v":"pdd.door.v2","id":9007199254740992,"call":{"prompt":"prompts/faulty.prompt.md","op":"count_logs","input":{}}}"#,
        ),
    ] {
        let (_, stderr_bad, code_bad) = run_raw_lines(&[&setup_line, bad_line]);
        assert_ne!(code_bad, 0, "{label} must exit non-zero");
        assert!(
            stderr_bad.contains("door-invalid-frame"),
            "{label} expected door-invalid-frame, got stderr={stderr_bad}"
        );
    }

    // Non-monotonic id (id=2 then id=2)
    let call2 = r#"{"v":"pdd.door.v2","id":2,"call":{"prompt":"prompts/faulty.prompt.md","op":"count_logs","input":{}}}"#;
    let (_, stderr_nm, code_nm) = run_raw_lines(&[&setup_line, call2, call2]);
    assert_ne!(code_nm, 0);
    assert!(
        stderr_nm.contains("door-invalid-frame"),
        "stderr={stderr_nm}"
    );

    // Dropped file_hashes at runtime -> door-hash-mismatch
    let mut dropped_hashes = setup.clone();
    dropped_hashes.file_hashes = None;
    let (drop_replies, _, _) = run_raw_door_frames(
        &bin,
        &proj,
        &[json!({"v": "pdd.door.v2", "setup": dropped_hashes})],
    );
    assert_eq!(drop_replies[0]["error"]["code"], "door-hash-mismatch");

    // Mutated setup modules at runtime -> setup fingerprint mismatch -> door-hash-mismatch
    let mut altered_setup = setup.clone();
    altered_setup.modules.insert(
        "prompts/extra.prompt.md".into(),
        DoorModule {
            file: "src/faulty.c".into(),
            operations: BTreeMap::new(),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    let (fp_replies, _, _) = run_raw_door_frames(
        &bin,
        &proj,
        &[json!({"v": "pdd.door.v2", "setup": altered_setup})],
    );
    assert_eq!(fp_replies[0]["error"]["code"], "door-hash-mismatch");

    assert_eq!(DOOR_BUILD_CPP_ARG, "__pdd-door-build-cpp");
}

#[test]
fn c_swapped_prompt_declared_error_preserves_message_and_id() {
    let tmp = TempDir::new().unwrap();
    let proj = tmp.path().join("c_rethrow");
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&state_dir).unwrap();

    let hashes = write_files(
        &proj,
        &[
            (
                "include/errors.h",
                "#ifndef ERR_H\n#define ERR_H\ntypedef enum { ERR_OK = 0, ERR_OUT_OF_STOCK = 101 } StockError;\n#endif\n",
            ),
            (
                "src/stockroom.c",
                "#include \"errors.h\"\nStockError take_stock(const char* sku) { (void)sku; return ERR_OK; }\n",
            ),
            (
                "src/checkout.c",
                r#"#include "errors.h"
#include "pdd_door.h"
StockError take_stock(const char* sku);

pdd_json_t* buy(const char* sku) {
    StockError st = take_stock(sku);
    pdd_json_t* out = pdd_json_object();
    if (st == ERR_OUT_OF_STOCK && pdd_door_last_error_id() == ERR_OUT_OF_STOCK) {
        pdd_json_object_set(out, "status", pdd_json_string("caught_c_enum"));
        pdd_json_object_set(out, "declared", pdd_json_bool(pdd_door_last_error_declared()));
        pdd_json_object_set(out, "msg", pdd_json_string(pdd_door_last_error_message() ? pdd_door_last_error_message() : ""));
        pdd_door_clear_error();
        return out;
    }
    pdd_json_object_set(out, "status", pdd_json_string("ok"));
    return out;
}
"#,
            ),
        ],
    );

    let mut setup = DoorSetup {
        file_hashes: Some(hashes),
        ..Default::default()
    };
    setup.modules.insert(
        "prompts/checkout.prompt.md".into(),
        DoorModule {
            file: "src/checkout.c".into(),
            operations: BTreeMap::from([("buy".into(), vec!["sku".into()])]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    setup.modules.insert(
        "prompts/stockroom.prompt.md".into(),
        DoorModule {
            file: "src/stockroom.c".into(),
            operations: BTreeMap::from([("take_stock".into(), vec!["sku".into()])]),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some("prompts/stockroom.prompt.md".into()),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::from([(
                "OUT_OF_STOCK".into(),
                "include/errors.h#ERR_OUT_OF_STOCK".into(),
            )]),
        },
    );

    build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
    let c_exec = open_door_exec(
        &proj,
        &state_dir,
        vec![cpp_door_binary_rel_path().into()],
        Some(&setup),
    );
    let stand_in = make_stand_in_python(
        &tmp.path().join("c_stock_prompt"),
        r#"import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if "setup" in req:
        print(json.dumps({"v": "pdd.door.v2", "setup_ok": True}), flush=True)
        continue
    cid = req["id"]
    print(json.dumps({
        "id": cid,
        "error": {"code": "OUT_OF_STOCK", "declared": True, "message": "c prompt out of milk"}
    }), flush=True)
"#,
    );

    let mut cfg = DoorConfig::default();
    cfg.setups.insert("c".into(), setup);
    cfg.routes.insert(
        ("prompts/checkout.prompt.md".into(), "buy".into()),
        DoorRoute {
            door: "c".into(),
            invokes: BTreeSet::from([("prompts/stockroom.prompt.md".into(), "take_stock".into())]),
            actions: BTreeSet::new(),
            errors: BTreeSet::new(),
            db_grants: BTreeMap::new(),
        },
    );
    cfg.routes.insert(
        ("prompts/stockroom.prompt.md".into(), "take_stock".into()),
        DoorRoute {
            door: "stock_prompt".into(),
            invokes: BTreeSet::new(),
            actions: BTreeSet::new(),
            errors: BTreeSet::from(["OUT_OF_STOCK".into()]),
            db_grants: BTreeMap::new(),
        },
    );

    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("c".into(), c_exec).unwrap();
    pool.bind("stock_prompt".into(), stand_in).unwrap();

    let check = pool
        .turn(
            Call {
                prompt: "prompts/checkout.prompt.md".into(),
                op: "buy".into(),
                input: json!({"sku": "milk"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check.declared_error.as_deref(), Some("OUT_OF_STOCK"));
    assert_eq!(check.transaction, "retain");
    assert_eq!(check.result["status"], "caught_c_enum");
    assert_eq!(check.result["declared"], true);
    assert_eq!(check.result["msg"], "c prompt out of milk");
}

#[test]
fn security_include_escapes_runtime_isolation_c99_nested_templates_and_unmatched_swap() {
    // 1. Fail-closed `#include` escapes (`../`, `/etc/hosts`, `#include_next`, macro include,
    //    ISO digraph `%:include`, C++14 digit sep `1'000`, C++11 raw string `R"(")`)
    for (name, body, extra_files) in [
        (
            "parent_escape",
            "#include \"../../../etc/passwd\"\nint f(int x) { return x; }\n",
            &[][..],
        ),
        (
            "decoy_parent_escape",
            "#include \"../../../../../include/decoy.h\"\nint f(int x) { return x; }\n",
            &[("include/decoy.h", "#define DECOY 1\n")][..],
        ),
        (
            "abs_escape",
            "#include \"/etc/hosts\"\nint f(int x) { return x; }\n",
            &[][..],
        ),
        (
            "include_next",
            "#include_next <stdio.h>\nint f(int x) { return x; }\n",
            &[][..],
        ),
        (
            "digraph_include",
            "%:include \"../../../etc/passwd\"\nint f(int x) { return x; }\n",
            &[][..],
        ),
        (
            "digit_sep_bypass",
            "int k = 1'000;\n#include \"../../../etc/passwd\"\nint f(int x) { return x + k; }\n",
            &[][..],
        ),
        (
            "raw_string_bypass",
            "const char* r = R\"(\")\";\n#include \"../../../etc/passwd\"\nint f(int x) { (void)r; return x; }\n",
            &[][..],
        ),
        (
            "wide_char_comment_bypass",
            "int a = L'x'; const char* p = \"'/*\";\n#include \"../../../etc/passwd\"\n// */\nint f(int x) { (void)a; (void)p; return x; }\n",
            &[][..],
        ),
        (
            "prefixed_raw_string_bypass",
            "const wchar_t* s = LR\"(\"/*)\";\n#include \"../../../etc/passwd\"\n// */\nint f(int x) { (void)s; return x; }\n",
            &[][..],
        ),
        (
            "trigraph_include_bypass",
            "??=include \"../../../etc/passwd\"\nint f(int x) { return x; }\n",
            &[][..],
        ),
        (
            "trigraph_splice_bypass",
            "#inc??/\nlude \"../../../etc/passwd\"\nint f(int x) { return x; }\n",
            &[][..],
        ),
        (
            "cpp17_trigraph_comment_bypass",
            "const char* s = \"a??/\"; const char* t = \"/*\";\n#include_next <stdio.h>\n// */\nint f(int x) { (void)s; (void)t; return x; }\n",
            &[][..],
        ),
        (
            "macro_include",
            "#define H <stdio.h>\n#include H\nint f(int x) { return x; }\n",
            &[][..],
        ),
    ] {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join(name);
        fs::create_dir_all(&proj).unwrap();
        let mut files: Vec<(&str, &str)> = vec![("src/a.c", body)];
        files.extend_from_slice(extra_files);
        let hashes = write_files(&proj, &files);
        let setup = DoorSetup {
            file: Some("src/a.c".into()),
            export: Some("f".into()),
            params: vec!["x".into()],
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let err = build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR))
            .unwrap_err()
            .to_string();
        assert_eq!(err, "door-hash-mismatch", "case={name}");
    }

    // 2. Trusted `pdd_door_runtime.c` isolated from user `-std=c99`, shadowing `include/signal.h`,
    //    and malicious `-Dpdd_protocol_fail=puts` define!
    {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join("c99_isolated");
        fs::create_dir_all(&proj).unwrap();
        let hashes = write_files(
            &proj,
            &[
                (
                    "Makefile",
                    "CFLAGS := -std=c99 -Iinclude -Dpdd_protocol_fail=puts -DUSER_VAL=7\n",
                ),
                (
                    "include/signal.h",
                    "#error user signal.h must never shadow system signal.h inside pdd_door_runtime.c\n",
                ),
                (
                    "src/app.c",
                    "#if 0\n#include \"signal.h\"\n#endif\n#include <local_tag.h>\nint calc(int x) { return x + USER_VAL + LOCAL_TAG; }\n",
                ),
                (
                    "include/local_tag.h",
                    "#define LOCAL_TAG 3\n",
                ),
            ],
        );
        let setup = DoorSetup {
            file: Some("src/app.c".into()),
            export: Some("calc".into()),
            params: vec!["x".into()],
            file_hashes: Some(hashes.clone()),
            ..Default::default()
        };
        // Unpinned angled project header `<local_tag.h>` must fail closed!
        let mut missing_angled_pin = setup.clone();
        missing_angled_pin
            .file_hashes
            .as_mut()
            .unwrap()
            .remove("include/local_tag.h");
        assert_eq!(
            build_cpp_door(&proj, &missing_angled_pin, &proj.join(CPP_DOOR_REL_DIR))
                .unwrap_err()
                .to_string(),
            "door-hash-mismatch"
        );
        let bin = build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
        // Verify `include/signal.h` was ACTUALLY staged on disk without breaking `pdd_door_runtime.c`!
        assert!(proj
            .join(CPP_DOOR_REL_DIR)
            .join("project/include/signal.h")
            .is_file());
        let (replies, _, code) = run_raw_door_frames(
            &bin,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({
                    "v": "pdd.door.v2",
                    "id": 1,
                    "call": {"prompt": "prompts/app.prompt.md", "op": "calc", "input": {"x": 5}}
                }),
            ],
        );
        assert_eq!(code, 0);
        assert_eq!(replies[1]["result"], 15);
    }

    // 2b. Mutable C `char*` and mutable `pdd_json_t*` parameters, `const pdd_json_t*` return (zero
    //     double-free!), `enum` parameter types, multi-line `#define` preamble, AND non-ASCII
    //     workspace path (`café`)!
    {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join("café_c_edge");
        fs::create_dir_all(&proj).unwrap();
        let hashes = write_files(
            &proj,
            &[
                (
                    "include/kind.h",
                    "#ifndef KIND_H\n#define KIND_H\nenum Mode { MODE_A = 1, MODE_B = 2 };\n#endif\n",
                ),
                (
                    "src/mut.c",
                    r#"#define ADD_WRAP(a, b) \
    ((a) + (b))
#include "kind.h"
#include "pdd_door.h"
#include <time.h>

pdd_json_t* mutate_inputs(char* label, pdd_json_t* payload) {
    if (label && label[0] != '\0') {
        label[0] = 'X';
    }
    if (payload && pdd_json_type(payload) == PDD_JSON_OBJECT) {
        pdd_json_object_set(payload, "edited_label", pdd_json_string(label ? label : ""));
        pdd_json_object_set(payload, "mutated", pdd_json_bool(1));
        pdd_json_object_set(payload, "sum", pdd_json_int(ADD_WRAP(2, 3)));
        pdd_json_object_set(payload, "ts", pdd_json_int((int64_t)time(NULL)));
        return payload;
    }
    return pdd_json_null();
}

const pdd_json_t* echo_borrowed(const pdd_json_t* payload) {
    return payload;
}

int mode_plus(enum Mode m, int x) {
    return ADD_WRAP((int)m, x);
}
"#,
                ),
            ],
        );
        let mut setup = DoorSetup {
            file_hashes: Some(hashes),
            fixed_time: Some("2026-06-15T10:30:00Z".into()),
            ..Default::default()
        };
        setup.modules.insert(
            "prompts/mut.prompt.md".into(),
            DoorModule {
                file: "src/mut.c".into(),
                operations: BTreeMap::from([
                    (
                        "mutate_inputs".into(),
                        vec!["label".into(), "payload".into()],
                    ),
                    ("echo_borrowed".into(), vec!["payload".into()]),
                    ("mode_plus".into(), vec!["m".into(), "x".into()]),
                ]),
                swap: None,
                errors: BTreeMap::from([("M".into(), "include/kind.h#MODE_B".into())]),
            },
        );
        let bin = build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
        let (replies, _, code) = run_raw_door_frames(
            &bin,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({
                    "v": "pdd.door.v2",
                    "id": 1,
                    "call": {
                        "prompt": "prompts/mut.prompt.md",
                        "op": "mutate_inputs",
                        "input": {"label": "hello", "payload": {"orig": 1}}
                    }
                }),
                json!({
                    "v": "pdd.door.v2",
                    "id": 2,
                    "call": {
                        "prompt": "prompts/mut.prompt.md",
                        "op": "echo_borrowed",
                        "input": {"payload": {"nested": [1, 2, 3]}}
                    }
                }),
                json!({
                    "v": "pdd.door.v2",
                    "id": 3,
                    "call": {
                        "prompt": "prompts/mut.prompt.md",
                        "op": "mode_plus",
                        "input": {"m": 1, "x": 10}
                    }
                }),
            ],
        );
        assert_eq!(code, 0);
        assert_eq!(replies[1]["result"]["orig"], 1);
        assert_eq!(replies[1]["result"]["edited_label"], "Xello");
        assert_eq!(replies[1]["result"]["mutated"], true);
        assert_eq!(replies[1]["result"]["sum"], 5);
        assert_eq!(replies[1]["result"]["ts"], 1781519400);
        assert_eq!(replies[2]["result"], json!({"nested": [1, 2, 3]}));
        assert_eq!(replies[3]["result"], 11);
    }

    // 2c. Angled `#include <hdr.h>` resolves via `-I` dirs ONLY (not `from_rel.parent()`)
    {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join("angled_order");
        fs::create_dir_all(&proj).unwrap();
        let hashes = write_files(
            &proj,
            &[
                ("Makefile", "CFLAGS := -Iinclude\n"),
                ("include/cfg.h", "#define CFG_VAL 100\n"),
                (
                    "src/a.c",
                    "#include <cfg.h>\nint get_cfg(void) { return CFG_VAL; }\n",
                ),
            ],
        );
        // Place an unpinned decoy `src/cfg.h` in `src/` — angled `<cfg.h>` must pick `include/cfg.h`,
        // NEVER trigger a false hash mismatch on `src/cfg.h`, and rebuild when `include/cfg.h` changes!
        fs::write(proj.join("src/cfg.h"), "#define CFG_VAL 999\n").unwrap();
        let mut setup = DoorSetup {
            file: Some("src/a.c".into()),
            export: Some("get_cfg".into()),
            file_hashes: Some(hashes),
            ..Default::default()
        };
        let out_dir = proj.join(CPP_DOOR_REL_DIR);
        let bin = build_cpp_door(&proj, &setup, &out_dir).unwrap();
        let (r1, _, c1) = run_raw_door_frames(
            &bin,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "p", "op": "get_cfg", "input": {}}}),
            ],
        );
        assert_eq!(c1, 0);
        assert_eq!(r1[1]["result"], 100);

        fs::write(proj.join("include/cfg.h"), "#define CFG_VAL 200\n").unwrap();
        setup.file_hashes.as_mut().unwrap().insert(
            "include/cfg.h".into(),
            sha256_file(&proj.join("include/cfg.h")),
        );
        let rep = build_cpp_door_with_report(&proj, &setup, &out_dir).unwrap();
        assert!(rep.recompiled_units.iter().any(|u| u == "project/src/a.c"));
        let (r2, _, c2) = run_raw_door_frames(
            &rep.binary_path,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "p", "op": "get_cfg", "input": {}}}),
            ],
        );
        assert_eq!(c2, 0);
        assert_eq!(r2[1]["result"], 200);
    }

    // 3. C++17 nested template parameter AND return (`std::optional<std::vector<int>>`) + unmatched swap fails closed
    {
        let tmp = TempDir::new().unwrap();
        let proj = tmp.path().join("cpp_nested_tpl");
        fs::create_dir_all(&proj).unwrap();
        let hashes = write_files(
            &proj,
            &[(
                "src/sum.cpp",
                r#"#include <optional>
#include <vector>

std::optional<std::vector<int>> scale_items(std::optional<std::vector<int>> items, int mult) {
    if (!items.has_value()) return std::nullopt;
    std::vector<int> out;
    for (int v : *items) out.push_back(v * mult);
    return out;
}
"#,
            )],
        );
        let setup = DoorSetup {
            file: Some("src/sum.cpp".into()),
            export: Some("scale_items".into()),
            params: vec!["items".into(), "mult".into()],
            file_hashes: Some(hashes.clone()),
            ..Default::default()
        };
        let bin = build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR)).unwrap();
        let (replies, _, code) = run_raw_door_frames(
            &bin,
            &proj,
            &[
                json!({"v": "pdd.door.v2", "setup": setup}),
                json!({
                    "v": "pdd.door.v2",
                    "id": 1,
                    "call": {"prompt": "prompts/sum.prompt.md", "op": "scale_items", "input": {"items": [2, 3, 5], "mult": 4}}
                }),
                json!({
                    "v": "pdd.door.v2",
                    "id": 2,
                    "call": {"prompt": "prompts/sum.prompt.md", "op": "scale_items", "input": {"mult": 4}}
                }),
            ],
        );
        assert_eq!(code, 0);
        assert_eq!(replies[1]["result"], json!([8, 12, 20]));
        assert_eq!(replies[2]["result"], Value::Null);

        // Unmatched swapped operation must fail closed with `door-invalid-setup`!
        let mut bad_swap = DoorSetup {
            file_hashes: Some(hashes),
            ..Default::default()
        };
        bad_swap.modules.insert(
            "prompts/sum.prompt.md".into(),
            DoorModule {
                file: "src/sum.cpp".into(),
                operations: BTreeMap::from([("nonexistent_fn".into(), vec!["x".into()])]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/sum.prompt.md".into()),
                    resource: None,
                    ..Default::default()
                }),
                errors: BTreeMap::new(),
            },
        );
        assert_eq!(
            prepare_cpp_door(&proj, &bad_swap, &proj.join(CPP_DOOR_REL_DIR))
                .unwrap_err()
                .to_string(),
            "door-invalid-setup"
        );
    }

    // 4. Symlinked project file and symlinked out_dir must be rejected fail-closed (Unix)
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let tmp = TempDir::new().unwrap();
        let outside = tmp.path().join("outside.c");
        fs::write(&outside, "int f(int x) { return x; }\n").unwrap();
        let proj = tmp.path().join("sym_proj");
        fs::create_dir_all(proj.join("src")).unwrap();
        symlink(&outside, proj.join("src/f.c")).unwrap();
        let setup = DoorSetup {
            file: Some("src/f.c".into()),
            export: Some("f".into()),
            params: vec!["x".into()],
            file_hashes: Some(BTreeMap::from([("src/f.c".into(), sha256_file(&outside))])),
            ..Default::default()
        };
        assert_eq!(
            build_cpp_door(&proj, &setup, &proj.join(CPP_DOOR_REL_DIR))
                .unwrap_err()
                .to_string(),
            "door-hash-mismatch"
        );

        let sym_out = tmp.path().join("real_out");
        fs::create_dir_all(&sym_out).unwrap();
        let link_out = proj.join("link_out");
        symlink(&sym_out, &link_out).unwrap();
        assert_eq!(
            prepare_cpp_door(&proj, &setup, &link_out)
                .unwrap_err()
                .to_string(),
            "permission"
        );
    }
}
