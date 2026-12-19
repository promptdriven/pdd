//! #4136: plan bounded migration batches from code imports, and extract the contracts of the
//! code that keeps running. The `shop` fixture has checkout → pricing + inventory → db, a
//! two-module cycle in `src/orders/`, and an unrelated `src/report.js`.

use pdd_core::migrate::{
    format_migration_plan, plan_prompt_batches, MigrationPlan, PlanLimits, PlanRequest,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

fn fixture_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/migration-plan/shop")
}

fn load(dir: &Path, prefix: &str, out: &mut BTreeMap<String, String>) {
    for entry in fs::read_dir(dir).expect("read dir") {
        let entry = entry.expect("entry");
        let name = entry.file_name().to_string_lossy().into_owned();
        let rel = if prefix.is_empty() {
            name.clone()
        } else {
            format!("{prefix}/{name}")
        };
        if entry.file_type().expect("type").is_dir() {
            load(&entry.path(), &rel, out);
        } else {
            out.insert(rel, fs::read_to_string(entry.path()).expect("read"));
        }
    }
}

fn shop() -> BTreeMap<String, String> {
    let mut files = BTreeMap::new();
    load(&fixture_root().join("repo"), "", &mut files);
    files
}

#[derive(Default)]
struct Opts {
    modules: BTreeMap<String, Vec<String>>,
    import_map: BTreeMap<String, String>,
    limits: PlanLimits,
    order: Option<Vec<String>>,
    active: BTreeSet<String>,
}

fn plan_with(files: &BTreeMap<String, String>, selections: &[&str], opts: &Opts) -> MigrationPlan {
    let list: Vec<String> = opts
        .order
        .clone()
        .unwrap_or_else(|| files.keys().cloned().collect());
    let read = |p: &str| files.get(p).cloned();
    let selections: Vec<String> = selections.iter().map(|s| s.to_string()).collect();
    plan_prompt_batches(&PlanRequest {
        files: &list,
        read: &read,
        selections: &selections,
        modules: &opts.modules,
        import_map: &opts.import_map,
        active: &opts.active,
        limits: opts.limits,
    })
}

fn plan(files: &BTreeMap<String, String>, selections: &[&str]) -> MigrationPlan {
    plan_with(files, selections, &Opts::default())
}

fn role<'a>(plan: &'a MigrationPlan, id: &str) -> Option<&'a str> {
    plan.modules.iter().find(|m| m.id == id).map(|m| m.role)
}

fn codes(plan: &MigrationPlan) -> Vec<(&str, &str, Option<&str>)> {
    plan.diagnostics
        .iter()
        .map(|d| (d.code, d.severity, d.module.as_deref()))
        .collect()
}

#[test]
fn checkout_alone_keeps_pricing_and_inventory_as_code() {
    let files = shop();
    let plan = plan(&files, &["src/checkout.js"]);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    assert_eq!(role(&plan, "src/checkout.js"), Some("selected"));
    assert_eq!(role(&plan, "src/pricing.js"), Some("code"));
    assert_eq!(role(&plan, "src/inventory.js"), Some("code"));
    // inventory's own database dependency stays inside inventory's code.
    assert_eq!(role(&plan, "src/db.js"), None);
    assert_eq!(plan.batches.len(), 1);
    let batch = &plan.batches[0];
    assert_eq!(batch.modules, ["src/checkout.js"]);
    assert!(batch.prerequisites.is_empty());
    let refs: Vec<_> = batch
        .contract_refs
        .iter()
        .map(|r| (r.module.as_str(), r.route, r.names.clone()))
        .collect();
    assert_eq!(
        refs,
        [
            ("src/inventory.js", "code", vec!["reserve".to_string()]),
            ("src/pricing.js", "code", vec!["quote".to_string()]),
        ]
    );
    let checkout = plan
        .modules
        .iter()
        .find(|m| m.id == "src/checkout.js")
        .expect("checkout");
    assert_eq!(checkout.operations, ["src/checkout.js#checkout"]);
    assert_eq!(checkout.exports[0].signature.as_deref(), Some("cart"));
    let inventory = plan
        .modules
        .iter()
        .find(|m| m.id == "src/inventory.js")
        .expect("inventory");
    assert_eq!(inventory.domain_errors, ["OUT_OF_STOCK"]);
    assert_eq!(plan.build_inputs.len(), 1);
    assert_eq!(plan.build_inputs[0].path, "package.json");
}

#[test]
fn published_sample_plans_match_the_fixtures() {
    let files = shop();
    // The last sample treats pricing as an already active prompt.
    let active_pricing = Opts {
        active: BTreeSet::from(["src/pricing.js".to_string()]),
        ..Opts::default()
    };
    for (name, selection, opts) in [
        (
            "expected-checkout.json",
            "src/checkout.js",
            &Opts::default(),
        ),
        ("expected-pricing.json", "src/pricing.js", &Opts::default()),
        (
            "expected-orders.json",
            "src/orders/place.js",
            &Opts::default(),
        ),
        (
            "expected-checkout-active-pricing.json",
            "src/checkout.js",
            &active_pricing,
        ),
    ] {
        let got = format_migration_plan(&plan_with(&files, &[selection], opts));
        let path = fixture_root().join(name);
        if std::env::var_os("PDD_WRITE_FIXTURES").is_some() {
            fs::write(&path, &got).expect("write fixture");
        }
        let want = fs::read_to_string(&path).unwrap_or_default();
        assert_eq!(
            got, want,
            "{name}: run with PDD_WRITE_FIXTURES=1 to refresh the published sample"
        );
    }
}

#[test]
fn a_cycle_is_selected_together() {
    let files = shop();
    let plan = plan(&files, &["src/orders/place.js#place"]);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    assert_eq!(plan.batches.len(), 1);
    let batch = &plan.batches[0];
    assert!(batch.cycle);
    assert_eq!(
        batch.modules,
        ["src/orders/notify.js", "src/orders/place.js"]
    );
    assert_eq!(batch.contract_refs.len(), 1);
    assert_eq!(batch.contract_refs[0].module, "src/pricing.js");
    let scc: BTreeSet<_> = plan.modules.iter().filter_map(|m| m.scc.clone()).collect();
    assert_eq!(scc.len(), 1);
}

#[test]
fn an_oversized_cycle_is_blocked_but_an_unrelated_branch_still_runs() {
    let files = shop();
    let opts = Opts {
        limits: PlanLimits {
            max_batch_files: 1,
            ..PlanLimits::default()
        },
        ..Opts::default()
    };
    let plan = plan_with(&files, &["src/orders/place.js", "src/checkout.js"], &opts);
    let over = plan
        .diagnostics
        .iter()
        .find(|d| d.code == "component-over-budget")
        .expect("over budget");
    assert_eq!(over.severity, "error");
    assert!(
        over.message.contains("cycle of 2 modules"),
        "{}",
        over.message
    );
    assert_eq!(over.options.len(), 2, "{:?}", over.options);
    assert!(
        over.options[0].contains("src/orders/notify.js -> src/orders/place.js"),
        "{:?}",
        over.options
    );
    assert_eq!(
        plan.blocked,
        ["src/orders/notify.js", "src/orders/place.js"]
    );
    let checkout = plan
        .batches
        .iter()
        .find(|b| b.modules == ["src/checkout.js"])
        .expect("checkout batch");
    assert!(!checkout.blocked);
}

#[test]
fn plan_identity_is_stable_and_scoped() {
    let files = shop();
    let base = plan(&files, &["src/checkout.js"]);

    let mut shuffled: Vec<String> = files.keys().cloned().collect();
    shuffled.reverse();
    shuffled.rotate_left(3);
    let again = plan_with(
        &files,
        &["src/checkout.js"],
        &Opts {
            order: Some(shuffled),
            ..Opts::default()
        },
    );
    assert_eq!(again.plan_id, base.plan_id);

    let mut unrelated = files.clone();
    unrelated.insert(
        "src/report.js".into(),
        "export function report() { return 0; }\n".into(),
    );
    assert_eq!(plan(&unrelated, &["src/checkout.js"]).plan_id, base.plan_id);

    let pricing = |plan: &MigrationPlan| {
        plan.modules
            .iter()
            .find(|m| m.id == "src/pricing.js")
            .cloned()
            .expect("pricing")
    };
    let mut impl_only = files.clone();
    impl_only.insert(
        "src/pricing.js".into(),
        "export function quote(lines) {\n  let sum = 0;\n  for (const l of lines) sum += l.price * l.qty;\n  return sum;\n}\n".into(),
    );
    let after_impl = plan(&impl_only, &["src/checkout.js"]);
    assert_eq!(
        pricing(&after_impl).contract_digest,
        pricing(&base).contract_digest
    );
    assert_ne!(
        pricing(&after_impl).implementation_digest,
        pricing(&base).implementation_digest
    );
    assert_eq!(
        after_impl.batches[0].key, base.batches[0].key,
        "an implementation-only edit keeps the batch reusable"
    );
    assert_ne!(after_impl.plan_id, base.plan_id);

    let mut contract = files.clone();
    contract.insert(
        "src/pricing.js".into(),
        "export function quote(lines, currency) {\n  return 0;\n}\n".into(),
    );
    let after_contract = plan(&contract, &["src/checkout.js"]);
    assert_ne!(
        pricing(&after_contract).contract_digest,
        pricing(&base).contract_digest
    );
    assert_ne!(after_contract.batches[0].key, base.batches[0].key);
}

#[test]
fn an_unresolved_required_import_blocks_its_consumers() {
    let mut files = shop();
    files.insert(
        "src/broken.js".into(),
        "import { gone } from './missing.js';\nexport function broken() { return gone; }\n".into(),
    );
    files.insert(
        "src/uses-broken.js".into(),
        "import { broken } from './broken.js';\nexport function use() { return broken(); }\n"
            .into(),
    );
    files.insert(
        "src/lazy.js".into(),
        "export function lazy() { return import('./maybe.js'); }\n".into(),
    );
    let plan = plan(
        &files,
        &[
            "src/uses-broken.js",
            "src/broken.js",
            "src/lazy.js",
            "src/report.js",
        ],
    );
    let unresolved = plan
        .diagnostics
        .iter()
        .find(|d| d.code == "unresolved-import" && d.severity == "error")
        .expect("unresolved");
    assert_eq!(unresolved.module.as_deref(), Some("src/broken.js"));
    assert_eq!(unresolved.path.as_deref(), Some("src/broken.js"));
    assert_eq!(unresolved.line, Some(1));
    assert_eq!(unresolved.specifier.as_deref(), Some("./missing.js"));
    let waiting = plan
        .diagnostics
        .iter()
        .find(|d| d.code == "blocked-prerequisite")
        .expect("consumer waits");
    assert_eq!(waiting.module.as_deref(), Some("src/uses-broken.js"));
    // A missing optional (lazy) import stays visible but does not block.
    let optional = plan
        .diagnostics
        .iter()
        .find(|d| d.module.as_deref() == Some("src/lazy.js"))
        .expect("optional");
    assert_eq!(
        (optional.code, optional.severity),
        ("unresolved-import", "warning")
    );
    assert_eq!(plan.blocked, ["src/broken.js", "src/uses-broken.js"]);
    let report = plan
        .batches
        .iter()
        .find(|b| b.modules == ["src/report.js"])
        .expect("report");
    assert!(!report.blocked);
}

#[test]
fn a_name_the_code_dependency_does_not_export_is_a_missing_contract() {
    let mut files = shop();
    files.insert(
        "src/checkout.js".into(),
        "import { quote, discount } from './pricing.js';\nexport function checkout(cart) { return quote(cart.lines) - discount(cart); }\n".into(),
    );
    let plan = plan(&files, &["src/checkout.js"]);
    assert_eq!(
        codes(&plan),
        [("missing-contract", "error", Some("src/checkout.js"))]
    );
    assert!(plan.diagnostics[0]
        .message
        .contains("no export named discount"));
    assert_eq!(plan.blocked, ["src/checkout.js"]);
}

#[test]
fn dynamic_loading_and_ambiguous_paths_are_named() {
    let mut files = shop();
    files.insert(
        "src/plugin.js".into(),
        "export function load(name) { return require(name); }\n".into(),
    );
    files.insert("src/util.js".into(), "export const a = 1;\n".into());
    files.insert("src/util.ts".into(), "export const a = 2;\n".into());
    files.insert(
        "src/twice.js".into(),
        "import { a } from './util';\nexport function twice() { return a * 2; }\n".into(),
    );
    let plan = plan(&files, &["src/plugin.js", "src/twice.js"]);
    assert_eq!(
        codes(&plan),
        [
            ("dynamic-require", "error", Some("src/plugin.js")),
            ("ambiguous-import", "error", Some("src/twice.js"))
        ]
    );
    assert_eq!(plan.diagnostics[1].options, ["src/util.js", "src/util.ts"]);

    // An explicit mapping settles the ambiguous import.
    let opts = Opts {
        import_map: BTreeMap::from([("./util".to_string(), "src/util.ts".to_string())]),
        ..Opts::default()
    };
    let plan = plan_with(&files, &["src/twice.js"], &opts);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    assert_eq!(plan.batches[0].contract_refs[0].module, "src/util.ts");
}

#[test]
fn an_explicit_multi_file_module_moves_together() {
    let mut files = shop();
    files.insert("src/cart/index.js".into(), "import { line } from './line.js';\nexport function cart(items) { return items.map(line); }\n".into());
    files.insert("src/cart/line.js".into(), "import { quote } from '../pricing.js';\nexport function line(item) { return quote([item]); }\n".into());
    let opts = Opts {
        modules: BTreeMap::from([(
            "cart".to_string(),
            vec![
                "src/cart/index.js".to_string(),
                "src/cart/line.js".to_string(),
            ],
        )]),
        ..Opts::default()
    };
    let plan = plan_with(&files, &["src/cart/line.js"], &opts);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    let cart = plan.modules.iter().find(|m| m.id == "cart").expect("cart");
    assert_eq!(cart.role, "selected");
    assert_eq!(cart.files.len(), 2);
    assert_eq!(plan.batches[0].files, 2);
    assert_eq!(plan.batches[0].contract_refs[0].module, "src/pricing.js");
}

#[test]
fn prompt_owned_dependencies_are_prompt_ports() {
    let mut files = shop();
    files.insert(
        "src/pricing.js".into(),
        format!(
            "// Prompt: prompts/pricing.prompt.md\n\n{}",
            files["src/pricing.js"]
        ),
    );
    let plan = plan(&files, &["src/checkout.js", "src/pricing.js"]);
    assert_eq!(
        codes(&plan),
        [("already-prompt", "warning", Some("src/pricing.js"))]
    );
    let pricing = plan.batches[0]
        .contract_refs
        .iter()
        .find(|r| r.module == "src/pricing.js")
        .expect("pricing");
    assert_eq!(pricing.route, "prompt");
    assert_eq!(role(&plan, "src/pricing.js"), Some("prompt"));
}

#[test]
fn a_large_graph_is_planned_within_the_read_limit() {
    let mut files = BTreeMap::new();
    for i in 0..1500 {
        let next = if i + 1 < 1500 {
            format!("import {{ f{} }} from './m{}.js';\n", i + 1, i + 1)
        } else {
            String::new()
        };
        files.insert(
            format!("src/m{i}.js"),
            format!("{next}export function f{i}() {{ return {i}; }}\n"),
        );
    }
    let plan = plan(&files, &["src/m0.js"]);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    assert_eq!(plan.batches.len(), 1);
    assert_eq!(plan.modules.len(), 2);

    let opts = Opts {
        limits: PlanLimits {
            max_modules_read: 100,
            ..PlanLimits::default()
        },
        ..Opts::default()
    };
    let plan = plan_with(&files, &["src/m0.js"], &opts);
    assert_eq!(codes(&plan), [("read-limit", "error", None)]);
}

#[test]
fn an_unknown_selection_is_reported() {
    let files = shop();
    let plan = plan(&files, &["src/nope.js"]);
    assert_eq!(codes(&plan), [("unknown-selection", "error", None)]);
    assert!(plan.batches.is_empty());
}

#[test]
fn effects_and_typescript_returns_are_part_of_the_boundary() {
    let mut files = shop();
    files.insert(
        "src/store.ts".into(),
        "import { readFile } from 'node:fs/promises';\nimport Database from 'better-sqlite3';\nexport async function load(path: string): Promise<string> {\n  return readFile(path, 'utf8');\n}\n".into(),
    );
    files.insert(
        "src/app.ts".into(),
        "import { load } from './store';\nexport function app() { return load('x'); }\n".into(),
    );
    let plan = plan(&files, &["src/app.ts"]);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    let store = plan
        .modules
        .iter()
        .find(|m| m.id == "src/store.ts")
        .expect("store");
    assert_eq!(store.role, "code");
    assert_eq!(store.effects, ["filesystem"]);
    assert_eq!(store.externals, ["better-sqlite3", "fs"]);
    assert_eq!(store.exports[0].returns.as_deref(), Some("Promise<string>"));
}

#[test]
fn a_code_route_pins_every_file_it_runs() {
    // #4138: checkout's inventory route also runs db.js, so a host must check db.js before it
    // runs inventory. Replacing db.js moves the pins but schedules no migration of db.js.
    let files = shop();
    let base = plan(&files, &["src/checkout.js"]);
    let inventory = |plan: &MigrationPlan| {
        plan.batches[0]
            .contract_refs
            .iter()
            .find(|r| r.module == "src/inventory.js")
            .cloned()
            .expect("inventory route")
    };
    let before = inventory(&base);
    assert_eq!(before.route, "code");
    let pinned: Vec<&str> = before.pins.iter().map(|p| p.path.as_str()).collect();
    assert_eq!(pinned, vec!["src/db.js", "src/inventory.js"]);

    let mut replaced = files.clone();
    replaced.insert(
        "src/db.js".into(),
        "export async function query(sql, params) {\n  return [];\n}\n".into(),
    );
    let after = plan(&replaced, &["src/checkout.js"]);
    assert_ne!(inventory(&after).pins, before.pins);
    assert_eq!(
        inventory(&after).implementation_digest,
        before.implementation_digest
    );
    assert_eq!(after.batches[0].key, base.batches[0].key);
    assert_eq!(after.batches.len(), 1);
    assert!(after
        .batches
        .iter()
        .all(|b| !b.modules.iter().any(|m| m == "src/db.js")));

    // A prompt-owned dependency is a contract boundary: nothing behind it is pinned.
    let mut owned = files.clone();
    owned.insert(
        "src/inventory.js".into(),
        format!(
            "// Prompt: prompts/inventory.prompt.md\n{}",
            files["src/inventory.js"]
        ),
    );
    let prompt_route = inventory(&plan(&owned, &["src/checkout.js"]));
    assert_eq!(prompt_route.route, "prompt");
    assert!(prompt_route.pins.is_empty());
}
