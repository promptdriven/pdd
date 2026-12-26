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
    active: BTreeSet<String>,
    modules: BTreeMap<String, Vec<String>>,
    import_map: BTreeMap<String, String>,
    limits: PlanLimits,
    order: Option<Vec<String>>,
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
fn active_prompt_dependencies_are_prompt_ports() {
    let mut files = shop();
    files.insert(
        "src/pricing.js".into(),
        format!(
            "// Prompt: prompts/pricing.prompt.md\n\n{}",
            files["src/pricing.js"]
        ),
    );
    files.insert("prompts/pricing.prompt.md".into(), "# pricing\n".into());
    let opts = Opts {
        active: ["src/pricing.js".to_string()].into(),
        ..Opts::default()
    };
    let plan = plan_with(&files, &["src/checkout.js", "src/pricing.js"], &opts);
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
    owned.insert("prompts/inventory.prompt.md".into(), "# inventory\n".into());
    // Owned but not active: it still runs as code, so its files are pinned.
    let still_code = inventory(&plan(&owned, &["src/checkout.js"]));
    assert_eq!(still_code.route, "code");
    let paths: Vec<&str> = still_code.pins.iter().map(|p| p.path.as_str()).collect();
    assert_eq!(paths, vec!["src/db.js", "src/inventory.js"]);
    let opts = Opts {
        active: ["src/inventory.js".to_string()].into(),
        ..Opts::default()
    };
    let prompt_route = inventory(&plan_with(&owned, &["src/checkout.js"], &opts));
    assert_eq!(prompt_route.route, "prompt");
    assert!(prompt_route.pins.is_empty());
}

// Review of #4250: each case below reproduced a wrong plan before the fix.

fn repo(entries: &[(&str, &str)]) -> BTreeMap<String, String> {
    entries
        .iter()
        .map(|(p, t)| (p.to_string(), t.to_string()))
        .collect()
}

fn batch_of<'a>(
    plan: &'a MigrationPlan,
    module: &str,
) -> Option<&'a pdd_core::migrate::PlannedBatch> {
    plan.batches
        .iter()
        .find(|b| b.modules.iter().any(|m| m == module))
}

fn has(plan: &MigrationPlan, code: &str, module: &str) -> bool {
    plan.diagnostics
        .iter()
        .any(|d| d.code == code && d.module.as_deref() == Some(module))
}

#[test]
fn an_import_without_spaces_keeps_the_cycle_whole() {
    let files = repo(&[
        (
            "a.js",
            "import{b}from'./b.js';export function a(){return b()}\n",
        ),
        (
            "b.js",
            "import { a } from './a.js';\nexport function b() { return a(); }\n",
        ),
    ]);
    let plan = self::plan(&files, &["a.js"]);
    assert_eq!(plan.batches.len(), 1, "{:?}", plan.batches);
    assert_eq!(plan.batches[0].modules, ["a.js", "b.js"]);
    assert!(plan.batches[0].cycle);
}

#[test]
fn concatenated_specifiers_are_reported_and_strings_are_not_imports() {
    let files = repo(&[
        (
            "load.js",
            "export function load(name) { return require('./plugins/' + name); }\n",
        ),
        (
            "lazy.js",
            "export function lazy(name) { return import('./plugins/' + name); }\n",
        ),
        (
            "doc.js",
            "export const help = \"See require('./missing')\";\nexport const tpl = `import x from './gone.js'`;\n",
        ),
    ]);
    let plan = self::plan(&files, &["load.js", "lazy.js", "doc.js"]);
    assert_eq!(
        codes(&plan),
        [
            ("dynamic-import", "warning", Some("lazy.js")),
            ("dynamic-require", "error", Some("load.js")),
        ]
    );
    assert_eq!(plan.blocked, ["load.js"]);
    assert!(plan.edges.is_empty(), "{:?}", plan.edges);
}

#[test]
fn a_regex_literal_does_not_hide_the_next_import() {
    let files = repo(&[
        (
            "a.js",
            "const re = /a\\/*b/;\nimport { b } from './b.js';\nexport function a(s) { return re.test(s) && b(); }\n",
        ),
        ("b.js", "export function b() { return 1; } // */\n"),
    ]);
    let plan = self::plan(&files, &["a.js"]);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    assert_eq!(plan.batches[0].contract_refs[0].module, "b.js");
}

#[test]
fn a_broken_code_dependency_blocks_its_consumer_but_not_a_separate_module() {
    let mut files = shop();
    files.insert(
        "src/db.js".into(),
        "import { open } from './driver.js';\nexport function query(sql, args) { return open().all(sql, args); }\n".into(),
    );
    let plan = self::plan(&files, &["src/checkout.js", "src/report.js"]);
    assert!(
        has(&plan, "broken-dependency", "src/checkout.js"),
        "{:?}",
        plan.diagnostics
    );
    assert!(has(&plan, "unresolved-import", "src/db.js"));
    assert_eq!(plan.blocked, ["src/checkout.js"]);
    assert!(batch_of(&plan, "src/checkout.js").unwrap().blocked);
    assert!(!batch_of(&plan, "src/report.js").unwrap().blocked);
}

#[test]
fn a_module_with_a_missing_file_is_blocked() {
    let files = shop();
    let opts = Opts {
        modules: BTreeMap::from([(
            "pricing".to_string(),
            vec!["src/pricing.js".to_string(), "src/gone.js".to_string()],
        )]),
        ..Opts::default()
    };
    let plan = plan_with(&files, &["pricing"], &opts);
    assert!(has(&plan, "unknown-module-file", "pricing"));
    assert_eq!(plan.blocked, ["pricing"]);
}

#[test]
fn selecting_a_dependency_still_checks_the_names_it_exports() {
    let mut files = shop();
    files.insert(
        "src/pricing.js".into(),
        "export function price(lines) { return 0; }\n".into(),
    );
    let plan = self::plan(&files, &["src/checkout.js", "src/pricing.js"]);
    assert!(
        has(&plan, "missing-contract", "src/checkout.js"),
        "{:?}",
        plan.diagnostics
    );
    assert!(plan.blocked.contains(&"src/checkout.js".to_string()));
}

#[test]
fn a_name_must_come_from_the_imported_file_or_its_reexports() {
    let mut files = shop();
    files.insert(
        "src/price.js".into(),
        "export function base() { return 1; }\n".into(),
    );
    files.insert(
        "src/unrelated.js".into(),
        "export function quote() { return 2; }\n".into(),
    );
    files.insert(
        "src/checkout.js".into(),
        "import { quote } from './price.js';\nexport function checkout(cart) { return quote(cart); }\n".into(),
    );
    let opts = Opts {
        modules: BTreeMap::from([(
            "pricing".to_string(),
            vec!["src/price.js".to_string(), "src/unrelated.js".to_string()],
        )]),
        ..Opts::default()
    };
    let plan = plan_with(&files, &["src/checkout.js"], &opts);
    assert!(
        has(&plan, "missing-contract", "src/checkout.js"),
        "{:?}",
        plan.diagnostics
    );

    // A star re-export of a file that has the name is fine.
    files.insert("src/price.js".into(), "export * from './impl.js';\n".into());
    files.insert(
        "src/impl.js".into(),
        "export function quote() { return 3; }\n".into(),
    );
    let plan = self::plan(&files, &["src/checkout.js"]);
    assert!(
        !has(&plan, "missing-contract", "src/checkout.js"),
        "{:?}",
        plan.diagnostics
    );
}

#[test]
fn a_file_can_belong_to_only_one_module_and_must_be_eligible() {
    let mut files = shop();
    files.insert(
        "fixtures/price.js".into(),
        "export function quote() { return 1; }\n".into(),
    );
    let opts = Opts {
        modules: BTreeMap::from([
            ("cart".to_string(), vec!["src/pricing.js".to_string()]),
            ("shipping".to_string(), vec!["src/pricing.js".to_string()]),
            ("fixture".to_string(), vec!["fixtures/price.js".to_string()]),
        ]),
        ..Opts::default()
    };
    let plan = plan_with(&files, &["cart", "shipping", "fixture"], &opts);
    assert!(
        has(&plan, "conflicting-module-file", "cart"),
        "{:?}",
        plan.diagnostics
    );
    assert!(has(&plan, "conflicting-module-file", "shipping"));
    assert!(has(&plan, "unsupported-module-file", "fixture"));
    assert!(plan.batches.iter().all(|b| b.blocked), "{:?}", plan.batches);
}

#[test]
fn an_unknown_operation_is_reported_and_not_planned() {
    let files = shop();
    let plan = self::plan(&files, &["src/checkout.js#typo"]);
    assert_eq!(codes(&plan), [("unknown-operation", "error", None)]);
    assert!(plan.batches.is_empty());
    let plan = self::plan(&files, &["src/checkout.js#checkout"]);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    assert_eq!(plan.batches[0].modules, ["src/checkout.js"]);
}

#[test]
fn a_caller_key_follows_its_prerequisites_interface_but_not_its_body() {
    let base = shop();
    let key = |files: &BTreeMap<String, String>| {
        batch_of(
            &self::plan(files, &["src/checkout.js", "src/pricing.js"]),
            "src/checkout.js",
        )
        .unwrap()
        .key
        .clone()
    };
    let before = key(&base);
    let mut body = base.clone();
    body.insert(
        "src/pricing.js".into(),
        "export function quote(lines) {\n  return 0;\n}\n".into(),
    );
    assert_eq!(key(&body), before);
    let mut sig = base.clone();
    sig.insert(
        "src/pricing.js".into(),
        "export function quote(lines, tax) {\n  return 0;\n}\n".into(),
    );
    assert_ne!(key(&sig), before);
}

#[test]
fn a_typed_arrow_return_is_part_of_the_contract() {
    let ret = |t: &str| {
        let files = repo(&[
            (
                "p.ts",
                &format!("export const quote = (qty: number): {t} => qty as any;\n"),
            ),
            (
                "c.ts",
                "import { quote } from './p';\nexport function c() { return quote(1); }\n",
            ),
        ]);
        let plan = self::plan(&files, &["c.ts"]);
        let p = plan
            .modules
            .iter()
            .find(|m| m.id == "p.ts")
            .unwrap()
            .clone();
        (p.exports[0].returns.clone(), p.contract_digest)
    };
    let (num, a) = ret("number");
    let (_, b) = ret("string");
    assert_eq!(num.as_deref(), Some("number"));
    assert_ne!(a, b);
}

#[test]
fn an_owned_root_does_not_schedule_its_cycle_peer() {
    let files = repo(&[
        ("a.js", "import { b } from './b.js';\nexport function a() { return b(); }\n"),
        (
            "b.js",
            "// Prompt: prompts/b.prompt.md\nimport { a } from './a.js';\nexport function b() { return a(); }\n",
        ),
        ("prompts/b.prompt.md", "# b\n"),
    ]);
    let plan = self::plan(&files, &["b.js"]);
    assert_eq!(codes(&plan), [("already-prompt", "warning", Some("b.js"))]);
    assert!(plan.batches.is_empty(), "{:?}", plan.batches);

    let plan = self::plan(&files, &["a.js"]);
    assert!(has(&plan, "mixed-cycle", "a.js"), "{:?}", plan.diagnostics);
    assert_eq!(plan.blocked, ["a.js"]);
}

#[test]
fn a_header_naming_a_missing_prompt_is_not_a_prompt_route() {
    let mut files = shop();
    files.insert(
        "src/pricing.js".into(),
        format!(
            "// Prompt: prompts/pricing.prompt.md\n\n{}",
            files["src/pricing.js"]
        ),
    );
    let plan = self::plan(&files, &["src/checkout.js"]);
    assert!(
        has(&plan, "missing-owner-prompt", "src/pricing.js"),
        "{:?}",
        plan.diagnostics
    );
    let pricing = plan.batches[0]
        .contract_refs
        .iter()
        .find(|r| r.module == "src/pricing.js")
        .unwrap();
    assert_eq!(pricing.route, "code");
}

#[test]
fn plan_id_is_the_hash_of_the_plan_without_the_field() {
    let files = shop();
    let plan = self::plan(&files, &["src/checkout.js"]);
    let mut value = serde_json::to_value(&plan).unwrap();
    let id = value.as_object_mut().unwrap().remove("plan_id").unwrap();
    let without = serde_json::to_string(&plan_without_id(&plan)).unwrap();
    use sha2::Digest;
    let want = format!(
        "plan:{}",
        hex::encode(sha2::Sha256::digest(without.as_bytes()))
    );
    assert_eq!(id, serde_json::Value::String(want));
    assert!(!without.contains("plan_id"));
}

fn plan_without_id(plan: &MigrationPlan) -> MigrationPlan {
    let mut p = plan.clone();
    p.plan_id = String::new();
    p
}

// #4136 (revised): the interface digest covers domain errors and effects, and a header only
// names an owner. Only an active prompt is a prompt route.

fn interface_of(plan: &MigrationPlan, module: &str) -> String {
    plan.modules
        .iter()
        .find(|m| m.id == module)
        .map(|m| m.contract_digest.clone())
        .expect("module")
}

#[test]
fn a_changed_domain_error_or_effect_changes_the_interface() {
    let files = shop();
    let base = self::plan(&files, &["src/checkout.js"]);

    let mut renamed = files.clone();
    renamed.insert(
        "src/inventory.js".into(),
        files["src/inventory.js"].replace("OUT_OF_STOCK", "SOLD_OUT"),
    );
    let after = self::plan(&renamed, &["src/checkout.js"]);
    assert_ne!(
        interface_of(&after, "src/inventory.js"),
        interface_of(&base, "src/inventory.js")
    );
    assert_ne!(after.batches[0].key, base.batches[0].key);

    let mut effect = files.clone();
    effect.insert(
        "src/pricing.js".into(),
        format!("import fs from 'fs';\n{}", files["src/pricing.js"]),
    );
    let after = self::plan(&effect, &["src/checkout.js"]);
    assert_ne!(
        interface_of(&after, "src/pricing.js"),
        interface_of(&base, "src/pricing.js")
    );
    assert_ne!(after.batches[0].key, base.batches[0].key);

    // A body-only edit keeps the interface and the key.
    let mut body = files.clone();
    body.insert(
        "src/pricing.js".into(),
        files["src/pricing.js"]
            .replace("sum + line.price * line.qty", "line.price * line.qty + sum"),
    );
    let after = self::plan(&body, &["src/checkout.js"]);
    assert_eq!(
        interface_of(&after, "src/pricing.js"),
        interface_of(&base, "src/pricing.js")
    );
    assert_eq!(after.batches[0].key, base.batches[0].key);
}

#[test]
fn a_header_names_an_owner_but_only_activation_routes_to_a_prompt() {
    let mut files = shop();
    files.insert(
        "src/pricing.js".into(),
        format!(
            "// Prompt: prompts/pricing.prompt.md\n\n{}",
            files["src/pricing.js"]
        ),
    );
    files.insert("prompts/pricing.prompt.md".into(), "# pricing\n".into());
    let route = |plan: &MigrationPlan| {
        plan.batches[0]
            .contract_refs
            .iter()
            .find(|r| r.module == "src/pricing.js")
            .map(|r| r.route)
            .expect("pricing")
    };

    // Owned but not active: still code, and still not planned again.
    let owned = self::plan(&files, &["src/checkout.js", "src/pricing.js"]);
    assert_eq!(
        codes(&owned),
        [("already-prompt", "warning", Some("src/pricing.js"))]
    );
    assert_eq!(route(&owned), "code");
    assert_eq!(role(&owned, "src/pricing.js"), Some("code"));

    // Active: a prompt route.
    let opts = Opts {
        active: ["src/pricing.js".to_string()].into(),
        ..Opts::default()
    };
    let active = plan_with(&files, &["src/checkout.js"], &opts);
    assert_eq!(route(&active), "prompt");
    assert_eq!(role(&active, "src/pricing.js"), Some("prompt"));
}

#[test]
fn review_required_export_behind_inventory_blocks_checkout_only() {
    let mut files = shop();
    files.insert(
        "src/db.js".into(),
        "export function renamedQuery() {}".into(),
    );
    let report = plan(&files, &["src/checkout.js", "src/report.js"]);
    let blocked = |id: &str| {
        report
            .batches
            .iter()
            .find(|b| b.modules.iter().any(|m| m == id))
            .unwrap()
            .blocked
    };
    assert!(!blocked("src/report.js"));
    assert!(blocked("src/checkout.js"), "{:?}", report.diagnostics);
    // The cause is named: inventory imports a name db.js no longer exports.
    assert!(has(&report, "missing-contract", "src/inventory.js"));
    assert!(has(&report, "broken-dependency", "src/checkout.js"));
}

#[test]
fn edges_list_the_imports_of_every_file_that_runs_as_code() {
    let files = shop();
    let plan = plan(&files, &["src/checkout.js"]);
    // inventory.js runs as code when checkout calls it, and it loads db.js.
    let edge = plan
        .edges
        .iter()
        .find(|e| e.from == "src/inventory.js" && e.to == "src/db.js")
        .expect("inventory -> db edge");
    assert_eq!(edge.target, "src/db.js");
    assert_eq!(edge.specifier, "./db.js");
    // Records stay as before: db.js is called by inventory, not by checkout.
    assert_eq!(role(&plan, "src/db.js"), None);
}

// The TypeScript shop: a `@/` path alias from tsconfig.json (through `extends`), imports without
// an extension, typed parameters, an enum file and a .tsx file.

fn shop_ts_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/migration-plan/shop-ts")
}

fn shop_ts() -> BTreeMap<String, String> {
    let mut files = BTreeMap::new();
    load(&shop_ts_root().join("repo"), "", &mut files);
    files
}

#[test]
fn ts_path_alias_resolves_to_the_local_file() {
    let files = shop_ts();
    let plan = plan(&files, &["src/checkout.ts"]);
    assert!(plan.diagnostics.is_empty(), "{:?}", plan.diagnostics);
    assert_eq!(role(&plan, "src/lib/pricing.ts"), Some("code"));
    let checkout = plan
        .modules
        .iter()
        .find(|m| m.id == "src/checkout.ts")
        .expect("checkout");
    assert!(checkout.externals.is_empty(), "{:?}", checkout.externals);
    let refs: Vec<_> = plan.batches[0]
        .contract_refs
        .iter()
        .map(|r| (r.module.as_str(), r.names.clone()))
        .collect();
    assert_eq!(
        refs,
        [
            ("src/inventory.ts", vec!["reserve".to_string()]),
            ("src/lib/pricing.ts", vec!["quote".to_string()]),
        ]
    );
    let alias = plan
        .edges
        .iter()
        .find(|e| e.specifier == "@/lib/pricing")
        .expect("alias edge");
    assert_eq!(alias.target, "src/lib/pricing.ts");
    // Both tsconfig files decide how names resolve, so both are build inputs.
    let inputs: Vec<_> = plan.build_inputs.iter().map(|b| b.path.as_str()).collect();
    assert_eq!(
        inputs,
        ["package.json", "tsconfig.base.json", "tsconfig.json"]
    );
}

#[test]
fn an_alias_that_matches_no_file_is_not_an_outside_package() {
    // No tsconfig paths: `@/` cannot be a package name, so it is named, not dropped.
    let files = repo(&[(
        "src/a.ts",
        "import { b } from '@/lib/b';\nexport function a() { return b(); }\n",
    )]);
    let plan = self::plan(&files, &["src/a.ts"]);
    assert!(
        has(&plan, "unresolved-alias", "src/a.ts"),
        "{:?}",
        plan.diagnostics
    );
    // A tsconfig alias that points to a missing file blocks like any unresolved import.
    let files = repo(&[
        (
            "tsconfig.json",
            "{ \"compilerOptions\": { \"paths\": { \"@/*\": [\"./src/*\"] } } }",
        ),
        (
            "src/a.ts",
            "import { b } from '@/lib/b';\nexport function a() { return b(); }\n",
        ),
    ]);
    let plan = self::plan(&files, &["src/a.ts"]);
    assert!(
        has(&plan, "unresolved-import", "src/a.ts"),
        "{:?}",
        plan.diagnostics
    );
    assert_eq!(plan.blocked, ["src/a.ts"]);
}

#[test]
fn ts_imports_without_an_extension_are_listed_for_every_file_that_runs() {
    let files = shop_ts();
    let plan = plan(&files, &["src/checkout.ts"]);
    let target = |from: &str, spec: &str| {
        plan.edges
            .iter()
            .find(|e| e.from == from && e.specifier == spec)
            .map(|e| e.target.clone())
    };
    assert_eq!(
        target("src/checkout.ts", "./inventory").as_deref(),
        Some("src/inventory.ts")
    );
    // inventory.ts is not selected, but it runs, so its import of ./db is listed too.
    assert_eq!(
        target("src/inventory.ts", "./db").as_deref(),
        Some("src/db.ts")
    );
}

#[test]
fn a_callback_parameter_does_not_hide_the_parameters_after_it() {
    let files = shop_ts();
    let digest = |files: &BTreeMap<String, String>| {
        let plan = self::plan(files, &["src/checkout.ts"]);
        let pricing = plan
            .modules
            .iter()
            .find(|m| m.id == "src/lib/pricing.ts")
            .expect("pricing")
            .clone();
        (pricing.exports[0].clone(), pricing.contract_digest)
    };
    let (quote, before) = digest(&files);
    assert_eq!(
        quote.signature.as_deref(),
        Some("lines: Line[], onLine: (line: Line, subtotal: number) => void = () => {}, currency: string = 'USD'")
    );
    assert_eq!(quote.returns.as_deref(), Some("number"));
    let mut changed = files.clone();
    let text = changed["src/lib/pricing.ts"].replace("currency: string", "currency: number");
    changed.insert("src/lib/pricing.ts".into(), text);
    let (_, after) = digest(&changed);
    assert_ne!(before, after, "a later parameter change must reach callers");
    // A return type with braces inside generics is read whole.
    let plan = self::plan(&files, &["src/checkout.ts"]);
    let checkout = plan
        .modules
        .iter()
        .find(|m| m.id == "src/checkout.ts")
        .expect("checkout");
    assert_eq!(
        checkout.exports[0].returns.as_deref(),
        Some("Promise<{ total: number }>")
    );
}

#[test]
fn enum_and_tsx_files_are_blocked_because_node_cannot_load_them() {
    let files = shop_ts();
    let plan = plan(
        &files,
        &["src/orders.ts", "src/labels.ts", "src/widget.tsx"],
    );
    // orders.ts runs status.ts, which declares an enum.
    assert!(batch_of(&plan, "src/orders.ts").unwrap().blocked);
    assert!(
        has(&plan, "node-cannot-load", "src/status.ts"),
        "{:?}",
        plan.diagnostics
    );
    assert!(has(&plan, "broken-dependency", "src/orders.ts"));
    // labels.ts only imports the enum's type, which is erased, so it still runs.
    assert!(!batch_of(&plan, "src/labels.ts").unwrap().blocked);
    // widget.tsx holds JSX.
    assert!(batch_of(&plan, "src/widget.tsx").unwrap().blocked);
    assert!(has(&plan, "node-cannot-load", "src/widget.tsx"));
    // Selecting the enum file itself is blocked too.
    let plan = self::plan(&files, &["src/status.ts"]);
    assert_eq!(plan.blocked, ["src/status.ts"]);
}

#[test]
fn published_typescript_checkout_plan_matches_the_fixture() {
    let files = shop_ts();
    let got = format_migration_plan(&plan(&files, &["src/checkout.ts"]));
    let path = shop_ts_root().join("expected-checkout.json");
    if std::env::var_os("PDD_WRITE_FIXTURES").is_some() {
        fs::write(&path, &got).expect("write fixture");
    }
    let want = fs::read_to_string(&path).unwrap_or_default();
    assert_eq!(
        got, want,
        "run with PDD_WRITE_FIXTURES=1 to refresh the published sample"
    );
}

#[test]
fn a_later_parameter_change_after_a_callback_type_reaches_callers() {
    let digest = |retries: &str| {
        let files = repo(&[
            (
                "bus.ts",
                &format!("export function on(event: string, cb: (msg: string) => void, retries: {retries}): void {{}}\n"),
            ),
            (
                "app.ts",
                "import { on } from './bus';\nexport function app() { on('x', () => {}, 1); }\n",
            ),
        ]);
        let plan = self::plan(&files, &["app.ts"]);
        let bus = plan
            .modules
            .iter()
            .find(|m| m.id == "bus.ts")
            .unwrap()
            .clone();
        (bus.exports[0].signature.clone(), bus.contract_digest)
    };
    let (sig, a) = digest("number");
    let (_, b) = digest("string");
    assert_eq!(
        sig.as_deref(),
        Some("event: string, cb: (msg: string) => void, retries: number")
    );
    assert_ne!(a, b);
}
