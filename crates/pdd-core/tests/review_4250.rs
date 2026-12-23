//! Review of #4250 at b7ce30989. Every test here fails on that commit.
//! The ignored ones are known gaps, to fix later. Run them with `-- --ignored`.
//! Run: cargo test -p pdd-core --test review_4250

use pdd_core::migrate::{plan_prompt_batches, MigrationPlan, PlanLimits, PlanRequest};
use std::collections::{BTreeMap, BTreeSet};

type Files<'a> = &'a [(&'a str, &'a str)];

fn plan_mapped(files: Files, selections: &[&str], import_map: &[(&str, &str)]) -> MigrationPlan {
    let mut all: BTreeMap<String, String> = [(
        "package.json".into(),
        r#"{ "name": "shop", "type": "module" }"#.into(),
    )]
    .into();
    all.extend(files.iter().map(|(p, t)| (p.to_string(), t.to_string())));
    let list: Vec<String> = all.keys().cloned().collect();
    let read = |p: &str| all.get(p).cloned();
    let owned = |(a, b): &(&str, &str)| (a.to_string(), b.to_string());
    plan_prompt_batches(&PlanRequest {
        files: &list,
        read: &read,
        selections: &selections.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
        modules: &BTreeMap::new(),
        import_map: &import_map.iter().map(owned).collect(),
        active: &BTreeSet::new(),
        limits: PlanLimits::default(),
    })
}

fn plan(files: Files, selections: &[&str]) -> MigrationPlan {
    plan_mapped(files, selections, &[])
}

fn blocked(plan: &MigrationPlan, module: &str) -> bool {
    plan.batches
        .iter()
        .find(|b| b.modules.iter().any(|m| m == module))
        .is_none_or(|b| b.blocked)
}

/// Runs each named case and returns the names of those that fail.
fn failing<'a>(cases: &[(&'a str, Files)], fails: impl Fn(Files) -> bool) -> Vec<&'a str> {
    let wrong = cases.iter().filter(|(_, files)| fails(files));
    wrong.map(|(name, _)| *name).collect()
}

#[test]
fn review_1_selecting_the_broken_file_too_does_not_make_its_caller_ready() {
    let files: Files = &[
        ("src/checkout.js", "import { reserve } from './inventory.js';\nexport function checkout() { return reserve(); }\n"),
        ("src/inventory.js", "import { query } from './db.js';\nexport function reserve() { return query(); }\n"),
        ("src/db.js", "import { open } from './driver.js';\nexport function query() { return open(); }\n"),
    ];
    let alone = plan(files, &["src/checkout.js"]);
    assert!(
        blocked(&alone, "src/checkout.js"),
        "driver.js does not exist"
    );
    let both = plan(files, &["src/checkout.js", "src/db.js"]);
    assert!(blocked(&both, "src/checkout.js"), "{:?}", both.diagnostics);
}

/// Valid TypeScript that `node` refuses to load, because it only strips types.
#[test]
#[ignore = "open: warn about TypeScript that Node cannot load, such as an imported interface"]
fn review_2_code_that_node_cannot_load_is_not_ready() {
    const TYPES: (&str, &str) = (
        "src/types.ts",
        "export interface Line { sku: string }\nexport const TAX = 1;\n",
    );
    let cases: &[(&str, Files)] = &[
        ("import { Line } of an interface", &[TYPES, ("src/checkout.ts", "import { Line } from './types';\nexport function checkout(lines: Line[]) { return lines.length; }\n")]),
        ("the same, one file further", &[TYPES, ("src/pricing.ts", "import { Line, TAX } from './types';\nexport function quote(lines: Line[]) { return lines.length * TAX; }\n"), ("src/checkout.ts", "import { quote } from './pricing';\nexport function checkout() { return quote([]); }\n")]),
        ("export { Line, TAX } from './types'", &[TYPES, ("src/index.ts", "export { Line, TAX } from './types';\n"), ("src/checkout.ts", "import { TAX } from './index';\nexport function checkout() { return TAX; }\n")]),
        ("interface Line; export { Line }", &[("src/types.ts", "interface Line { sku: string }\nconst TAX = 1;\nexport { Line, TAX };\n"), ("src/checkout.ts", "import { TAX } from './types';\nexport function checkout() { return TAX; }\n")]),
        ("decorator", &[("src/order.ts", "const Field = () => (target: object, key: string) => {};\nexport class Order { @Field() sku = ''; }\n"), ("src/checkout.ts", "import { Order } from './order';\nexport function checkout() { return new Order().sku; }\n")]),
        ("constructor(@Inject() private db)", &[("src/checkout.ts", "const Inject = () => (...args: unknown[]) => {};\nexport class Checkout { constructor(@Inject() private db: string) {} }\n")]),
        ("<string>value", &[("src/checkout.ts", "export function checkout(input: unknown) { return <string>input; }\n")]),
        ("import db = require('./db')", &[("package.json", "{ \"name\": \"shop\" }"), ("src/db.ts", "export function query() { return 1; }\n"), ("src/checkout.ts", "import db = require('./db');\nexport function checkout() { return db.query(); }\n")]),
        ("export = checkout", &[("package.json", "{ \"name\": \"shop\" }"), ("src/checkout.ts", "function checkout() { return 1; }\nexport = checkout;\n")]),
    ];
    let ready = failing(cases, |files| {
        !blocked(&plan(files, &["src/checkout.ts"]), "src/checkout.ts")
    });
    assert!(ready.is_empty(), "ready, but Node cannot load: {ready:#?}");
}

#[test]
#[ignore = "open: scope an import_map entry for a relative name to one folder"]
fn review_3_an_import_map_entry_for_a_relative_name_applies_to_one_folder() {
    let files: Files = &[
        ("src/util.ts", "export function fee() { return 'shop fee'; }\n"),
        ("src/util.js", "export function fee() { return 'compiled'; }\n"),
        ("src/orders/util.js", "export function fee() { return 'orders fee'; }\n"),
        ("src/orders/place.js", "import { fee } from './util';\nexport function place() { return fee(); }\n"),
        ("src/checkout.js", "import { fee } from './util';\nimport { place } from './orders/place.js';\nexport function checkout() { return fee() + place(); }\n"),
    ];
    // The remedy the plan suggests for the ambiguous './util' in src/.
    let plan = plan_mapped(files, &["src/checkout.js"], &[("./util", "src/util.ts")]);
    let edge = plan
        .edges
        .iter()
        .find(|e| e.from == "src/orders/place.js")
        .expect("place -> util");
    assert_eq!(
        edge.target, "src/orders/util.js",
        "place.js has its own util.js beside it"
    );
}

#[test]
#[ignore = "open: follow a changed signature through every way to export"]
fn review_4_a_new_required_parameter_reaches_the_caller_for_every_way_to_export() {
    type Form = (&'static str, &'static str, fn(&str) -> String);
    let forms: &[Form] = &[
        ("export { quote }", "{ quote }", |p| {
            format!("function quote({p}): number {{ return 1; }}\nexport {{ quote }};\n")
        }),
        ("export default quote", "quote", |p| {
            format!("function quote({p}): number {{ return 1; }}\nexport default quote;\n")
        }),
        ("export default (…) =>", "quote", |p| {
            format!("export default ({p}): number => 1;\n")
        }),
        ("second overload", "{ quote }", |p| {
            format!("export function quote(code: 'x'): number;\nexport function quote({p}): number;\nexport function quote(...args: unknown[]): number {{ return 1; }}\n")
        }),
        ("class constructor", "{ quote }", |p| {
            format!("export class quote {{ constructor({p}) {{}} }}\n")
        }),
    ];
    let key = |import: &str, pricing: String| {
        let checkout = format!(
            "import {import} from './pricing';\nexport function checkout() {{ return quote; }}\n"
        );
        plan(
            &[("src/pricing.ts", &pricing), ("src/checkout.ts", &checkout)],
            &["src/checkout.ts"],
        )
        .batches[0]
            .key
            .clone()
    };
    let mut missed: Vec<&str> = forms
        .iter()
        .filter(|(_, import, form)| {
            key(import, form("lines: string[]"))
                == key(import, form("lines: string[], currency: string"))
        })
        .map(|(name, ..)| *name)
        .collect();
    let common = |params: &str| {
        let pricing =
            format!("function quote({params}) {{ return 1; }}\nmodule.exports = {{ quote }};\n");
        plan(&[("package.json", "{ \"name\": \"shop\" }"), ("src/pricing.js", &pricing), ("src/checkout.js", "const { quote } = require('./pricing');\nexports.checkout = () => quote([]);\n")], &["src/checkout.js"]).batches[0].key.clone()
    };
    if common("lines") == common("lines, currency") {
        missed.push("module.exports = { quote }");
    }
    assert!(
        missed.is_empty(),
        "the caller's key does not change for: {missed:#?}"
    );
}

#[test]
#[ignore = "open: report local imports dropped in other project layouts"]
fn review_5_a_local_import_is_followed_or_reported() {
    const QUOTE: (&str, &str) = (
        "src/lib/pricing.ts",
        "export function quote() { return 1; }\n",
    );
    const CHECKOUT: (&str, &str) = (
        "src/checkout.ts",
        "import { quote } from 'lib/pricing';\nexport function checkout() { return quote(); }\n",
    );
    const APP: (&str, &str) = (
        "tsconfig.app.json",
        r#"{ "compilerOptions": { "baseUrl": ".", "paths": { "@lib/*": ["./src/lib/*"] } }, "include": ["src"] }"#,
    );
    let cases: &[(&str, Files)] = &[
        ("file starts with a byte order mark", &[QUOTE, ("src/checkout.ts", "\u{feff}import { quote } from './lib/pricing';\nexport function checkout() { return quote(); }\n")]),
        ("baseUrl, with lib/pricing.ts and lib/pricing/index.ts", &[QUOTE, CHECKOUT, ("src/lib/pricing/index.ts", "export function other() { return 2; }\n"), ("tsconfig.json", r#"{ "compilerOptions": { "baseUrl": "src" } }"#)]),
        ("baseUrl \"${configDir}/src\" in the extended file", &[QUOTE, CHECKOUT, ("tsconfig.base.json", r#"{ "compilerOptions": { "baseUrl": "${configDir}/src" } }"#), ("tsconfig.json", r#"{ "extends": "./tsconfig.base.json" }"#)]),
        ("alias in tsconfig.app.json, as Vite writes it", &[QUOTE, APP, ("src/checkout.ts", "import { quote } from '@lib/pricing';\nexport function checkout() { return quote(); }\n"), ("tsconfig.json", r#"{ "files": [], "references": [{ "path": "./tsconfig.app.json" }] }"#)]),
        ("baseUrl in jsconfig.json", &[QUOTE, CHECKOUT, ("jsconfig.json", r#"{ "compilerOptions": { "baseUrl": "src" } }"#)]),
        ("workspace package", &[("package.json", r#"{ "name": "root", "type": "module", "workspaces": ["packages/*"] }"#), ("packages/pricing/package.json", r#"{ "name": "@acme/pricing", "type": "module", "exports": "./src/index.ts" }"#), ("packages/pricing/src/index.ts", "export function quote() { return 1; }\n"), ("src/checkout.ts", "import { quote } from '@acme/pricing';\nexport function checkout() { return quote(); }\n")]),
    ];
    let silent = failing(cases, |files| {
        let plan = plan(files, &["src/checkout.ts"]);
        !plan.edges.iter().any(|e| e.from == "src/checkout.ts") && plan.diagnostics.is_empty()
    });
    assert!(
        silent.is_empty(),
        "ready, with no edge and no diagnostic: {silent:#?}"
    );
}

/// Valid code that `node` loads.
#[test]
#[ignore = "open: accept the remaining valid import and export forms"]
fn review_6_valid_code_is_not_blocked() {
    const CHECKOUT: (&str, &str) = ("src/checkout.ts", "import { reserve } from './inventory';\nexport function checkout() { return reserve(); }\n");
    const INVENTORY: (&str, &str) = (
        "src/inventory.ts",
        "import { query } from './db';\nexport function reserve() { return query(); }\n",
    );
    let cases: &[(&str, Files)] = &[
        ("comment inside import braces", &[CHECKOUT, ("src/db.ts", "export function query() { return 1; }\nexport function close() {}\n"), ("src/inventory.ts", "import {\n  query, // reads stock\n  close,\n} from './db';\nexport function reserve() { close(); return query(); }\n")]),
        ("export * as db", &[CHECKOUT, ("src/query.ts", "export function query() { return 1; }\n"), ("src/db.ts", "export * as db from './query';\n"), ("src/inventory.ts", "import { db } from './db';\nexport function reserve() { return db.query(); }\n")]),
        ("export type *", &[CHECKOUT, ("src/types.ts", "export interface Row { sku: string }\n"), ("src/db.ts", "export type * from './types';\nexport function query() { return 1; }\n"), ("src/inventory.ts", "import { query, type Row } from './db';\nexport function reserve(row?: Row) { return query(); }\n")]),
        ("export const { query } = api", &[CHECKOUT, INVENTORY, ("src/db.ts", "const api = { query() { return 1; } };\nexport const { query } = api;\n")]),
        ("export const a = 1, query = …", &[CHECKOUT, INVENTORY, ("src/db.ts", "export const a = 1, query = () => 1;\n")]),
        ("import db from './db.cjs'", &[CHECKOUT, ("src/db.cjs", "module.exports = { query() { return 1; } };\n"), ("src/inventory.ts", "import db from './db.cjs';\nexport function reserve() { return db.query(); }\n")]),
        ("tsconfig paths \"*\" and a Node built-in", &[CHECKOUT, INVENTORY, ("src/db.ts", "import { readFileSync } from 'node:fs';\nexport function query() { return typeof readFileSync; }\n"), ("tsconfig.json", r#"{ "compilerOptions": { "baseUrl": ".", "paths": { "*": ["node_modules/*", "src/types/*"] } } }"#)]),
    ];
    let wrong = failing(cases, |files| {
        blocked(&plan(files, &["src/checkout.ts"]), "src/checkout.ts")
    });
    assert!(wrong.is_empty(), "blocked, but Node loads: {wrong:#?}");
}
