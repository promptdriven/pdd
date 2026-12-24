//! Import, export and project forms around the edges of `review_4250.rs`.

use pdd_core::migrate::js::scan_module;
use pdd_core::migrate::{plan_prompt_batches, MigrationPlan, PlanLimits, PlanRequest};
use std::collections::{BTreeMap, BTreeSet};

fn plan(files: &[(&str, &str)], selection: &str, import_map: &[(&str, &str)]) -> MigrationPlan {
    let mut all: BTreeMap<String, String> =
        [("package.json".into(), r#"{ "type": "module" }"#.into())].into();
    all.extend(files.iter().map(|(p, t)| (p.to_string(), t.to_string())));
    let list: Vec<String> = all.keys().cloned().collect();
    let read = |p: &str| all.get(p).cloned();
    let owned = |(a, b): &(&str, &str)| (a.to_string(), b.to_string());
    plan_prompt_batches(&PlanRequest {
        files: &list,
        read: &read,
        selections: &[selection.to_string()],
        modules: &BTreeMap::new(),
        import_map: &import_map.iter().map(owned).collect(),
        active: &BTreeSet::new(),
        limits: PlanLimits::default(),
    })
}

fn codes(plan: &MigrationPlan) -> Vec<&str> {
    plan.diagnostics.iter().map(|d| d.code).collect()
}

fn targets(plan: &MigrationPlan) -> Vec<&str> {
    plan.edges.iter().map(|e| e.target.as_str()).collect()
}

/// `name kind signature [overloads]` of each export.
fn exports(text: &str) -> Vec<String> {
    let line = |e: &pdd_core::migrate::js::ExportEntry| {
        let signature = e.signature.as_deref().unwrap_or("-");
        format!("{} {} {signature} {:?}", e.name, e.kind, e.overloads)
    };
    scan_module(text).exports.iter().map(line).collect()
}

#[test]
fn an_overloaded_function_lists_every_signature_but_the_one_with_the_body() {
    let text = "export function quote(code: 'x'): number\nexport function quote(lines: string[], tax: number): number\nexport function quote(...args: unknown[]): number { return 1; }\nexport class Cart {\n  constructor(owner: string);\n  constructor(owner: string, size: number);\n  constructor(...args: unknown[]) {}\n}\n";
    assert_eq!(
        exports(text),
        [
            "Cart class constructor(owner: string) [\"constructor(owner: string, size: number)\"]",
            "quote function code: 'x' [\"(lines: string[], tax: number): number\"]",
        ]
    );
}

#[test]
fn a_list_of_variables_ends_where_its_statement_ends() {
    let text = "export const a = new Map<string, number>(), b = [1, 2], { c, d: [e], ...f } = api\nconst g = 1, h = 2\nexport let i, j;\n";
    let names: Vec<String> = scan_module(text)
        .exports
        .into_iter()
        .map(|e| e.name)
        .collect();
    assert_eq!(names, ["a", "b", "c", "e", "f", "i", "j"]);
}

#[test]
fn module_exports_reads_only_its_own_keys() {
    let text = "function quote(lines) {}\nmodule.exports = { quote, meta: { docs: { url: 1 } }, async pay(card, { retry }) { return { ok: true }; }, get size() { return 1; }, 'the-total': (a) => a };\n";
    assert_eq!(
        exports(text),
        [
            "meta value - []",
            "pay function card, { retry } []",
            "quote function lines []",
            "size value - []",
            "the-total function a []",
        ]
    );
    let spread = scan_module("module.exports = { ...require('./a'), b: 1 };\n");
    assert!(spread.open_exports);
}

#[test]
fn typescript_that_node_strips_is_not_reported() {
    let text = "import { type Line, TAX } from './types';\nimport type { Row } from './types';\ninterface Cart { size: number }\nexport { type Cart, TAX };\nexport type { Row };\nexport const id = <T>(x: T): T => x;\nexport const pair = <T, U = T>(x: T, y: U) => [x, y];\nexport const make: <T>(x: T) => T = (x) => x;\nexport const cheap = (a: number, b: number) => a < b && b > (1);\nexport const text = 'user@example.com';\nexport const all = new Set<string>([]) as unknown;\n";
    let facts = scan_module(text);
    assert_eq!(facts.unloadable, []);
    assert!(facts.erased.contains("Cart") && facts.erased.contains("Row"));
}

#[test]
fn a_type_that_arrives_through_another_file_still_needs_the_word_type() {
    let types = ("src/types.ts", "export interface Line { sku: string }\n");
    let index = ("src/index.ts", "export type * from './types';\n");
    let import = |clause: &str| {
        let text = format!(
            "import {{ {clause} }} from './index';\nexport function checkout(l: Line) {{ return l.sku; }}\n"
        );
        let plan = plan(
            &[types, index, ("src/checkout.ts", &text)],
            "src/checkout.ts",
            &[],
        );
        codes(&plan).join(" ")
    };
    assert_eq!(import("Line"), "node-cannot-load");
    assert_eq!(import("type Line"), "");
}

#[test]
fn an_import_map_entry_stands_in_for_a_relative_name_with_no_file() {
    let files = [
        ("src/client.ts", "export function call() { return 1; }\n"),
        ("src/checkout.ts", "import { call } from './generated/client';\nexport function checkout() { return call(); }\n"),
    ];
    let map = [("./generated/client", "src/client.ts")];
    assert_eq!(
        targets(&plan(&files, "src/checkout.ts", &map)),
        ["src/client.ts"]
    );
}

#[test]
fn a_referenced_config_applies_only_to_the_files_it_includes() {
    let files = [
        ("tsconfig.json", r#"{ "files": [], "references": [{ "path": "./tsconfig.node.json" }, { "path": "./tsconfig.app.json" }] }"#),
        ("tsconfig.node.json", r#"{ "compilerOptions": { "paths": { "@lib/*": ["./tools/*"] } }, "include": ["vite.config.ts"] }"#),
        ("tsconfig.app.json", r#"{ "compilerOptions": { "paths": { "@lib/*": ["./src/lib/*"] } }, "include": ["src/**/*.ts"], "exclude": ["src/old"] }"#),
        ("tools/pricing.ts", "export function quote() { return 0; }\n"),
        ("src/lib/pricing.ts", "export function quote() { return 1; }\n"),
        ("src/checkout.ts", "import { quote } from '@lib/pricing';\nexport function checkout() { return quote(); }\n"),
        ("src/old/checkout.ts", "import { quote } from '@lib/pricing';\nexport function checkout() { return quote(); }\n"),
    ];
    let app = plan(&files, "src/checkout.ts", &[]);
    assert_eq!(targets(&app), ["src/lib/pricing.ts"]);
    let inputs: Vec<&str> = app.build_inputs.iter().map(|i| i.path.as_str()).collect();
    assert_eq!(
        inputs,
        ["package.json", "tsconfig.app.json", "tsconfig.json"]
    );
    let old = plan(&files, "src/old/checkout.ts", &[]);
    assert_eq!(targets(&old), Vec::<&str>::new());
}

#[test]
fn a_workspace_package_is_followed_and_a_missing_build_is_reported() {
    let checkout = (
        "apps/web/checkout.ts",
        "import { quote } from '@acme/pricing/tax';\nexport function checkout() { return quote(); }\n",
    );
    let workspace = ("pnpm-workspace.yaml", "packages:\n  - 'packages/*'\n");
    let tax = (
        "packages/pricing/src/tax.ts",
        "export function quote() { return 1; }\n",
    );
    let with = |exports: &str| {
        let package = format!(r#"{{ "name": "@acme/pricing", "exports": {exports} }}"#);
        let files = [
            checkout,
            workspace,
            tax,
            ("packages/pricing/package.json", &package),
        ];
        plan(&files, "apps/web/checkout.ts", &[])
    };
    let found = with(r#"{ "./*": "./src/*.ts" }"#);
    assert_eq!(targets(&found), ["packages/pricing/src/tax.ts"]);
    assert_eq!(codes(&found), Vec::<&str>::new());
    let unbuilt = with(r#"{ "./*": "./dist/*.js" }"#);
    assert_eq!(codes(&unbuilt), ["unresolved-import"]);
    assert!(unbuilt.diagnostics[0]
        .message
        .contains("packages/pricing/dist/tax.js"));
    assert_eq!(
        codes(&with(r#"{ ".": "./src/tax.ts" }"#)),
        ["unresolved-import"]
    );
}
