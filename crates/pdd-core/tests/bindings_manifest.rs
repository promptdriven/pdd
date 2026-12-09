//! Regression fixtures and compatibility checks for the shared
//! `pdd-bindings.json` reader. These pin the raw material every caller keeps
//! seeing; caller-specific policies are exercised by the owning crate tests.

use pdd_core::bindings::{
    normalize_declared_path, BindingsDiagnostic, BindingsManifest, BINDINGS_SCHEMA_VERSION,
};
use pdd_core::ownership::changed_map::BINDINGS_FILE_LIMIT;
use pdd_core::ownership::PROMPT_BINDINGS_LIMIT;
use std::fs;
use std::path::Path;

fn fixture(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/bindings")
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn codes(manifest: &BindingsManifest) -> Vec<&'static str> {
    manifest
        .diagnostics()
        .iter()
        .map(BindingsDiagnostic::code)
        .collect()
}

#[test]
fn valid_root_manifest_keeps_entries_in_document_order() {
    let manifest = BindingsManifest::parse_str(&fixture("valid.json"));
    assert!(manifest.has_supported_schema());
    assert_eq!(manifest.schema_version(), Some(BINDINGS_SCHEMA_VERSION));
    assert!(manifest.diagnostics().is_empty(), "{:?}", codes(&manifest));
    let entries = manifest.entries();
    assert_eq!(entries.len(), 3);
    assert_eq!(entries[0].module(), "src/orders.mjs");
    assert_eq!(entries[0].prompt(), Some("prompts/orders.prompt.md"));
    assert_eq!(entries[0].stories(), ["user_stories/order.md"]);
    assert!(!entries[0].is_planned());
    assert_eq!(entries[1].module(), "src/printer.mjs");
    assert!(entries[1].is_planned());
    assert!(!entries[1].has_prompt());
    assert_eq!(
        entries[1].reason(),
        Some("The physical device acknowledgement is not represented yet.")
    );
    assert_eq!(
        entries[1].port_attempt(),
        Some("Tried a fixed-answer printer port.")
    );
    assert_eq!(entries[2].module(), "src/totals.mjs");
}

#[test]
fn missing_and_empty_inputs_are_syntax_diagnostics() {
    // A missing file is a caller decision made before parsing; the parser only
    // sees bytes. Empty and whitespace-only content is not JSON.
    for bytes in [&b""[..], b"   "] {
        let manifest = BindingsManifest::parse_bytes(bytes);
        assert!(manifest.json_syntax_error().is_some());
        assert!(manifest.modules().is_none());
        assert!(manifest.entries().is_empty());
        assert!(!manifest.has_supported_schema());
    }
}

#[test]
fn malformed_json_is_reported_without_entries() {
    let manifest = BindingsManifest::parse_str(&fixture("malformed.json"));
    assert!(manifest.json_syntax_error().is_some());
    assert_eq!(codes(&manifest), ["json-syntax"]);
    assert!(manifest.entries().is_empty());
    assert!(!manifest.has_supported_schema());
}

#[test]
fn unsupported_version_keeps_entries_for_callers_that_ignore_schema() {
    let manifest = BindingsManifest::parse_str(&fixture("unsupported-version.json"));
    assert!(!manifest.has_supported_schema());
    assert_eq!(manifest.schema_version(), Some("pdd.bindings.v2"));
    // `pdd test --explain-bindings` historically ignores schema_version, so the
    // entries stay available; the ownership and graph readers stop instead.
    assert_eq!(manifest.entries().len(), 1);
    assert_eq!(manifest.entries()[0].module(), "src/a.mjs");
    assert!(codes(&manifest).contains(&"unsupported-schema-version"));
}

#[test]
fn missing_modules_is_distinct_from_non_array_modules() {
    let missing = BindingsManifest::parse_str(&fixture("modules-missing.json"));
    assert!(missing.has_supported_schema());
    assert!(missing.modules().is_none());
    assert_eq!(codes(&missing), ["modules-missing"]);

    let not_array = BindingsManifest::parse_str(
        r#"{"schema_version":"pdd.bindings.v1","modules":{"module":"src/a.mjs"}}"#,
    );
    assert!(not_array.has_supported_schema());
    assert!(not_array.modules().is_none());
    assert_eq!(codes(&not_array), ["modules-not-array"]);

    let empty = BindingsManifest::parse_str(r#"{"schema_version":"pdd.bindings.v1","modules":[]}"#);
    assert_eq!(empty.modules(), Some(&[][..]));
    assert!(empty.entries().is_empty());
    assert!(empty.diagnostics().is_empty());
}

#[test]
fn duplicate_modules_keep_both_entries_and_report_the_conflict() {
    let manifest = BindingsManifest::parse_str(&fixture("duplicate-conflict.json"));
    assert!(manifest.has_supported_schema());
    let grouped = manifest.group_by_module();
    assert_eq!(
        grouped.keys().copied().collect::<Vec<_>>(),
        ["src/planned.mjs", "src/shared.mjs"]
    );
    let shared = &grouped["src/shared.mjs"];
    assert_eq!(shared.len(), 2);
    assert_eq!(shared[0].prompt(), Some("prompts/a.prompt.md"));
    assert_eq!(shared[1].prompt(), Some("prompts/b.prompt.md"));
    assert!(manifest
        .diagnostics()
        .contains(&BindingsDiagnostic::DuplicateModule {
            module: "src/shared.mjs".to_string(),
            first_index: 0,
            duplicate_index: 1,
        }));
}

#[test]
fn three_duplicates_all_point_at_the_first_index() {
    let manifest = BindingsManifest::parse_str(
        r#"{"schema_version":"pdd.bindings.v1","modules":[
            {"module":"src/a.mjs","prompt":"prompts/a.prompt.md"},
            {"module":"src/a.mjs","prompt":"prompts/b.prompt.md"},
            {"module":"src/a.mjs","prompt":"prompts/c.prompt.md"}
        ]}"#,
    );
    let duplicates: Vec<(usize, usize)> = manifest
        .diagnostics()
        .iter()
        .filter_map(|d| match d {
            BindingsDiagnostic::DuplicateModule {
                first_index,
                duplicate_index,
                ..
            } => Some((*first_index, *duplicate_index)),
            _ => None,
        })
        .collect();
    assert_eq!(duplicates, [(0, 1), (0, 2)]);
}

#[test]
fn planned_bindings_are_kept_and_marked() {
    let manifest = BindingsManifest::parse_str(
        r#"{"schema_version":"pdd.bindings.v1","modules":[
            {"module":"src/a.mjs"},
            {"module":"src/b.mjs","prompt":null},
            {"module":"src/c.mjs","prompt":"prompts/c.prompt.md"}
        ]}"#,
    );
    let entries = manifest.entries();
    assert_eq!(entries.len(), 3);
    assert!(entries[0].is_planned());
    assert!(entries[1].is_planned());
    assert!(entries[1].has_prompt());
    assert_eq!(entries[1].prompt(), None);
    assert!(!entries[2].is_planned());
    assert!(codes(&manifest).contains(&"prompt-not-string"));
}

#[test]
fn invalid_paths_are_preserved_raw_and_normalisation_is_caller_choice() {
    let manifest = BindingsManifest::parse_str(&fixture("invalid-paths.json"));
    let entries = manifest.entries();
    assert_eq!(entries.len(), 5);
    // Ownership keeps raw strings as map keys...
    assert_eq!(entries[0].module(), "/absolute.mjs");
    assert_eq!(entries[1].module(), "src/../escape.mjs");
    assert_eq!(entries[2].module(), "src\\windows.mjs");
    assert_eq!(entries[3].module(), "");
    // ...while the arch graph and lint normalise one leading `./` and then
    // require a canonical repository-relative path.
    assert_eq!(entries[0].normalized_module(), None);
    assert_eq!(entries[1].normalized_module(), None);
    assert_eq!(entries[2].normalized_module(), None);
    assert_eq!(entries[3].normalized_module(), None);
    assert_eq!(entries[4].normalized_module(), Some("src/ok.mjs"));
    assert_eq!(entries[4].normalized_prompt(), Some("prompts/ok.prompt.md"));
    assert_eq!(entries[2].normalized_prompt(), None);
    for code in [
        "non-canonical-module",
        "non-canonical-prompt",
        "empty-module",
    ] {
        assert!(
            codes(&manifest).contains(&code),
            "{code}: {:?}",
            codes(&manifest)
        );
    }
    assert_eq!(normalize_declared_path("./src/a.mjs"), Some("src/a.mjs"));
    assert_eq!(normalize_declared_path("src/a.mjs"), Some("src/a.mjs"));
    assert_eq!(normalize_declared_path(".//src/a.mjs"), None);
}

#[test]
fn unknown_fields_are_ignored_by_readers_but_reported_in_document_order() {
    let manifest = BindingsManifest::parse_str(&fixture("unknown-fields.json"));
    assert!(manifest.has_supported_schema());
    let unknown: Vec<(String, String)> = manifest
        .diagnostics()
        .iter()
        .filter_map(|d| match d {
            BindingsDiagnostic::UnknownRootField { field } => {
                Some(("root".to_string(), field.clone()))
            }
            BindingsDiagnostic::UnknownEntryField { index, field } => {
                Some((format!("entry {index}"), field.clone()))
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        unknown,
        [
            ("root".to_string(), "future_root".to_string()),
            ("entry 0".to_string(), "future_entry".to_string()),
        ]
    );
}

#[test]
fn no_size_or_entry_limit_is_enforced_here() {
    // The parser accepts both sides of the 1 MiB ownership boundary; the
    // readers keep their own limits.
    for size in [PROMPT_BINDINGS_LIMIT, PROMPT_BINDINGS_LIMIT + 1] {
        let base = r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"src/a.mjs","prompt":"prompts/a.prompt.md"}]}"#;
        let padded = format!("{base}{}", " ".repeat(size - base.len()));
        assert_eq!(padded.len(), size);
        let manifest = BindingsManifest::parse_str(&padded);
        assert!(manifest.has_supported_schema());
        assert_eq!(manifest.entries().len(), 1, "size {size}");
    }

    // 1001 declarations exceed the documented inventory cap but still parse.
    let modules: Vec<String> = (0..1001)
        .map(|i| format!(r#"{{"module":"src/m{i}.mjs","prompt":"prompts/m{i}.prompt.md"}}"#))
        .collect();
    let text = format!(
        r#"{{"schema_version":"pdd.bindings.v1","modules":[{}]}}"#,
        modules.join(",")
    );
    let manifest = BindingsManifest::parse_str(&text);
    assert!(manifest.has_supported_schema());
    assert_eq!(manifest.entries().len(), 1001);

    // Existing caller limits are unchanged by this foundation.
    assert_eq!(PROMPT_BINDINGS_LIMIT, 1024 * 1024);
    assert_eq!(BINDINGS_FILE_LIMIT, PROMPT_BINDINGS_LIMIT);
}

#[test]
fn strict_and_lossy_byte_parsing_differ_only_on_invalid_utf8() {
    let bytes =
        b"{\"schema_version\":\"pdd.bindings.v1\",\"modules\":[{\"module\":\"src/\xff.mjs\"}]}";
    let strict = BindingsManifest::parse_bytes(bytes);
    assert!(strict.json_syntax_error().is_some());
    assert!(strict.entries().is_empty());

    let lossy = BindingsManifest::parse_bytes_lossy(bytes);
    assert!(lossy.has_supported_schema());
    assert_eq!(lossy.entries().len(), 1);
    assert!(lossy.entries()[0].module().contains('\u{fffd}'));
}

#[test]
fn parsing_is_deterministic() {
    for name in [
        "valid.json",
        "duplicate-conflict.json",
        "invalid-paths.json",
        "unknown-fields.json",
    ] {
        let text = fixture(name);
        let first = BindingsManifest::parse_str(&text);
        let second = BindingsManifest::parse_str(&text);
        assert_eq!(first, second, "{name}");
        assert_eq!(first.diagnostics(), second.diagnostics(), "{name}");
        assert_eq!(
            first.group_by_module().keys().collect::<Vec<_>>(),
            second.group_by_module().keys().collect::<Vec<_>>(),
            "{name}"
        );
    }
}

#[test]
fn wrong_field_types_become_diagnostics_not_entries() {
    let manifest = BindingsManifest::parse_str(
        r#"{"schema_version":"pdd.bindings.v1","modules":[
            "not-an-object",
            {"prompt":"prompts/a.prompt.md"},
            {"module":7},
            {"module":"src/a.mjs","stories":"user_stories/a.md"},
            {"module":"src/b.mjs","stories":["ok.md",3]},
            {"module":"src/c.mjs","reason":false,"port_attempt":[]}
        ]}"#,
    );
    assert_eq!(manifest.entries().len(), 3);
    assert_eq!(manifest.entries()[0].module(), "src/a.mjs");
    assert!(manifest.entries()[0].stories().is_empty());
    assert_eq!(manifest.entries()[1].module(), "src/b.mjs");
    assert_eq!(manifest.entries()[1].stories(), ["ok.md"]);
    for code in [
        "entry-not-object",
        "module-missing",
        "module-not-string",
        "stories-not-array",
        "story-not-string",
        "reason-not-string",
        "port-attempt-not-string",
    ] {
        assert!(
            codes(&manifest).contains(&code),
            "{code}: {:?}",
            codes(&manifest)
        );
    }
}
