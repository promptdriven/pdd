//! Shared loading and validation for the root `pdd-bindings.json` manifest
//! (`pdd.bindings.v1`).
//!
//! This module parses bytes into a structured, deterministic representation and
//! reports every problem it can see as a [`BindingsDiagnostic`]. It deliberately
//! enforces no size limit, no entry cap and no severity: each caller keeps its
//! own policy.
//!
//! Current callers and their contracts (kept unchanged by the migration):
//!
//! | Caller | Read limit | Missing file | Invalid JSON / unsupported schema | Unknown fields | Planned entry (no `prompt`) |
//! |---|---|---|---|---|---|
//! | `pdd_core::ownership` (`pdd owner`, test-prompt claims) | 1 MiB (`PROMPT_BINDINGS_LIMIT`) | no bindings | manifest treated as unreadable: unowned rows become `certain: false` | ignored | module kept with an empty owner list |
//! | `pdd_core::ownership::changed_map` (`pdd status --changed`) | 1 MiB | no bindings | fail closed, exit 2 | ignored | fail closed, exit 1 when the module is reached |
//! | `pdd_core::graph` (arch graph) | 2 MiB (`DEFAULT_MAX_FILE_BYTES`) | no bindings | silently no bindings | ignored | module kept with an empty prompt, then skipped |
//! | `pdd-lint` rules | 2 MiB (`DEFAULT_MAX_FILE_BYTES`) | no bindings | `invalid-json` error finding for bad JSON; wrong schema silently yields no bindings | ignored | module still scoped, no owning prompt |
//! | `pdd test --explain-bindings` | 2 MiB (`DEFAULT_MAX_FILE_BYTES`) | inventory unavailable | parse error warning; schema is not checked | ignored | entry skipped |
//! | `pdd test --files` binding plan | 1 MiB (`BINDINGS_FILE_LIMIT`) | inventory unavailable | inventory unavailable | ignored | reported as unbound with its reason |
//!
//! `docs/runtime-bindings.md` states a 64 KiB / 1000-declaration inventory
//! limit, while the local readers above use 1 MiB or 2 MiB. Which limit
//! governs which surface is not established here; this foundation enforces
//! none of them.

use pdd_infra::path::is_canonical_repo_path;
use serde_json::{Map, Value};

/// Root manifest file name.
pub const BINDINGS_FILE: &str = "pdd-bindings.json";
/// The only manifest schema version any current reader recognises.
pub const BINDINGS_SCHEMA_VERSION: &str = "pdd.bindings.v1";

const ROOT_FIELDS: &[&str] = &["schema_version", "modules"];
const MODULE_FIELDS: &[&str] = &["module", "prompt", "stories", "reason", "port_attempt"];

/// One element of the root `modules` array, kept in document order.
///
/// Fields that are present but have the wrong JSON type are reported as
/// diagnostics and exposed as absent, matching every current reader. Whether a
/// key was present at all is preserved separately (`has_prompt`, `has_stories`)
/// because the runtime binding plan distinguishes a planned entry from a
/// malformed one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingEntry {
    index: usize,
    module: String,
    prompt: Option<String>,
    has_prompt: bool,
    stories: Vec<String>,
    has_stories: bool,
    reason: Option<String>,
    port_attempt: Option<String>,
}

impl BindingEntry {
    /// Zero-based position in the root `modules` array.
    pub fn index(&self) -> usize {
        self.index
    }

    /// `module` exactly as written.
    pub fn module(&self) -> &str {
        &self.module
    }

    /// `prompt` exactly as written, when it is a string.
    pub fn prompt(&self) -> Option<&str> {
        self.prompt.as_deref()
    }

    /// Whether the entry has a `prompt` key, even one with a non-string value.
    pub fn has_prompt(&self) -> bool {
        self.has_prompt
    }

    /// `stories` string elements exactly as written.
    pub fn stories(&self) -> &[String] {
        &self.stories
    }

    /// Whether the entry has a `stories` key, even one with a non-array value.
    pub fn has_stories(&self) -> bool {
        self.has_stories
    }

    /// `reason` exactly as written, when it is a string.
    pub fn reason(&self) -> Option<&str> {
        self.reason.as_deref()
    }

    /// `port_attempt` exactly as written, when it is a string.
    pub fn port_attempt(&self) -> Option<&str> {
        self.port_attempt.as_deref()
    }

    /// A planned entry declares a module but no usable prompt string.
    ///
    /// `has_prompt` still distinguishes a missing key from a present non-string
    /// value, because the runtime binding plan treats `"prompt": null` as a
    /// declared binding.
    pub fn is_planned(&self) -> bool {
        self.prompt.is_none()
    }

    /// The declared module after removing one leading `./`, when it is a
    /// canonical repository-relative path.
    pub fn normalized_module(&self) -> Option<&str> {
        normalize_declared_path(&self.module)
    }

    /// The declared prompt after removing one leading `./`, when it is a
    /// canonical repository-relative path.
    pub fn normalized_prompt(&self) -> Option<&str> {
        self.prompt.as_deref().and_then(normalize_declared_path)
    }
}

/// Remove one leading `./` and accept the result only when it is a canonical
/// repository-relative path. This is the normalisation the arch graph and lint
/// already apply; the ownership readers intentionally keep raw strings.
pub fn normalize_declared_path(raw: &str) -> Option<&str> {
    let stripped = raw.strip_prefix("./").unwrap_or(raw);
    is_canonical_repo_path(stripped).then_some(stripped)
}

/// A structural or semantic problem found while reading the manifest.
///
/// Diagnostics are informational: no caller is forced to fail. They are
/// emitted in document order, and unknown fields in their document order
/// (serde_json preserves insertion order here), so the same bytes always
/// produce the same list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BindingsDiagnostic {
    /// The bytes are not valid UTF-8 (strict byte parse only) or not valid JSON.
    JsonSyntax {
        message: String,
    },
    RootNotObject,
    UnsupportedSchemaVersion {
        found: Option<String>,
    },
    ModulesMissing,
    ModulesNotArray,
    EntryNotObject {
        index: usize,
    },
    ModuleMissing {
        index: usize,
    },
    ModuleNotString {
        index: usize,
    },
    PromptNotString {
        index: usize,
    },
    StoriesNotArray {
        index: usize,
    },
    StoryNotString {
        index: usize,
        story: usize,
    },
    ReasonNotString {
        index: usize,
    },
    PortAttemptNotString {
        index: usize,
    },
    UnknownRootField {
        field: String,
    },
    UnknownEntryField {
        index: usize,
        field: String,
    },
    EmptyModule {
        index: usize,
    },
    NonCanonicalModule {
        index: usize,
        module: String,
    },
    NonCanonicalPrompt {
        index: usize,
        prompt: String,
    },
    DuplicateModule {
        module: String,
        first_index: usize,
        duplicate_index: usize,
    },
}

impl BindingsDiagnostic {
    /// Stable machine-readable code for report rows.
    pub fn code(&self) -> &'static str {
        match self {
            Self::JsonSyntax { .. } => "json-syntax",
            Self::RootNotObject => "root-not-object",
            Self::UnsupportedSchemaVersion { .. } => "unsupported-schema-version",
            Self::ModulesMissing => "modules-missing",
            Self::ModulesNotArray => "modules-not-array",
            Self::EntryNotObject { .. } => "entry-not-object",
            Self::ModuleMissing { .. } => "module-missing",
            Self::ModuleNotString { .. } => "module-not-string",
            Self::PromptNotString { .. } => "prompt-not-string",
            Self::StoriesNotArray { .. } => "stories-not-array",
            Self::StoryNotString { .. } => "story-not-string",
            Self::ReasonNotString { .. } => "reason-not-string",
            Self::PortAttemptNotString { .. } => "port-attempt-not-string",
            Self::UnknownRootField { .. } => "unknown-root-field",
            Self::UnknownEntryField { .. } => "unknown-entry-field",
            Self::EmptyModule { .. } => "empty-module",
            Self::NonCanonicalModule { .. } => "non-canonical-module",
            Self::NonCanonicalPrompt { .. } => "non-canonical-prompt",
            Self::DuplicateModule { .. } => "duplicate-module",
        }
    }
}

/// The result of reading one manifest. Raw material is always available;
/// callers decide which diagnostics are fatal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingsManifest {
    schema_version: Option<String>,
    root_is_object: bool,
    modules: Option<Vec<BindingEntry>>,
    diagnostics: Vec<BindingsDiagnostic>,
}

impl BindingsManifest {
    /// Parse text that is already known to be UTF-8.
    pub fn parse_str(text: &str) -> Self {
        match serde_json::from_str::<Value>(text) {
            Ok(value) => Self::from_value(value),
            Err(err) => Self::syntax_error(err.to_string()),
        }
    }

    /// Parse bytes strictly: invalid UTF-8 is a JSON syntax error, as with
    /// `serde_json::from_slice`.
    pub fn parse_bytes(bytes: &[u8]) -> Self {
        match serde_json::from_slice::<Value>(bytes) {
            Ok(value) => Self::from_value(value),
            Err(err) => Self::syntax_error(err.to_string()),
        }
    }

    /// Parse bytes after lossy UTF-8 replacement, the ownership readers'
    /// historical behaviour.
    pub fn parse_bytes_lossy(bytes: &[u8]) -> Self {
        Self::parse_str(&String::from_utf8_lossy(bytes))
    }

    fn syntax_error(message: String) -> Self {
        Self {
            schema_version: None,
            root_is_object: false,
            modules: None,
            diagnostics: vec![BindingsDiagnostic::JsonSyntax { message }],
        }
    }

    fn from_value(value: Value) -> Self {
        let mut diagnostics = Vec::new();
        let Value::Object(obj) = value else {
            diagnostics.push(BindingsDiagnostic::RootNotObject);
            return Self {
                schema_version: None,
                root_is_object: false,
                modules: None,
                diagnostics,
            };
        };
        let schema_version = obj
            .get("schema_version")
            .and_then(Value::as_str)
            .map(String::from);
        if schema_version.as_deref() != Some(BINDINGS_SCHEMA_VERSION) {
            diagnostics.push(BindingsDiagnostic::UnsupportedSchemaVersion {
                found: schema_version.clone(),
            });
        }
        for field in obj.keys() {
            if !ROOT_FIELDS.contains(&field.as_str()) {
                diagnostics.push(BindingsDiagnostic::UnknownRootField {
                    field: field.clone(),
                });
            }
        }

        let modules = match obj.get("modules") {
            None => {
                diagnostics.push(BindingsDiagnostic::ModulesMissing);
                None
            }
            Some(Value::Array(items)) => Some(Self::parse_modules(items, &mut diagnostics)),
            Some(_) => {
                diagnostics.push(BindingsDiagnostic::ModulesNotArray);
                None
            }
        };

        let mut seen: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
        if let Some(entries) = &modules {
            for entry in entries {
                if let Some(&first) = seen.get(entry.module()) {
                    diagnostics.push(BindingsDiagnostic::DuplicateModule {
                        module: entry.module().to_string(),
                        first_index: first,
                        duplicate_index: entry.index(),
                    });
                } else {
                    seen.insert(entry.module(), entry.index());
                }
            }
        }

        Self {
            schema_version,
            root_is_object: true,
            modules,
            diagnostics,
        }
    }

    fn parse_modules(
        items: &[Value],
        diagnostics: &mut Vec<BindingsDiagnostic>,
    ) -> Vec<BindingEntry> {
        let mut entries = Vec::new();
        for (index, item) in items.iter().enumerate() {
            let Some(obj) = item.as_object() else {
                diagnostics.push(BindingsDiagnostic::EntryNotObject { index });
                continue;
            };
            let module = match obj.get("module") {
                None => {
                    diagnostics.push(BindingsDiagnostic::ModuleMissing { index });
                    continue;
                }
                Some(Value::String(module)) => module.clone(),
                Some(_) => {
                    diagnostics.push(BindingsDiagnostic::ModuleNotString { index });
                    continue;
                }
            };
            if module.is_empty() {
                diagnostics.push(BindingsDiagnostic::EmptyModule { index });
            } else if normalize_declared_path(&module).is_none() {
                diagnostics.push(BindingsDiagnostic::NonCanonicalModule {
                    index,
                    module: module.clone(),
                });
            }

            let has_prompt = obj.contains_key("prompt");
            let prompt = match obj.get("prompt") {
                Some(Value::String(prompt)) => {
                    if normalize_declared_path(prompt).is_none() {
                        diagnostics.push(BindingsDiagnostic::NonCanonicalPrompt {
                            index,
                            prompt: prompt.clone(),
                        });
                    }
                    Some(prompt.clone())
                }
                Some(_) => {
                    diagnostics.push(BindingsDiagnostic::PromptNotString { index });
                    None
                }
                None => None,
            };

            let has_stories = obj.contains_key("stories");
            let mut stories = Vec::new();
            match obj.get("stories") {
                Some(Value::Array(items)) => {
                    for (story, item) in items.iter().enumerate() {
                        match item {
                            Value::String(story) => stories.push(story.clone()),
                            _ => diagnostics
                                .push(BindingsDiagnostic::StoryNotString { index, story }),
                        }
                    }
                }
                Some(_) => diagnostics.push(BindingsDiagnostic::StoriesNotArray { index }),
                None => {}
            }

            let reason = parse_optional_string(
                obj,
                "reason",
                BindingsDiagnostic::ReasonNotString { index },
                diagnostics,
            );
            let port_attempt = parse_optional_string(
                obj,
                "port_attempt",
                BindingsDiagnostic::PortAttemptNotString { index },
                diagnostics,
            );

            for field in obj.keys() {
                if !MODULE_FIELDS.contains(&field.as_str()) {
                    diagnostics.push(BindingsDiagnostic::UnknownEntryField {
                        index,
                        field: field.clone(),
                    });
                }
            }

            entries.push(BindingEntry {
                index,
                module,
                prompt,
                has_prompt,
                stories,
                has_stories,
                reason,
                port_attempt,
            });
        }
        entries
    }

    /// Declared `schema_version`, when it is a string.
    pub fn schema_version(&self) -> Option<&str> {
        self.schema_version.as_deref()
    }

    /// Whether the root is an object declaring `pdd.bindings.v1`.
    pub fn has_supported_schema(&self) -> bool {
        self.root_is_object && self.schema_version.as_deref() == Some(BINDINGS_SCHEMA_VERSION)
    }

    /// Entries from the `modules` array, or `None` when the key is missing or
    /// is not an array. An empty array yields `Some(&[])`.
    pub fn modules(&self) -> Option<&[BindingEntry]> {
        self.modules.as_deref()
    }

    /// Entries, or an empty slice when no `modules` array could be read.
    pub fn entries(&self) -> &[BindingEntry] {
        self.modules.as_deref().unwrap_or_default()
    }

    pub fn diagnostics(&self) -> &[BindingsDiagnostic] {
        &self.diagnostics
    }

    /// The JSON parser's message, when the bytes were not valid JSON.
    pub fn json_syntax_error(&self) -> Option<&str> {
        self.diagnostics.iter().find_map(|d| match d {
            BindingsDiagnostic::JsonSyntax { message } => Some(message.as_str()),
            _ => None,
        })
    }

    /// Group entries by their raw module string. Module keys are sorted and
    /// entries stay in document order, so the result is deterministic.
    pub fn group_by_module(&self) -> std::collections::BTreeMap<&str, Vec<&BindingEntry>> {
        let mut grouped: std::collections::BTreeMap<&str, Vec<&BindingEntry>> =
            std::collections::BTreeMap::new();
        for entry in self.entries() {
            grouped.entry(entry.module()).or_default().push(entry);
        }
        grouped
    }
}

fn parse_optional_string(
    obj: &Map<String, Value>,
    field: &str,
    invalid: BindingsDiagnostic,
    diagnostics: &mut Vec<BindingsDiagnostic>,
) -> Option<String> {
    match obj.get(field) {
        Some(Value::String(value)) => Some(value.clone()),
        Some(_) => {
            diagnostics.push(invalid);
            None
        }
        None => None,
    }
}
