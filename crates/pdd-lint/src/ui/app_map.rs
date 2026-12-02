use crate::ui::screen_design::{
    lint_screen_design, AppMapDesignInput, PromptDesignInput, ScreenDef, StylesheetInput,
};
use pdd_core::workspace::WorkspacePolicy;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

const MAX_SAFE_TIMER_INT: i64 = 9_007_199_254_740_991;

pub fn is_app_map_path_exact(path: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?:^|/)(?:app-map\.json|app/maps/[^/]+\.json)$").expect("re"))
        .is_match(path)
}

pub fn is_test_json_path_exact(path: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^(?:tests?|.*/tests?)/.*\.json$").expect("re"))
        .is_match(path)
}

pub fn is_fixture_path(path: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?:^|/)fixtures/").expect("re"))
        .is_match(path)
}

pub fn is_valid_app_map_schema_version(doc: &Map<String, Value>) -> bool {
    match doc.get("schema_version") {
        None => true,
        Some(Value::String(s)) => {
            matches!(
                s.as_str(),
                "prompt-runtime.app-map.v1" | "prompt-runtime.app-map.v2"
            )
        }
        Some(_) => false,
    }
}

pub fn read_pointer<'a>(obj: Option<&'a Value>, pointer: &str) -> Option<&'a Value> {
    let root = obj?;
    if pointer.is_empty() {
        return Some(root);
    }
    let rest = pointer.strip_prefix('/')?;
    let mut cur = root;
    for seg in rest.split('/') {
        let key = seg.replace("~1", "/").replace("~0", "~");
        match cur {
            Value::Array(arr) => {
                let idx = key.parse::<usize>().ok()?;
                cur = arr.get(idx)?;
            }
            Value::Object(map) => {
                cur = map.get(&key)?;
            }
            _ => return None,
        }
    }
    Some(cur)
}

pub fn has_pointer(obj: Option<&Value>, pointer: &str) -> bool {
    read_pointer(obj, pointer).is_some()
}

pub struct SchemaPointerHit<'a> {
    exists: bool,
    required: bool,
    schema: Option<&'a Map<String, Value>>,
}

impl<'a> SchemaPointerHit<'a> {
    pub fn exists(&self) -> bool {
        self.exists
    }

    pub fn required(&self) -> bool {
        self.required
    }

    pub fn schema(&self) -> Option<&'a Map<String, Value>> {
        self.schema
    }
}

pub fn read_schema_pointer<'a>(
    state_schema: Option<&'a Value>,
    pointer: &str,
) -> SchemaPointerHit<'a> {
    let miss = SchemaPointerHit {
        exists: false,
        required: false,
        schema: None,
    };
    let Some(Value::Object(root_map)) = state_schema else {
        return miss;
    };
    let Some(rest) = pointer.strip_prefix('/') else {
        return miss;
    };
    let segments: Vec<&str> = rest.split('/').collect();

    fn visit<'a>(
        cur: &'a Map<String, Value>,
        segs: &[&str],
        required: bool,
    ) -> SchemaPointerHit<'a> {
        let miss = SchemaPointerHit {
            exists: false,
            required: false,
            schema: None,
        };
        if cur.get("$contract").is_some_and(Value::is_string)
            || cur.get("$ref").is_some_and(Value::is_string)
        {
            return SchemaPointerHit {
                exists: true,
                required: false,
                schema: Some(cur),
            };
        }
        if segs.is_empty() {
            return SchemaPointerHit {
                exists: true,
                required,
                schema: Some(cur),
            };
        }
        for union_key in ["oneOf", "anyOf", "allOf"] {
            if let Some(arr) = cur.get(union_key).and_then(Value::as_array) {
                for branch in arr {
                    if let Some(bmap) = branch.as_object() {
                        let hit = visit(bmap, segs, false);
                        if hit.exists {
                            return hit;
                        }
                    }
                }
            }
        }
        let key = segs[0].replace("~1", "/").replace("~0", "~");
        let rest = &segs[1..];
        let types: Vec<&str> = match cur.get("type") {
            Some(Value::String(s)) => vec![s.as_str()],
            Some(Value::Array(arr)) => arr.iter().filter_map(Value::as_str).collect(),
            _ => Vec::new(),
        };
        let is_arr_idx = key == "-"
            || key == "0"
            || (!key.is_empty()
                && !key.starts_with('0')
                && key.bytes().all(|b| b.is_ascii_digit()));
        if (types.contains(&"array")
            || cur.contains_key("items")
            || cur.get("prefixItems").is_some_and(Value::is_array))
            && is_arr_idx
        {
            if let Some(prefix) = cur.get("prefixItems").and_then(Value::as_array) {
                if key != "-" {
                    if let Ok(idx) = key.parse::<usize>() {
                        if let Some(item_map) = prefix.get(idx).and_then(Value::as_object) {
                            return visit(item_map, rest, false);
                        }
                    }
                }
            }
            if let Some(items_map) = cur.get("items").and_then(Value::as_object) {
                return visit(items_map, rest, false);
            }
            if cur.get("items") != Some(&Value::Bool(false)) {
                return SchemaPointerHit {
                    exists: true,
                    required: false,
                    schema: None,
                };
            }
        }
        if let Some(props) = cur.get("properties").and_then(Value::as_object) {
            if let Some(prop_map) = props.get(&key).and_then(Value::as_object) {
                let is_req = required
                    && cur
                        .get("required")
                        .and_then(Value::as_array)
                        .is_some_and(|req| req.iter().any(|r| r.as_str() == Some(key.as_str())));
                return visit(prop_map, rest, is_req);
            }
        }
        if types.contains(&"object") || cur.contains_key("additionalProperties") {
            match cur.get("additionalProperties") {
                Some(Value::Bool(true)) => {
                    return SchemaPointerHit {
                        exists: true,
                        required: false,
                        schema: None,
                    };
                }
                Some(Value::Object(ap_map)) => return visit(ap_map, rest, false),
                Some(Value::Bool(false)) => {}
                _ => {
                    if !cur.contains_key("properties") && types.contains(&"object") {
                        return SchemaPointerHit {
                            exists: true,
                            required: false,
                            schema: None,
                        };
                    }
                }
            }
        }
        miss
    }

    visit(root_map, &segments, true)
}

pub fn set_pointer(obj: &mut Value, pointer: &str, value: Value) {
    let Some(rest) = pointer.strip_prefix('/') else {
        return;
    };
    let segs: Vec<String> = rest
        .split('/')
        .map(|s| s.replace("~1", "/").replace("~0", "~"))
        .collect();
    if segs.is_empty() {
        return;
    }
    let mut cur = obj;
    for key in &segs[..segs.len() - 1] {
        match cur {
            Value::Array(arr) => {
                let Ok(idx) = key.parse::<usize>() else {
                    return;
                };
                if idx >= arr.len() || !(arr[idx].is_object() || arr[idx].is_array()) {
                    return;
                }
                cur = &mut arr[idx];
            }
            Value::Object(map) => {
                let needs_obj = map
                    .get(key)
                    .is_none_or(|v| !(v.is_object() || v.is_array()));
                if needs_obj {
                    map.insert(key.clone(), Value::Object(Map::new()));
                }
                cur = map.get_mut(key).expect("inserted");
            }
            _ => return,
        }
    }
    let last = segs.last().expect("non-empty");
    match cur {
        Value::Array(arr) => {
            if let Ok(idx) = last.parse::<usize>() {
                if idx < arr.len() {
                    arr[idx] = value;
                } else if idx == arr.len() {
                    arr.push(value);
                }
            }
        }
        Value::Object(map) => {
            map.insert(last.clone(), value);
        }
        _ => {}
    }
}

pub struct DiscoveredMapsAndTests {
    test_json_paths: Vec<String>,
    map_paths: BTreeSet<String>,
    parsed_app_maps: HashMap<String, Value>,
    app_map_parse_errors: HashSet<String>,
}

impl DiscoveredMapsAndTests {
    pub fn test_json_paths(&self) -> &[String] {
        &self.test_json_paths
    }

    pub fn map_paths(&self) -> &BTreeSet<String> {
        &self.map_paths
    }

    pub fn parsed_app_maps(&self) -> &HashMap<String, Value> {
        &self.parsed_app_maps
    }

    pub fn app_map_parse_errors(&self) -> &HashSet<String> {
        &self.app_map_parse_errors
    }
}

pub fn discover_test_and_app_maps<F>(
    files: &[String],
    policy: &WorkspacePolicy,
    mut read_file: F,
) -> DiscoveredMapsAndTests
where
    F: FnMut(&str) -> Result<String, String>,
{
    let test_json_paths: Vec<String> = files
        .iter()
        .filter(|p| is_test_json_path_exact(p))
        .cloned()
        .collect();
    let mut map_paths: BTreeSet<String> = files
        .iter()
        .filter(|p| !is_fixture_path(p) && is_app_map_path_exact(p))
        .cloned()
        .collect();

    for test_file in &test_json_paths {
        if is_fixture_path(test_file) {
            continue;
        }
        let Ok(raw) = read_file(test_file) else {
            continue;
        };
        if !raw.contains("\"app_maps\"") {
            continue;
        }
        if let Ok(doc) = serde_json::from_str::<Value>(&raw) {
            if let Some(arr) = doc.get("app_maps").and_then(Value::as_array) {
                for cand in arr.iter().filter_map(Value::as_str) {
                    let norm = cand.trim().strip_prefix("./").unwrap_or(cand.trim());
                    if !norm.is_empty() && !is_fixture_path(norm) && policy.allows(norm) {
                        map_paths.insert(norm.to_string());
                    }
                }
            }
        }
    }

    let mut parsed_app_maps = HashMap::new();
    let mut app_map_parse_errors = HashSet::new();
    for map_path in &map_paths {
        match read_file(map_path)
            .and_then(|s| serde_json::from_str::<Value>(&s).map_err(|e| e.to_string()))
        {
            Ok(doc) => {
                parsed_app_maps.insert(map_path.clone(), doc);
            }
            Err(_) => {
                app_map_parse_errors.insert(map_path.clone());
            }
        }
    }

    DiscoveredMapsAndTests {
        test_json_paths,
        map_paths,
        parsed_app_maps,
        app_map_parse_errors,
    }
}

pub struct AppMapLintCtx<'a, FRead, FExists, FDeclares> {
    pub prompt_records: &'a [PromptDesignInput],
    pub prompt_filter: Option<&'a HashSet<String>>,
    pub app_map_filter: Option<&'a HashSet<String>>,
    pub discovered: &'a DiscoveredMapsAndTests,
    pub read_file: FRead,
    pub prompt_exists: FExists,
    pub prompt_declares_op: FDeclares,
}

fn json_str_or_null(val: Option<&Value>) -> String {
    match val {
        Some(v) => serde_json::to_string(v).unwrap_or_else(|_| "null".to_string()),
        None => "null".to_string(),
    }
}

fn as_safe_int(val: Option<&Value>) -> Option<i64> {
    let n = val?.as_i64()?;
    (0..=MAX_SAFE_TIMER_INT).contains(&n).then_some(n)
}

pub fn lint_app_maps<FRead, FExists, FDeclares>(
    mut ctx: AppMapLintCtx<'_, FRead, FExists, FDeclares>,
    warnings: &mut Vec<(String, String)>,
) -> usize
where
    FRead: FnMut(&str) -> Result<String, String>,
    FExists: FnMut(&str) -> bool,
    FDeclares: FnMut(&str, &str) -> bool,
{
    if ctx.prompt_records.iter().any(|r| !r.drawings.is_empty()) {
        let mut app_maps = Vec::new();
        let mut css_paths = BTreeSet::new();
        let inspected: HashSet<&str> = ctx.prompt_records.iter().map(|r| r.path.as_str()).collect();
        for map_path in ctx.discovered.map_paths() {
            if ctx.app_map_filter.is_some_and(|f| !f.contains(map_path)) {
                continue;
            }
            let Some(Value::Object(doc)) = ctx.discovered.parsed_app_maps().get(map_path) else {
                continue;
            };
            if !is_valid_app_map_schema_version(doc) {
                continue;
            }
            if doc
                .get("name")
                .is_some_and(|v| v.as_str().is_none_or(str::is_empty))
            {
                continue;
            }
            let Some(raw_screens) = doc.get("screens").and_then(Value::as_array) else {
                continue;
            };
            let top_sheets: Vec<String> = doc
                .get("stylesheets")
                .and_then(Value::as_array)
                .map(|a| {
                    a.iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect()
                })
                .unwrap_or_default();
            let mut screens = Vec::new();
            for (idx, s) in raw_screens.iter().enumerate() {
                let Some(sobj) = s.as_object() else { continue };
                let Some(pp) = sobj.get("prompt_path").and_then(Value::as_str) else {
                    continue;
                };
                let source = sobj
                    .get("source")
                    .and_then(Value::as_str)
                    .unwrap_or("operation")
                    .to_string();
                let format = sobj
                    .get("format")
                    .and_then(Value::as_str)
                    .map(String::from)
                    .unwrap_or_else(|| {
                        if source == "mockup" {
                            "svg".to_string()
                        } else {
                            "html".to_string()
                        }
                    });
                let id = sobj
                    .get("id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .unwrap_or_else(|| {
                        if idx == 0 {
                            "main".to_string()
                        } else {
                            format!("screen-{}", idx + 1)
                        }
                    });
                let s_sheets: Vec<String> = sobj
                    .get("stylesheets")
                    .and_then(Value::as_array)
                    .map(|a| {
                        a.iter()
                            .filter_map(Value::as_str)
                            .map(String::from)
                            .collect()
                    })
                    .unwrap_or_default();
                if source == "operation" && format == "html" && inspected.contains(pp) {
                    for c in top_sheets.iter().chain(s_sheets.iter()) {
                        css_paths.insert(c.clone());
                    }
                }
                screens.push(ScreenDef {
                    id,
                    prompt_path: pp.to_string(),
                    source,
                    format,
                    stylesheets: s_sheets,
                });
            }
            app_maps.push(AppMapDesignInput {
                path: map_path.clone(),
                stylesheets: top_sheets,
                screens,
            });
        }
        if !app_maps.is_empty() {
            let stylesheets: Vec<StylesheetInput> = css_paths
                .into_iter()
                .map(|css_path| match (ctx.read_file)(&css_path) {
                    Ok(content) => StylesheetInput {
                        path: css_path,
                        content: Some(content),
                        error: None,
                    },
                    Err(err) => StylesheetInput {
                        path: css_path,
                        content: None,
                        error: Some(err),
                    },
                })
                .collect();
            for text in lint_screen_design(&app_maps, &stylesheets, ctx.prompt_records) {
                warnings.push((text.clone(), text));
            }
        }
    }

    let mut inspected_app_maps = 0usize;
    for map_path in ctx.discovered.map_paths() {
        if ctx.app_map_filter.is_some_and(|f| !f.contains(map_path)) {
            continue;
        }
        inspected_app_maps += 1;
        if ctx.discovered.app_map_parse_errors().contains(map_path) {
            if ctx.app_map_filter.is_some() || ctx.prompt_filter.is_none() {
                warnings.push((
                    format!("{map_path}\0mapjson"),
                    format!("Warning: {map_path}: app-map.json is not valid JSON; fix syntax (omit \"schema_version\" for compact app-map.json or set \"schema_version\": \"prompt-runtime.app-map.v1\")."),
                ));
            }
            continue;
        }
        let Some(Value::Object(map_doc)) = ctx.discovered.parsed_app_maps().get(map_path) else {
            continue;
        };
        let screen_entries: Vec<(&Map<String, Value>, usize)> = map_doc
            .get("screens")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .enumerate()
                    .filter_map(|(i, s)| Some((s.as_object()?, i)))
                    .collect()
            })
            .unwrap_or_default();
        let timers = map_doc.get("timers").and_then(Value::as_array);
        let handlers = map_doc.get("handlers").and_then(Value::as_array);

        if ctx.app_map_filter.is_none() {
            if let Some(pf) = ctx.prompt_filter {
                let mut referenced = HashSet::new();
                for (s, _) in &screen_entries {
                    if let Some(p) = s.get("prompt_path").and_then(Value::as_str) {
                        referenced.insert(p);
                    }
                }
                if let Some(arr) = handlers {
                    for h in arr {
                        if let Some(p) = h
                            .get("handler")
                            .and_then(|x| x.get("prompt_path"))
                            .and_then(Value::as_str)
                        {
                            referenced.insert(p);
                        }
                    }
                }
                if let Some(arr) = timers {
                    for t in arr {
                        if let Some(p) = t
                            .get("handler")
                            .and_then(|x| x.get("prompt_path"))
                            .and_then(Value::as_str)
                        {
                            referenced.insert(p);
                        }
                    }
                }
                if !referenced.iter().any(|p| pf.contains(*p)) {
                    continue;
                }
            }
        }

        if map_doc.contains_key("schema_version") && !is_valid_app_map_schema_version(map_doc) {
            warnings.push((
                format!("{map_path}\0mapschema"),
                format!(
                    "Warning: {map_path}: app-map schema_version {} is invalid; set \"schema_version\": \"prompt-runtime.app-map.v1\" (or omit it for compact app-map.json).",
                    json_str_or_null(map_doc.get("schema_version"))
                ),
            ));
        }
        if screen_entries.is_empty()
            && (ctx.app_map_filter.is_some() || ctx.prompt_filter.is_none())
        {
            warnings.push((
                format!("{map_path}\0mapscreens"),
                format!(
                    "Warning: {map_path}: app-map.json must declare a non-empty \"screens\" array."
                ),
            ));
        }

        let mut valid_screen_ids = HashSet::new();
        let mut screen_prompt_by_id: HashMap<String, String> = HashMap::new();
        for &(screen, s_idx) in &screen_entries {
            let s_id = screen
                .get("id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from)
                .unwrap_or_else(|| {
                    if s_idx == 0 {
                        "main".to_string()
                    } else {
                        format!("screen-{}", s_idx + 1)
                    }
                });
            if s_id != "*" {
                valid_screen_ids.insert(s_id.clone());
            }
            if let Some(pp) = screen
                .get("prompt_path")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
            {
                screen_prompt_by_id.insert(s_id.clone(), pp.to_string());
                if !(ctx.prompt_exists)(pp) {
                    warnings.push((
                        format!("{map_path}\0mapscreen\0{s_idx}"),
                        format!(
                            "Warning: {map_path} (screen \"{s_id}\"): screen prompt_path \"{pp}\" does not exist in Git-visible prompts; point prompt_path to an existing prompts/*.prompt.md file and run git add."
                        ),
                    ));
                }
            } else if screen.get("source").and_then(Value::as_str) != Some("static") {
                warnings.push((
                    format!("{map_path}\0mapscreenmissing\0{s_idx}"),
                    format!(
                        "Warning: {map_path} (screen \"{s_id}\"): screen prompt_path is missing; set \"prompt_path\": \"prompts/<screen>.prompt.md\"."
                    ),
                ));
            }
        }

        let has_state_schema = map_doc.get("state_schema").is_some_and(Value::is_object);
        if map_doc.contains_key("state_schema") && !has_state_schema {
            warnings.push((
                format!("{map_path}\0mapstateschema"),
                format!("Warning: {map_path}: state_schema must be a JSON Schema object (or omit it for compact app-map.json)."),
            ));
        }

        if let Some(raw_timers) = map_doc.get("timers") {
            lint_timers(
                map_path,
                map_doc,
                raw_timers,
                &valid_screen_ids,
                &screen_prompt_by_id,
                has_state_schema,
                &mut ctx.prompt_exists,
                &mut ctx.prompt_declares_op,
                warnings,
            );
        }
        if has_state_schema {
            lint_state_schema_refs(map_path, map_doc, &screen_entries, warnings);
        }
    }
    inspected_app_maps
}

#[allow(clippy::too_many_arguments)]
fn lint_timers<FExists, FDeclares>(
    map_path: &str,
    map_doc: &Map<String, Value>,
    raw_timers: &Value,
    valid_screen_ids: &HashSet<String>,
    screen_prompt_by_id: &HashMap<String, String>,
    has_state_schema: bool,
    prompt_exists: &mut FExists,
    prompt_declares_op: &mut FDeclares,
    warnings: &mut Vec<(String, String)>,
) where
    FExists: FnMut(&str) -> bool,
    FDeclares: FnMut(&str, &str) -> bool,
{
    let Some(arr) = raw_timers.as_array().filter(|a| a.len() <= 16) else {
        warnings.push((
            format!("{map_path}\0timersarr"),
            format!("Warning: {map_path}: timers must be an array of at most 16 timer objects."),
        ));
        return;
    };
    let mut seen_screens = HashSet::new();
    for (t_idx, raw_t) in arr.iter().enumerate() {
        let t_label = raw_t
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .unwrap_or_else(|| format!("timers[{t_idx}]"));
        let Some(timer) = raw_t.as_object() else {
            warnings.push((
                format!("{map_path}\0timerobj\0{t_idx}"),
                format!("Warning: {map_path} (timer \"{t_label}\"): timer entry must be an object with id, screen, interval_ms, enabled_pointer, generation_pointer, handler, input, state and next."),
            ));
            continue;
        };
        let screen_str = timer.get("screen").and_then(Value::as_str);
        if screen_str
            .is_none_or(|s| s == "*" || !valid_screen_ids.contains(s) || seen_screens.contains(s))
        {
            warnings.push((
                format!("{map_path}\0timerscreen\0{t_idx}"),
                format!(
                    "Warning: {map_path} (timer \"{t_label}\"): timer screen {} must name a unique existing non-wildcard screen id from screens[].",
                    json_str_or_null(timer.get("screen"))
                ),
            ));
        } else if let Some(s) = screen_str {
            seen_screens.insert(s.to_string());
        }

        let interval_ok = timer
            .get("interval_ms")
            .and_then(Value::as_i64)
            .is_some_and(|v| (1000..=3_600_000).contains(&v));
        if !interval_ok {
            let shown = timer
                .get("interval_ms")
                .map(|v| serde_json::to_string(v).unwrap_or_default())
                .unwrap_or_else(|| "undefined".to_string());
            warnings.push((
                format!("{map_path}\0timerinterval\0{t_idx}"),
                format!("Warning: {map_path} (timer \"{t_label}\"): interval_ms ({shown}) must be an integer from 1000 to 3600000 (for example \"interval_ms\": 1000)."),
            ));
        }

        let en_ptr = timer.get("enabled_pointer").and_then(Value::as_str);
        let en_init = en_ptr.and_then(|p| read_pointer(map_doc.get("initial_state"), p));
        let en_schema = if has_state_schema {
            en_ptr.map(|p| read_schema_pointer(map_doc.get("state_schema"), p))
        } else {
            None
        };
        let en_schema_ok = !has_state_schema
            || en_schema.as_ref().is_some_and(|s| {
                s.exists()
                    && s.required()
                    && s.schema()
                        .and_then(|m| m.get("type"))
                        .and_then(Value::as_str)
                        == Some("boolean")
                    && !s
                        .schema()
                        .is_some_and(|m| m.get("oneOf").is_some_and(Value::is_array))
            });
        if !en_init.is_some_and(Value::is_boolean) || !en_schema_ok {
            warnings.push((
                format!("{map_path}\0timerenabled\0{t_idx}"),
                format!(
                    "Warning: {map_path} (timer \"{t_label}\"): enabled_pointer {} must resolve to a boolean in initial_state and a required {{\"type\": \"boolean\"}} property (without oneOf) in state_schema.",
                    json_str_or_null(timer.get("enabled_pointer"))
                ),
            ));
        }

        let gen_ptr = timer.get("generation_pointer").and_then(Value::as_str);
        let gen_init = gen_ptr.and_then(|p| read_pointer(map_doc.get("initial_state"), p));
        let gen_schema = if has_state_schema {
            gen_ptr.map(|p| read_schema_pointer(map_doc.get("state_schema"), p))
        } else {
            None
        };
        let valid_gen_init = as_safe_int(gen_init).is_some();
        let valid_gen_schema = !has_state_schema
            || gen_schema.as_ref().is_some_and(|s| {
                let Some(sm) = s.schema() else { return false };
                let min_v = as_safe_int(sm.get("minimum"));
                let max_ok = match sm.get("maximum") {
                    None => true,
                    Some(v) => {
                        as_safe_int(Some(v)).is_some_and(|mx| min_v.is_some_and(|mn| mn <= mx))
                    }
                };
                s.exists()
                    && s.required()
                    && sm.get("type").and_then(Value::as_str) == Some("integer")
                    && !sm.get("oneOf").is_some_and(Value::is_array)
                    && min_v.is_some()
                    && max_ok
            });
        if !valid_gen_init || !valid_gen_schema {
            warnings.push((
                format!("{map_path}\0timergen\0{t_idx}"),
                format!(
                    "Warning: {map_path} (timer \"{t_label}\"): generation_pointer {} must resolve to a safe integer 0..9007199254740991 in initial_state and a required {{\"type\": \"integer\", \"minimum\": 0}} property (without oneOf) in state_schema.",
                    json_str_or_null(timer.get("generation_pointer"))
                ),
            ));
        }

        let handler_obj = timer.get("handler").and_then(Value::as_object);
        if timer.contains_key("tick_operation") && handler_obj.is_none() {
            let fallback_prompt = screen_str
                .and_then(|s| screen_prompt_by_id.get(s))
                .map(String::as_str)
                .unwrap_or("prompts/<screen>.prompt.md");
            let op_hint = timer
                .get("tick_operation")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .unwrap_or("<tick_op>");
            warnings.push((
                format!("{map_path}\0timertickkey\0{t_idx}"),
                format!(
                    "Warning: {map_path} (timer \"{t_label}\"): replace tick_operation {} with \"handler\": {{\"prompt_path\": \"{fallback_prompt}\", \"operation\": \"{op_hint}\"}} naming an existing prompt and declared tick operation.",
                    json_str_or_null(timer.get("tick_operation"))
                ),
            ));
        } else {
            let h_prompt = handler_obj
                .and_then(|h| h.get("prompt_path"))
                .and_then(Value::as_str);
            let h_op = handler_obj
                .and_then(|h| h.get("operation"))
                .and_then(Value::as_str);
            match h_prompt {
                Some(hp) if prompt_exists(hp) => {
                    if h_op.is_none_or(|op| op.trim().is_empty() || !prompt_declares_op(hp, op)) {
                        let shown_op = h_op.filter(|s| !s.is_empty()).unwrap_or("<tick_op>");
                        warnings.push((
                            format!("{map_path}\0timerhop\0{t_idx}"),
                            format!(
                                "Warning: {map_path} (timer \"{t_label}\"): tick_operation / handler.operation {} is not declared in {hp}; declare \"{shown_op}\" in {hp} or update handler.operation.",
                                json_str_or_null(handler_obj.and_then(|h| h.get("operation")))
                            ),
                        ));
                    }
                }
                _ => {
                    warnings.push((
                        format!("{map_path}\0timerhprompt\0{t_idx}"),
                        format!(
                            "Warning: {map_path} (timer \"{t_label}\"): handler.prompt_path {} must reference an existing Git-visible prompts/*.prompt.md file.",
                            json_str_or_null(handler_obj.and_then(|h| h.get("prompt_path")))
                        ),
                    ));
                }
            }
        }
    }
}

fn lint_state_schema_refs(
    map_path: &str,
    map_doc: &Map<String, Value>,
    screen_entries: &[(&Map<String, Value>, usize)],
    warnings: &mut Vec<(String, String)>,
) {
    let state_schema = map_doc.get("state_schema");

    fn check_refs(
        node: Option<&Value>,
        label: &str,
        map_path: &str,
        state_schema: Option<&Value>,
        warnings: &mut Vec<(String, String)>,
    ) {
        let Some(v) = node else { return };
        match v {
            Value::Object(map) => {
                if map.len() == 1 {
                    if let Some(ref_str) = map.get("$ref").and_then(Value::as_str) {
                        if let Some(state_ptr) = ref_str.strip_prefix("/state") {
                            if state_ptr.starts_with('/')
                                && !read_schema_pointer(state_schema, state_ptr).exists()
                            {
                                warnings.push((
                                    format!("{map_path}\0stateref\0{label}\0{ref_str}"),
                                    format!(
                                        "Warning: {map_path} ({label}): $ref {} does not resolve in state_schema; declare {state_ptr} in state_schema and initial_state or fix the $ref pointer.",
                                        serde_json::to_string(ref_str).unwrap_or_default()
                                    ),
                                ));
                            }
                        }
                        return;
                    }
                }
                for child in map.values() {
                    check_refs(Some(child), label, map_path, state_schema, warnings);
                }
            }
            Value::Array(arr) => {
                for child in arr {
                    check_refs(Some(child), label, map_path, state_schema, warnings);
                }
            }
            _ => {}
        }
    }

    let check_targets = |state_node: Option<&Value>,
                         label: &str,
                         warnings: &mut Vec<(String, String)>| {
        let Some(Value::Object(map)) = state_node else {
            return;
        };
        if map.len() == 1 && map.get("$ref").is_some_and(Value::is_string) {
            return;
        }
        for key in map.keys() {
            let ptr = if key.starts_with('/') {
                key.clone()
            } else {
                format!("/{}", key.replace('~', "~0").replace('/', "~1"))
            };
            if !read_schema_pointer(state_schema, &ptr).exists() {
                warnings.push((
                    format!("{map_path}\0statetarget\0{label}\0{key}"),
                    format!(
                        "Warning: {map_path} ({label}): state target {} does not resolve in state_schema; declare {ptr} in state_schema and initial_state or update state.",
                        serde_json::to_string(key).unwrap_or_default()
                    ),
                ));
            }
        }
    };

    for &(screen, s_idx) in screen_entries {
        let label = format!(
            "screen \"{}\"",
            screen
                .get("id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from)
                .unwrap_or_else(|| format!("screens[{s_idx}]"))
        );
        check_refs(
            screen.get("input"),
            &label,
            map_path,
            state_schema,
            warnings,
        );
    }
    if let Some(handlers) = map_doc.get("handlers").and_then(Value::as_array) {
        for (h_idx, h_val) in handlers.iter().enumerate() {
            let Some(handler) = h_val.as_object() else {
                continue;
            };
            let h_label = format!(
                "handler \"{}\"",
                handler
                    .get("id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .unwrap_or_else(|| format!("handlers[{h_idx}]"))
            );
            check_refs(
                handler.get("input"),
                &h_label,
                map_path,
                state_schema,
                warnings,
            );
            check_refs(
                handler.get("state"),
                &h_label,
                map_path,
                state_schema,
                warnings,
            );
            check_targets(handler.get("state"), &h_label, warnings);
            if let Some(after) = handler.get("after").and_then(Value::as_array) {
                for (a_idx, a_val) in after.iter().enumerate() {
                    let Some(after_step) = a_val.as_object() else {
                        continue;
                    };
                    let a_label = format!("{h_label} after[{a_idx}]");
                    check_refs(
                        after_step.get("input"),
                        &a_label,
                        map_path,
                        state_schema,
                        warnings,
                    );
                    if let Some(bind) = after_step.get("bind").and_then(Value::as_str) {
                        if bind.starts_with('/')
                            && !read_schema_pointer(state_schema, bind).exists()
                        {
                            warnings.push((
                                format!("{map_path}\0afterbind\0{a_label}\0{bind}"),
                                format!(
                                    "Warning: {map_path} ({a_label}): bind {} does not resolve in state_schema; declare {bind} in state_schema and initial_state or update bind.",
                                    serde_json::to_string(bind).unwrap_or_default()
                                ),
                            ));
                        }
                    }
                }
            }
        }
    }
    if let Some(timers) = map_doc.get("timers").and_then(Value::as_array) {
        for (t_idx, t_val) in timers.iter().enumerate() {
            let Some(timer) = t_val.as_object() else {
                continue;
            };
            let t_label = format!(
                "timer \"{}\"",
                timer
                    .get("id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .unwrap_or_else(|| format!("timers[{t_idx}]"))
            );
            check_refs(
                timer.get("input"),
                &t_label,
                map_path,
                state_schema,
                warnings,
            );
            check_refs(
                timer.get("state"),
                &t_label,
                map_path,
                state_schema,
                warnings,
            );
            check_targets(timer.get("state"), &t_label, warnings);
        }
    }
}

#[derive(Debug, Clone)]
pub struct AppMapEventRefFinding {
    file_path: String,
    line: usize,
    order: usize,
    code: &'static str,
    category: &'static str,
    default_severity: &'static str,
    detail: String,
    fix: String,
}

impl AppMapEventRefFinding {
    pub fn file_path(&self) -> &str {
        &self.file_path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn order(&self) -> usize {
        self.order
    }

    pub fn code(&self) -> &'static str {
        self.code
    }

    pub fn category(&self) -> &'static str {
        self.category
    }

    pub fn default_severity(&self) -> &'static str {
        self.default_severity
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }

    pub fn fix(&self) -> &str {
        &self.fix
    }
}

/// Flag forbidden whole-event pointer `{"$ref": "/event"}` inside app-map handler/timer inputs (#3648).
pub fn collect_app_map_whole_event_ref_findings<F>(
    app_map_paths: &[String],
    mut read_file: F,
) -> Vec<AppMapEventRefFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    fn find_whole_event_refs(
        node: Option<&Value>,
        context_label: &str,
        json_path: &str,
        hits: &mut Vec<(String, String)>,
    ) {
        let Some(val) = node else {
            return;
        };
        match val {
            Value::Array(arr) => {
                for (i, item) in arr.iter().enumerate() {
                    find_whole_event_refs(
                        Some(item),
                        context_label,
                        &format!("{json_path}[{i}]"),
                        hits,
                    );
                }
            }
            Value::Object(map) => {
                if map.len() == 1 && map.get("$ref").and_then(Value::as_str) == Some("/event") {
                    hits.push((context_label.to_string(), json_path.to_string()));
                    return;
                }
                for (k, v) in map {
                    find_whole_event_refs(
                        Some(v),
                        context_label,
                        &format!("{json_path}.{k}"),
                        hits,
                    );
                }
            }
            _ => {}
        }
    }

    let mut findings = Vec::new();
    for map_path in app_map_paths {
        let Some(raw) = read_file(map_path) else {
            continue;
        };
        let Ok(doc) = serde_json::from_str::<Value>(&raw) else {
            continue;
        };
        let Some(obj) = doc.as_object() else {
            continue;
        };
        let mut hits: Vec<(String, String)> = Vec::new();
        if let Some(handlers) = obj.get("handlers").and_then(Value::as_array) {
            for (h_idx, h_val) in handlers.iter().enumerate() {
                let Some(handler) = h_val.as_object() else {
                    continue;
                };
                let h_label = handler
                    .get("id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(|id| format!("handler \"{id}\""))
                    .unwrap_or_else(|| format!("handlers[{h_idx}]"));
                find_whole_event_refs(
                    handler.get("input"),
                    &h_label,
                    &format!("handlers[{h_idx}].input"),
                    &mut hits,
                );
                if let Some(after) = handler.get("after").and_then(Value::as_array) {
                    for (a_idx, a_val) in after.iter().enumerate() {
                        if let Some(a_obj) = a_val.as_object() {
                            find_whole_event_refs(
                                a_obj.get("input"),
                                &format!("{h_label} after[{a_idx}]"),
                                &format!("handlers[{h_idx}].after[{a_idx}].input"),
                                &mut hits,
                            );
                        }
                    }
                }
            }
        }
        if let Some(timers) = obj.get("timers").and_then(Value::as_array) {
            for (t_idx, t_val) in timers.iter().enumerate() {
                let Some(timer) = t_val.as_object() else {
                    continue;
                };
                let t_label = timer
                    .get("id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(|id| format!("timer \"{id}\""))
                    .unwrap_or_else(|| format!("timers[{t_idx}]"));
                find_whole_event_refs(
                    timer.get("input"),
                    &t_label,
                    &format!("timers[{t_idx}].input"),
                    &mut hits,
                );
            }
        }
        for (context_label, json_path) in hits {
            findings.push(AppMapEventRefFinding {
                file_path: map_path.clone(),
                line: 1,
                order: 0,
                code: "app-map-whole-event-ref",
                category: "app map",
                default_severity: "error",
                detail: format!(
                    "Forbidden whole-event pointer {{\"$ref\": \"/event\"}} in {context_label} ({json_path}): app-map handler inputs must reference a specific event field (such as \"/event/value\" or \"/event/key\") or pass a literal value."
                ),
                fix: format!(
                    "Replace {{\"$ref\": \"/event\"}} at {json_path} in {map_path} with a specific field pointer such as {{\"$ref\": \"/event/value\"}}, {{\"$ref\": \"/event/key\"}}, or a literal value"
                ),
            });
        }
    }
    findings
}
