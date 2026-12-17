// Prompt: prompts/cli/scenario-compile.prompt.md

use crate::scenario::checks::{
    apply_pointer_set_in_place, collect_patch_null_warnings, merge_patch_in_place,
    PatchNullWarning, ScenarioRefusal,
};
use crate::scenario::exact_json::{
    stringify_scenario_exact_json as stringify_exact_json, ExactJson, ExactObj,
};
use std::collections::HashMap;

pub(crate) struct MacroCtx<'a> {
    path: &'a str,
    raw_seeds: &'a ExactObj,
    resolved_seeds: HashMap<String, ExactJson>,
    step_inputs: HashMap<String, ExactJson>,
    warnings: Vec<PatchNullWarning>,
    may_have_macro: bool,
}

impl<'a> MacroCtx<'a> {
    pub(crate) fn new(path: &'a str, raw_seeds: &'a ExactObj, may_have_macro: bool) -> Self {
        Self {
            path,
            raw_seeds,
            resolved_seeds: HashMap::new(),
            step_inputs: HashMap::new(),
            warnings: Vec::new(),
            may_have_macro,
        }
    }

    pub(crate) fn record_step_input(&mut self, step_id: String, input: ExactJson) {
        self.step_inputs.insert(step_id, input);
    }

    pub(crate) fn collect_step_patch_null_warnings(
        &mut self,
        target: &ExactJson,
        patch: &ExactJson,
        section: &str,
        step_id: Option<&str>,
        step: Option<usize>,
    ) {
        collect_patch_null_warnings(
            target,
            patch,
            self.path,
            section,
            step_id,
            step,
            &mut self.warnings,
        );
    }

    pub(crate) fn into_warnings(self) -> Vec<PatchNullWarning> {
        self.warnings
    }

    fn resolve_seed(
        &mut self,
        name: &str,
        chain: &[String],
        section: &str,
        step: Option<usize>,
    ) -> Result<ExactJson, ScenarioRefusal> {
        let clean_name = name.strip_prefix("$seed.").unwrap_or(name);
        let Some(seed_val) = self.raw_seeds.get(clean_name) else {
            let declared: Vec<&str> = self
                .raw_seeds
                .js_ordered_entries()
                .into_iter()
                .map(|(k, _)| k)
                .collect();
            let list = if declared.is_empty() {
                "(none)".to_string()
            } else {
                declared.join(", ")
            };
            return Err(ScenarioRefusal::new(
                "invalid-seed",
                section,
                format!("Unknown seed \"{name}\". Declared seeds: {list}."),
                None,
                step,
            ));
        };
        if let Some(cached) = self.resolved_seeds.get(clean_name) {
            return Ok(cached.clone());
        }
        if chain.iter().any(|c| c == clean_name) {
            let mut cyc = chain.to_vec();
            cyc.push(clean_name.to_string());
            return Err(ScenarioRefusal::new(
                "seed-cycle",
                section,
                format!("Seed reference cycle: {}.", cyc.join(" -> ")),
                None,
                step,
            ));
        }
        let mut next_chain = chain.to_vec();
        next_chain.push(clean_name.to_string());
        let expanded = self.expand_value(
            seed_val,
            &format!("seeds.{clean_name}"),
            &next_chain,
            step,
            None,
        )?;
        self.resolved_seeds
            .insert(clean_name.to_string(), expanded.clone());
        Ok(expanded)
    }

    pub(crate) fn resolve_base_ref(
        &mut self,
        raw: &ExactJson,
        chain: &[String],
        section: &str,
        step: Option<usize>,
    ) -> Result<ExactJson, ScenarioRefusal> {
        let Some(r) = raw.as_str().filter(|s| !s.trim().is_empty()) else {
            return Err(ScenarioRefusal::new(
                "invalid-seed",
                section,
                "Reference target must be a nonblank seed or step name.",
                None,
                step,
            ));
        };
        if let Some(step_id) = r.strip_prefix("step:") {
            return self.step_inputs.get(step_id).cloned().ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-seed",
                    section,
                    format!("Unknown earlier step \"{step_id}\" in \"{r}\"."),
                    None,
                    step,
                )
            });
        }
        if r.starts_with("$seed.") || self.raw_seeds.contains_key(r) {
            return self.resolve_seed(r, chain, section, step);
        }
        if let Some(prev) = self.step_inputs.get(r) {
            return Ok(prev.clone());
        }
        Err(ScenarioRefusal::new(
            "invalid-seed",
            section,
            format!("Unknown seed or earlier step \"{r}\"."),
            None,
            step,
        ))
    }

    fn has_macro(&self, value: &ExactJson) -> bool {
        if !self.may_have_macro {
            return false;
        }
        match value {
            ExactJson::Array(arr) => arr.iter().any(|item| self.has_macro(item)),
            ExactJson::Object(obj) => {
                if obj.contains_key("$use")
                    || obj.contains_key("$from")
                    || obj.contains_key("$json")
                    || obj.contains_key("$step")
                    || obj
                        .get("$seed")
                        .and_then(ExactJson::as_str)
                        .is_some_and(|s| self.raw_seeds.contains_key(s))
                    || obj
                        .get("$ref")
                        .and_then(ExactJson::as_str)
                        .is_some_and(|s| {
                            self.raw_seeds.contains_key(s)
                                || s.starts_with("$seed.")
                                || s.starts_with("step:")
                        })
                {
                    return true;
                }
                obj.values().any(|v| self.has_macro(v))
            }
            _ => false,
        }
    }

    pub(crate) fn expand_value(
        &mut self,
        value: &ExactJson,
        section: &str,
        chain: &[String],
        step: Option<usize>,
        step_id: Option<&str>,
    ) -> Result<ExactJson, ScenarioRefusal> {
        if !self.has_macro(value) {
            return Ok(value.clone());
        }
        match value {
            ExactJson::Array(arr) => {
                let mut out = Vec::with_capacity(arr.len());
                for (idx, item) in arr.iter().enumerate() {
                    out.push(self.expand_value(
                        item,
                        &format!("{section}[{idx}]"),
                        chain,
                        step,
                        step_id,
                    )?);
                }
                Ok(ExactJson::Array(out))
            }
            ExactJson::Object(obj) => {
                if let Some(inner_raw) = obj.get("$json") {
                    if obj.len() != 1 {
                        return Err(ScenarioRefusal::new(
                            "invalid-seed",
                            section,
                            "\"$json\" macro cannot have sibling keys.",
                            None,
                            step,
                        ));
                    }
                    let inner = self.expand_value(
                        inner_raw,
                        &format!("{section}.$json"),
                        chain,
                        step,
                        step_id,
                    )?;
                    return Ok(ExactJson::Str(stringify_exact_json(&inner, None)));
                }

                if let Some(spec) = obj.get("$step") {
                    if obj.len() != 1 {
                        return Err(ScenarioRefusal::new(
                            "invalid-step-ref",
                            section,
                            "\"$step\" macro cannot have sibling keys.",
                            None,
                            step,
                        ));
                    }
                    if let Some(s) = spec.as_str().filter(|s| !s.trim().is_empty()) {
                        let (sid, ptr) = match s.find('#') {
                            Some(h) => (&s[..h], &s[h + 1..]),
                            None => (s, ""),
                        };
                        if sid.is_empty() || (!ptr.is_empty() && !ptr.starts_with('/')) {
                            return Err(ScenarioRefusal::new(
                                "invalid-step-ref",
                                section,
                                format!(
                                    "Invalid \"$step\" reference \"{s}\". Use \"<step_id>\" or \"<step_id>#/pointer\"."
                                ),
                                None,
                                step,
                            ));
                        }
                        let mut inner = ExactObj::new();
                        inner.insert("step_id".into(), ExactJson::Str(sid.into()));
                        inner.insert("path".into(), ExactJson::Str(ptr.into()));
                        let mut wrap = ExactObj::new();
                        wrap.insert("$step_result".into(), ExactJson::Object(inner));
                        return Ok(ExactJson::Object(wrap));
                    }
                    if let Some(arr) = spec.as_array() {
                        if arr.len() == 2 {
                            if let (Some(sid), Some(ptr)) =
                                (arr[0].as_str().filter(|s| !s.is_empty()), arr[1].as_str())
                            {
                                if !ptr.is_empty() && !ptr.starts_with('/') {
                                    return Err(ScenarioRefusal::new(
                                        "invalid-step-ref",
                                        section,
                                        format!("Invalid \"$step\" pointer \"{ptr}\"."),
                                        None,
                                        step,
                                    ));
                                }
                                let mut inner = ExactObj::new();
                                inner.insert("step_id".into(), ExactJson::Str(sid.into()));
                                inner.insert("path".into(), ExactJson::Str(ptr.into()));
                                let mut wrap = ExactObj::new();
                                wrap.insert("$step_result".into(), ExactJson::Object(inner));
                                return Ok(ExactJson::Object(wrap));
                            }
                        }
                    }
                    return Err(ScenarioRefusal::new(
                        "invalid-step-ref",
                        section,
                        "\"$step\" must be \"<step_id>\", \"<step_id>#/pointer\", or [\"<step_id>\", \"/pointer\"].",
                        None,
                        step,
                    ));
                }

                let macro_key = if obj.contains_key("$use") {
                    Some("$use")
                } else if obj.contains_key("$from") {
                    Some("$from")
                } else if obj
                    .get("$seed")
                    .and_then(ExactJson::as_str)
                    .is_some_and(|s| self.raw_seeds.contains_key(s))
                {
                    Some("$seed")
                } else if obj
                    .get("$ref")
                    .and_then(ExactJson::as_str)
                    .is_some_and(|s| {
                        self.raw_seeds.contains_key(s)
                            || s.starts_with("$seed.")
                            || s.starts_with("step:")
                    })
                {
                    Some("$ref")
                } else {
                    None
                };

                if let Some(mkey) = macro_key {
                    let extra_keys: Vec<String> = obj
                        .js_ordered_entries()
                        .into_iter()
                        .map(|(k, _)| k)
                        .filter(|&k| k != mkey && k != "patch" && k != "set")
                        .map(|k| format!("\"{k}\""))
                        .collect();
                    if !extra_keys.is_empty() {
                        return Err(ScenarioRefusal::new(
                            "invalid-seed",
                            section,
                            format!(
                                "\"{mkey}\" allows only optional \"patch\" and \"set\" sibling keys (found {}).",
                                extra_keys.join(", ")
                            ),
                            None,
                            step,
                        ));
                    }
                    let base_ref = obj.get(mkey).expect("macro key exists");
                    let mut current = self.resolve_base_ref(base_ref, chain, section, step)?;
                    if let Some(patch_raw) = obj.get("patch") {
                        let patch_sec = format!("{section}.patch");
                        let expanded_patch =
                            self.expand_value(patch_raw, &patch_sec, chain, step, step_id)?;
                        let in_seed = patch_sec.starts_with("seeds.");
                        collect_patch_null_warnings(
                            &current,
                            &expanded_patch,
                            self.path,
                            &patch_sec,
                            if in_seed { None } else { step_id },
                            if in_seed { None } else { step },
                            &mut self.warnings,
                        );
                        merge_patch_in_place(&mut current, &expanded_patch);
                    }
                    if let Some(set_raw) = obj.get("set") {
                        let set_sec = format!("{section}.set");
                        let expanded_set =
                            self.expand_value(set_raw, &set_sec, chain, step, step_id)?;
                        apply_pointer_set_in_place(&mut current, &expanded_set, &set_sec, step)?;
                    }
                    return Ok(current);
                }

                let mut out = ExactObj::new();
                for (k, v) in obj.js_ordered_entries() {
                    let expanded =
                        self.expand_value(v, &format!("{section}.{k}"), chain, step, step_id)?;
                    out.insert(k.to_string(), expanded);
                }
                Ok(ExactJson::Object(out))
            }
            _ => Ok(value.clone()),
        }
    }
}
