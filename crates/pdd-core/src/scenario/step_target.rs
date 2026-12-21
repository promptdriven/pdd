// Prompt: prompts/cli/scenario-compile.prompt.md

use super::checks::{PatchNullWarning, ScenarioRefusal};
use super::exact_json::{
    stringify_scenario_exact_json as stringify_exact_json, to_serde_value, ExactJson, ExactObj,
};
use serde_json::Value;

#[derive(Debug, Clone)]
pub(crate) struct ExactCompileOutput {
    pub doc: ExactJson,
    pub changed: bool,
    pub prompt_only_steps: Vec<String>,
    pub refusal: Option<ScenarioRefusal>,
    pub warnings: Vec<PatchNullWarning>,
}

impl ExactCompileOutput {
    pub(crate) fn unchanged(doc: ExactJson) -> Self {
        Self {
            doc,
            changed: false,
            prompt_only_steps: Vec::new(),
            refusal: None,
            warnings: Vec::new(),
        }
    }

    pub(crate) fn refusal(doc: ExactJson, refusal: ScenarioRefusal) -> Self {
        Self {
            doc,
            changed: false,
            prompt_only_steps: Vec::new(),
            refusal: Some(refusal),
            warnings: Vec::new(),
        }
    }

    pub(crate) fn normalized(doc: ExactJson, changed: bool) -> Self {
        Self {
            doc,
            changed,
            prompt_only_steps: Vec::new(),
            refusal: None,
            warnings: Vec::new(),
        }
    }

    pub(crate) fn compiled(
        doc: ExactJson,
        prompt_only_steps: Vec<String>,
        warnings: Vec<PatchNullWarning>,
    ) -> Self {
        Self {
            doc,
            changed: true,
            prompt_only_steps,
            refusal: None,
            warnings,
        }
    }
}

#[derive(Debug, Clone)]
pub struct CompileResult {
    doc: Value,
    changed: bool,
    prompt_only_steps: Vec<String>,
    refusal: Option<ScenarioRefusal>,
    warnings: Vec<PatchNullWarning>,
}

impl CompileResult {
    pub(crate) fn from_exact_output(out: ExactCompileOutput) -> Self {
        Self {
            doc: to_serde_value(&out.doc),
            changed: out.changed,
            prompt_only_steps: out.prompt_only_steps,
            refusal: out.refusal,
            warnings: out.warnings,
        }
    }

    pub fn doc(&self) -> &Value {
        &self.doc
    }

    pub fn changed(&self) -> bool {
        self.changed
    }

    pub fn prompt_only_steps(&self) -> &[String] {
        &self.prompt_only_steps
    }

    pub fn refusal(&self) -> Option<&ScenarioRefusal> {
        self.refusal.as_ref()
    }

    pub fn warnings(&self) -> &[PatchNullWarning] {
        &self.warnings
    }
}

#[derive(Debug, Clone)]
pub struct CompileTextResult {
    text: String,
    doc: Value,
    changed: bool,
    prompt_only_steps: Vec<String>,
    refusal: Option<ScenarioRefusal>,
    warnings: Vec<PatchNullWarning>,
}

impl CompileTextResult {
    pub(crate) fn unchanged(text: String, doc: Value, out: ExactCompileOutput) -> Self {
        Self {
            text,
            doc,
            changed: false,
            prompt_only_steps: out.prompt_only_steps,
            refusal: out.refusal,
            warnings: out.warnings,
        }
    }

    pub(crate) fn compiled(text: String, out: ExactCompileOutput) -> Self {
        Self {
            text,
            doc: to_serde_value(&out.doc),
            changed: true,
            prompt_only_steps: out.prompt_only_steps,
            refusal: None,
            warnings: out.warnings,
        }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn doc(&self) -> &Value {
        &self.doc
    }

    pub fn changed(&self) -> bool {
        self.changed
    }

    pub fn prompt_only_steps(&self) -> &[String] {
        &self.prompt_only_steps
    }

    pub fn refusal(&self) -> Option<&ScenarioRefusal> {
        self.refusal.as_ref()
    }

    pub fn warnings(&self) -> &[PatchNullWarning] {
        &self.warnings
    }
}

/// Validate and record an optional step-level `"target"` authoring field (`"prompt"` or `"both"`).
///
/// The field is stripped from the compiled wire v1 step; `"prompt"` steps are recorded in
/// `prompt_only_steps` so `--target code` can skip them cleanly.
pub(crate) fn parse_step_target(
    step: &ExactObj,
    step_id: &str,
    section: &str,
    step_num: Option<usize>,
    prompt_only_steps: &mut Vec<String>,
) -> Result<(), ScenarioRefusal> {
    if let Some(target_val) = step.get("target") {
        match target_val.as_str() {
            Some("prompt") => {
                prompt_only_steps.push(step_id.to_string());
            }
            Some("both") => {}
            _ => {
                return Err(ScenarioRefusal::new(
                    "invalid-document",
                    format!("{section}.target"),
                    format!(
                        "Step \"target\" must be \"prompt\" or \"both\", found {}.",
                        stringify_exact_json(target_val, None)
                    ),
                    Some(
                        "Use \"target\": \"prompt\" for a Prompt-Space-only step or omit \"target\" (default \"both\")."
                            .to_string(),
                    ),
                    step_num,
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::compile_scenario;
    use serde_json::json;

    #[test]
    fn inline_prompt_target_compiles_wire_clean_and_preserves_check_target() {
        let story = "# Orders\n\n## Acceptance criteria\n\n1. **create-order** Creates order.\n2. **apply-coupon** Applies coupon.\n";
        let doc = json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "s1",
                    "op": "place_order",
                    "target": "both",
                    "input": { "id": "ord-1" },
                    "checks": { "create-order": [{ "target": "result", "path": "/ok", "op": "=", "value": true }] }
                },
                {
                    "id": "s2-coupon",
                    "op": "apply_coupon",
                    "target": "prompt",
                    "input": { "code": "SAVE10" },
                    "checks": { "apply-coupon": [["result", "/discount", "=", 10]] }
                }
            ]
        });
        let res = compile_scenario(
            &doc,
            "tests/orders.json",
            Some("user_stories/orders.md"),
            Some(story),
        );
        assert!(res.changed());
        assert!(res.refusal().is_none(), "{:?}", res.refusal());
        assert_eq!(res.prompt_only_steps(), &["s2-coupon".to_string()]);
        let steps = res.doc()["steps"].as_array().unwrap();
        assert!(steps[0].get("target").is_none());
        assert!(steps[1].get("target").is_none());
        // Check objects retain their assertion-surface "target" field without collision.
        assert_eq!(steps[0]["checks"][0]["target"], "result");
        assert_eq!(steps[1]["checks"][0]["target"], "result");
    }

    #[test]
    fn rejects_unknown_step_level_target_with_invalid_document() {
        for bad_target in [
            json!("code-only"),
            json!(""),
            json!(123),
            json!(null),
            json!(true),
        ] {
            let doc = json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "place_order",
                    "target": bad_target,
                    "input": { "id": "ord-1" },
                    "checks": { "1": [["result", "/ok", "=", true]] }
                }]
            });
            let res = compile_scenario(&doc, "tests/orders.json", None, None);
            assert!(!res.changed(), "bad target {bad_target}");
            let refusal = res.refusal().expect("refusal expected");
            assert_eq!(
                refusal.code(),
                "invalid-document",
                "bad target {bad_target}"
            );
            assert!(
                refusal.message().contains("\"target\""),
                "message should name target: {}",
                refusal.message()
            );
        }
    }
}
