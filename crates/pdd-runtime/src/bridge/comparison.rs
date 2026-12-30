// Prompt: prompts/cli/runtime-seam.prompt.md

//! The interpreter run behind `pdd test --target both`: capture its `--json` summary and the
//! runner's internal Story results and measured checks lines from `stderr`.

use super::{forward_lines, run_check_command, write_err, CheckOptionsExt, CheckOutput};
use pdd_infra::redact::redact_secrets;
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, Read};
use std::path::Path;
use std::sync::Arc;

const STORY_RESULTS_PREFIX: &str = "pdd: internal Story results ";
/// The runner's measured interpreter checks, for `--target both`. Kept as raw text so
/// the comparator can parse integers above 2^53 exactly.
const MEASURED_CHECKS_PREFIX: &str = "pdd: internal measured checks ";

pub(super) fn capture_story_results<R: Read>(
    reader: R,
    capture: bool,
    capture_measured: bool,
) -> (Option<Vec<Value>>, Option<String>) {
    if !capture && !capture_measured {
        forward_lines(reader, io::stderr());
        return (None, None);
    }
    let mut results = None;
    let mut measured = None;
    for line in BufReader::new(reader).lines().map_while(Result::ok) {
        if let Some(value) = line.strip_prefix(STORY_RESULTS_PREFIX).filter(|_| capture) {
            results = serde_json::from_str(value).ok();
        } else if let Some(value) = line
            .strip_prefix(MEASURED_CHECKS_PREFIX)
            .filter(|_| capture_measured)
        {
            measured = Some(value.to_string());
        } else {
            write_err(&format!("{}\n", redact_secrets(&line, &[])));
        }
    }
    (results, measured)
}

/// What one interpreter run for `--target both` returns: its exit code, its `--json`
/// summary, and the runner's measured checks (raw JSON text, integers kept as digits).
pub(crate) struct ComparisonRun {
    pub exit: i32,
    pub summary: Option<String>,
    pub measured: Option<String>,
}

pub(crate) fn run_check_for_comparison(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> ComparisonRun {
    let output = CheckOutput::default();
    let measured = CheckOutput::default();
    let exit = run_check_command(
        cwd,
        words,
        ext,
        env,
        None,
        None,
        Some((output.clone(), Some(measured.clone()))),
    );
    let take = |slot: CheckOutput| {
        Arc::into_inner(slot)
            .and_then(|slot| slot.into_inner().ok())
            .flatten()
    };
    ComparisonRun {
        exit,
        summary: take(output),
        measured: take(measured),
    }
}
