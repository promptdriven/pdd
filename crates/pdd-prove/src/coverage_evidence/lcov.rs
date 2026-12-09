//! Strict, bounded LCOV trace-file parsing.
//!
//! The parser is offline and deterministic. It never panics on input: a bad
//! record becomes a diagnostic and the rest of the report keeps its evidence.
//! Unknown record types are ignored, as the LCOV format requires of consumers.
//!
//! Bounds: input bytes, `SF` records and text lines are capped by
//! [`LcovLimits`]. Hitting a cap sets [`CoverageReport::truncated`] and records
//! a diagnostic; the report then describes only the parsed prefix.

use super::{
    BranchHits, BranchKey, CoverageDiagnosticKind, CoverageReport, EvidenceProvenance,
    FileCoverage, FunctionRecord, LineHits, PathRejection, RejectedSource, ReportCounts,
    ReportState, SourceFileId, FORMAT_LCOV,
};
use pdd_infra::fs_safe::{read_bounded_utf8, DEFAULT_MAX_FILE_BYTES};
use std::collections::btree_map::Entry;
use std::collections::BTreeMap;
use std::path::Path;

/// Work limits for one report.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LcovLimits {
    /// Maximum bytes read from a report file (also bounds direct text input).
    pub max_bytes: usize,
    /// Maximum `SF` records accepted.
    pub max_records: usize,
    /// Maximum text lines inspected.
    pub max_text_lines: usize,
}

impl Default for LcovLimits {
    fn default() -> Self {
        Self {
            max_bytes: DEFAULT_MAX_FILE_BYTES,
            max_records: 10_000,
            max_text_lines: 500_000,
        }
    }
}

/// Inputs for [`parse_lcov`] and [`parse_lcov_file`].
#[derive(Debug, Clone)]
pub struct LcovParseOptions<'a> {
    /// Repository root used to make report paths relative.
    pub repo_root: &'a Path,
    /// Provenance carried on the resulting report.
    pub provenance: EvidenceProvenance,
    pub limits: LcovLimits,
}

impl<'a> LcovParseOptions<'a> {
    pub fn new(repo_root: &'a Path, provenance: EvidenceProvenance) -> Self {
        Self {
            repo_root,
            provenance,
            limits: LcovLimits::default(),
        }
    }

    pub fn with_limits(mut self, limits: LcovLimits) -> Self {
        self.limits = limits;
        self
    }
}

/// Parse LCOV text. Never fails: unusable input yields a report whose
/// [`ReportState`] says why.
pub fn parse_lcov(text: &str, options: LcovParseOptions<'_>) -> CoverageReport {
    let mut report = CoverageReport::new(options.provenance.clone(), FORMAT_LCOV);
    let limits = options.limits;
    let bounded = bounded_prefix(text, limits.max_bytes);
    let mut truncated = bounded.len() < text.len();
    if truncated {
        report.push_diagnostic(
            CoverageDiagnosticKind::Truncated,
            None,
            None,
            format!(
                "input is {} bytes; only the first {} bytes were parsed",
                text.len(),
                bounded.len()
            ),
        );
    }

    let mut builder: Option<RecordBuilder> = None;
    let mut text_line = 0usize;
    for raw in bounded.split('\n') {
        text_line += 1;
        if text_line > limits.max_text_lines {
            truncated = true;
            report.push_diagnostic(
                CoverageDiagnosticKind::Truncated,
                None,
                None,
                format!("stopped at the {}-line limit", limits.max_text_lines),
            );
            break;
        }
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        if line.is_empty() {
            continue;
        }
        if line.trim_end() == "end_of_record" {
            match builder.take() {
                Some(open) => finish_record(open, &mut report, true),
                None => report.push_diagnostic(
                    CoverageDiagnosticKind::RecordOutsideSource,
                    None,
                    Some(text_line_number(text_line)),
                    "end_of_record without an open SF record",
                ),
            }
            continue;
        }
        let Some((key, value)) = line.split_once(':') else {
            report.push_diagnostic(
                CoverageDiagnosticKind::MalformedRecord,
                None,
                Some(text_line_number(text_line)),
                format!("expected KEY:VALUE, got {line:?}"),
            );
            continue;
        };
        match key {
            "TN" => {
                if report.provenance.test_name.is_none() && !value.is_empty() {
                    report.provenance.test_name = Some(value.to_string());
                }
            }
            // LCOV 2.x version marker: recognized and intentionally ignored.
            "VER" => {}
            "SF" => {
                if let Some(open) = builder.take() {
                    finish_record(open, &mut report, false);
                }
                if report.records_seen >= limits.max_records {
                    truncated = true;
                    report.push_diagnostic(
                        CoverageDiagnosticKind::Truncated,
                        None,
                        Some(text_line_number(text_line)),
                        format!("stopped at the {}-record limit", limits.max_records),
                    );
                    break;
                }
                builder = Some(RecordBuilder::new(
                    text_line_number(text_line),
                    value,
                    options.repo_root,
                    &mut report,
                ));
            }
            _ => match builder.as_mut() {
                Some(open) => open.handle(key, value, text_line_number(text_line), &mut report),
                None => report.push_diagnostic(
                    CoverageDiagnosticKind::RecordOutsideSource,
                    None,
                    Some(text_line_number(text_line)),
                    format!("{key} record before any SF record"),
                ),
            },
        }
    }

    // A record cut by a limit is not a complete record: discard it rather than
    // presenting a prefix as if it had ended normally.
    if !truncated {
        if let Some(open) = builder.take() {
            finish_record(open, &mut report, false);
        }
    }
    report.truncated = truncated;

    if report.records_seen == 0 {
        report.state = ReportState::Invalid {
            reason: "no coverage records".to_string(),
        };
        report.push_diagnostic(
            CoverageDiagnosticKind::EmptyReport,
            None,
            None,
            "report contains no SF/end_of_record records",
        );
    } else if report.records_parsed == 0 {
        report.state = ReportState::Invalid {
            reason: "no record with a usable source path".to_string(),
        };
    }
    report
}

/// Read and parse one LCOV file. A read error is explicit unavailable evidence,
/// never an empty "all uncovered" report.
pub fn parse_lcov_file(path: &Path, options: LcovParseOptions<'_>) -> CoverageReport {
    match read_bounded_utf8(path, options.limits.max_bytes, true) {
        Ok(text) => parse_lcov(&text, options),
        Err(error) => CoverageReport::unavailable(options.provenance, error),
    }
}

fn text_line_number(line: usize) -> u32 {
    u32::try_from(line).unwrap_or(u32::MAX)
}

/// Longest prefix of at most `max_bytes` ending at a line boundary and a char
/// boundary.
fn bounded_prefix(text: &str, max_bytes: usize) -> &str {
    if text.len() <= max_bytes {
        return text;
    }
    let mut end = max_bytes.min(text.len());
    while end > 0 && !text.is_char_boundary(end) {
        end -= 1;
    }
    match text[..end].rfind('\n') {
        Some(index) => &text[..=index],
        None => "",
    }
}

enum SourceIdentity {
    Resolved(SourceFileId),
    Rejected {
        raw: String,
        rejection: PathRejection,
    },
}

struct RecordBuilder {
    text_line: u32,
    source: Option<SourceIdentity>,
    lines: BTreeMap<u32, u64>,
    functions: BTreeMap<String, FunctionRecord>,
    branches: BTreeMap<BranchKey, BranchHits>,
    counts: ReportCounts,
}

impl RecordBuilder {
    fn new(
        text_line: u32,
        raw_source: &str,
        repo_root: &Path,
        report: &mut CoverageReport,
    ) -> Self {
        let source = match SourceFileId::normalize(raw_source, repo_root) {
            Ok(file) => SourceIdentity::Resolved(file),
            Err(rejection) => {
                report.push_diagnostic(
                    rejection_kind(&rejection),
                    None,
                    Some(text_line),
                    format!("{raw_source:?}: {rejection}"),
                );
                SourceIdentity::Rejected {
                    raw: raw_source.to_string(),
                    rejection,
                }
            }
        };
        Self {
            text_line,
            source: Some(source),
            lines: BTreeMap::new(),
            functions: BTreeMap::new(),
            branches: BTreeMap::new(),
            counts: ReportCounts::default(),
        }
    }

    fn handle(&mut self, key: &str, value: &str, text_line: u32, report: &mut CoverageReport) {
        match key {
            "DA" => self.handle_da(value, text_line, report),
            "FN" => self.handle_fn(value, text_line, report),
            "FNDA" => self.handle_fnda(value, text_line, report),
            "BRDA" => self.handle_brda(value, text_line, report),
            "LF" => self.counts.lines_found = parse_count(value, key, text_line, report),
            "LH" => self.counts.lines_hit = parse_count(value, key, text_line, report),
            "FNF" => self.counts.functions_found = parse_count(value, key, text_line, report),
            "FNH" => self.counts.functions_hit = parse_count(value, key, text_line, report),
            "BRF" => self.counts.branches_found = parse_count(value, key, text_line, report),
            "BRH" => self.counts.branches_hit = parse_count(value, key, text_line, report),
            _ => report.push_diagnostic(
                CoverageDiagnosticKind::UnknownRecord,
                self.resolved_source(),
                Some(text_line),
                format!("ignored unknown {key} record"),
            ),
        }
    }

    fn resolved_source(&self) -> Option<SourceFileId> {
        match &self.source {
            Some(SourceIdentity::Resolved(file)) => Some(file.clone()),
            _ => None,
        }
    }

    fn handle_da(&mut self, value: &str, text_line: u32, report: &mut CoverageReport) {
        let fields: Vec<&str> = value.split(',').collect();
        if fields.len() < 2 || fields.len() > 3 {
            report.push_diagnostic(
                CoverageDiagnosticKind::MalformedRecord,
                self.resolved_source(),
                Some(text_line),
                format!("DA expects line,hits[,checksum], got {value:?}"),
            );
            return;
        }
        let Some(line) = parse_line_number(fields[0], "DA", text_line, report) else {
            return;
        };
        let Some(hits) = parse_u64(fields[1], "DA hit count", text_line, report) else {
            return;
        };
        match self.lines.entry(line) {
            Entry::Vacant(slot) => {
                slot.insert(hits);
            }
            Entry::Occupied(mut slot) => {
                let value = slot.get_mut();
                *value = value.saturating_add(hits);
                report.push_diagnostic(
                    CoverageDiagnosticKind::DuplicateLineRecord,
                    self.resolved_source(),
                    Some(text_line),
                    format!("duplicate DA record for line {line}; hit counts summed"),
                );
            }
        }
    }

    fn handle_fn(&mut self, value: &str, text_line: u32, report: &mut CoverageReport) {
        let Some((line_text, name)) = value.split_once(',') else {
            report.push_diagnostic(
                CoverageDiagnosticKind::MalformedRecord,
                self.resolved_source(),
                Some(text_line),
                format!("FN expects line,name, got {value:?}"),
            );
            return;
        };
        let Some(start_line) = parse_line_number(line_text, "FN", text_line, report) else {
            return;
        };
        if name.is_empty() {
            report.push_diagnostic(
                CoverageDiagnosticKind::MalformedRecord,
                self.resolved_source(),
                Some(text_line),
                "FN has an empty function name",
            );
            return;
        }
        let source = self.resolved_source();
        match self.functions.get_mut(name) {
            Some(existing) => {
                if existing.start_line == 0 {
                    existing.start_line = start_line;
                } else if existing.start_line != start_line {
                    report.push_diagnostic(
                        CoverageDiagnosticKind::DuplicateFunctionRecord,
                        source,
                        Some(text_line),
                        format!(
                            "function {name:?} declared at lines {} and {start_line}; keeping the first",
                            existing.start_line
                        ),
                    );
                }
            }
            None => {
                self.functions.insert(
                    name.to_string(),
                    FunctionRecord {
                        name: name.to_string(),
                        start_line,
                        hits: 0,
                    },
                );
            }
        }
    }

    fn handle_fnda(&mut self, value: &str, text_line: u32, report: &mut CoverageReport) {
        let Some((hits_text, name)) = value.split_once(',') else {
            report.push_diagnostic(
                CoverageDiagnosticKind::MalformedRecord,
                self.resolved_source(),
                Some(text_line),
                format!("FNDA expects count,name, got {value:?}"),
            );
            return;
        };
        let Some(hits) = parse_u64(hits_text, "FNDA hit count", text_line, report) else {
            return;
        };
        let entry = self
            .functions
            .entry(name.to_string())
            .or_insert_with(|| FunctionRecord {
                name: name.to_string(),
                start_line: 0,
                hits: 0,
            });
        entry.hits = entry.hits.saturating_add(hits);
    }

    fn handle_brda(&mut self, value: &str, text_line: u32, report: &mut CoverageReport) {
        let fields: Vec<&str> = value.split(',').collect();
        if fields.len() != 4 {
            report.push_diagnostic(
                CoverageDiagnosticKind::MalformedRecord,
                self.resolved_source(),
                Some(text_line),
                format!("BRDA expects line,block,branch,taken, got {value:?}"),
            );
            return;
        }
        let Some(line) = parse_line_number(fields[0], "BRDA", text_line, report) else {
            return;
        };
        let Some(block) = parse_u32(fields[1], "BRDA block", text_line, report) else {
            return;
        };
        let Some(branch) = parse_u32(fields[2], "BRDA branch", text_line, report) else {
            return;
        };
        let taken = if fields[3] == "-" {
            None
        } else {
            match parse_u64(fields[3], "BRDA taken count", text_line, report) {
                Some(taken) => Some(taken),
                None => return,
            }
        };
        let key = BranchKey {
            line,
            block,
            branch,
        };
        match self.branches.entry(key.clone()) {
            Entry::Vacant(slot) => {
                slot.insert(BranchHits { taken });
            }
            Entry::Occupied(mut slot) => {
                let existing = slot.get_mut();
                existing.taken = match (existing.taken, taken) {
                    (Some(a), Some(b)) => Some(a.saturating_add(b)),
                    (None, other) | (other, None) => other,
                };
                report.push_diagnostic(
                    CoverageDiagnosticKind::DuplicateLineRecord,
                    self.resolved_source(),
                    Some(text_line),
                    format!(
                        "duplicate BRDA record for line {line} block {block} branch {branch}; taken counts merged"
                    ),
                );
            }
        }
    }
}

fn rejection_kind(rejection: &PathRejection) -> CoverageDiagnosticKind {
    match rejection {
        PathRejection::OutsideRepo { .. } => CoverageDiagnosticKind::OutOfRepoSource,
        PathRejection::Empty | PathRejection::Invalid { .. } => {
            CoverageDiagnosticKind::InvalidSourcePath
        }
    }
}

fn finish_record(mut builder: RecordBuilder, report: &mut CoverageReport, had_end: bool) {
    report.records_seen += 1;
    if !had_end {
        report.push_diagnostic(
            CoverageDiagnosticKind::MissingEndOfRecord,
            builder.resolved_source(),
            Some(builder.text_line),
            "SF record ended without end_of_record",
        );
    }
    let source = match builder.source.take() {
        Some(SourceIdentity::Resolved(file)) => file,
        Some(SourceIdentity::Rejected { raw, rejection }) => {
            report
                .rejected_sources
                .push(RejectedSource { raw, rejection });
            return;
        }
        None => {
            report.push_diagnostic(
                CoverageDiagnosticKind::MalformedRecord,
                None,
                Some(builder.text_line),
                "record has no source identity",
            );
            return;
        }
    };
    report.records_parsed += 1;

    // Drop functions that were only ever named by FNDA.
    let mut dropped_functions = Vec::new();
    builder.functions.retain(|name, function| {
        if function.start_line == 0 {
            dropped_functions.push(name.clone());
            false
        } else {
            true
        }
    });
    for name in dropped_functions {
        report.push_diagnostic(
            CoverageDiagnosticKind::MalformedRecord,
            Some(source.clone()),
            Some(builder.text_line),
            format!("FNDA for {name:?} has no matching FN record; dropped"),
        );
    }

    // Cross-check the counts the report claims against what it recorded.
    let actual_lines_found = builder.lines.len() as u32;
    let actual_lines_hit = builder.lines.values().filter(|hits| **hits > 0).count() as u32;
    let actual_functions_found = builder.functions.len() as u32;
    let actual_functions_hit = builder
        .functions
        .values()
        .filter(|function| function.hits > 0)
        .count() as u32;
    let actual_branches_found = builder.branches.len() as u32;
    let actual_branches_hit = builder
        .branches
        .values()
        .filter(|branch| branch.is_hit())
        .count() as u32;
    for (label, claimed, actual) in [
        ("LF", builder.counts.lines_found, actual_lines_found),
        ("LH", builder.counts.lines_hit, actual_lines_hit),
        (
            "FNF",
            builder.counts.functions_found,
            actual_functions_found,
        ),
        ("FNH", builder.counts.functions_hit, actual_functions_hit),
        ("BRF", builder.counts.branches_found, actual_branches_found),
        ("BRH", builder.counts.branches_hit, actual_branches_hit),
    ] {
        if let Some(claimed) = claimed {
            if claimed != actual {
                report.push_diagnostic(
                    CoverageDiagnosticKind::SummaryMismatch,
                    Some(source.clone()),
                    Some(builder.text_line),
                    format!(
                        "{label} claims {claimed} but the records describe {actual} for {source}"
                    ),
                );
            }
        }
    }

    let mut pending: Vec<(CoverageDiagnosticKind, Option<u32>, String)> = Vec::new();
    {
        let entry = report
            .files
            .entry(source.clone())
            .or_insert_with(|| FileCoverage::new(source.clone()));
        if entry.record_count > 0 {
            pending.push((
                CoverageDiagnosticKind::DuplicateSourceRecord,
                None,
                format!("multiple SF records for {source} in one report; records merged"),
            ));
        }
        entry.record_count += 1;
        for (line, hits) in builder.lines {
            match entry.lines.entry(line) {
                Entry::Vacant(slot) => {
                    slot.insert(LineHits { hits });
                }
                Entry::Occupied(mut slot) => {
                    let value = slot.get_mut();
                    value.hits = value.hits.saturating_add(hits);
                    pending.push((
                        CoverageDiagnosticKind::DuplicateLineRecord,
                        Some(line),
                        format!(
                            "duplicate DA record for line {line} across SF records; hits summed"
                        ),
                    ));
                }
            }
        }
        for function in builder.functions.into_values() {
            match entry
                .functions
                .iter_mut()
                .find(|existing| existing.name == function.name)
            {
                Some(existing) => {
                    existing.hits = existing.hits.saturating_add(function.hits);
                    if existing.start_line != function.start_line {
                        pending.push((
                            CoverageDiagnosticKind::DuplicateFunctionRecord,
                            Some(function.start_line),
                            format!(
                                "function {:?} at lines {} and {}; keeping the first",
                                function.name, existing.start_line, function.start_line
                            ),
                        ));
                    }
                }
                None => entry.functions.push(function),
            }
        }
        entry.functions.sort_by(|a, b| {
            a.start_line
                .cmp(&b.start_line)
                .then_with(|| a.name.cmp(&b.name))
        });
        for (key, hits) in builder.branches {
            match entry.branches.entry(key.clone()) {
                Entry::Vacant(slot) => {
                    slot.insert(hits);
                }
                Entry::Occupied(mut slot) => {
                    let existing = slot.get_mut();
                    existing.taken = match (existing.taken, hits.taken) {
                        (Some(a), Some(b)) => Some(a.saturating_add(b)),
                        (None, other) | (other, None) => other,
                    };
                    pending.push((
                        CoverageDiagnosticKind::DuplicateLineRecord,
                        Some(key.line),
                        format!(
                            "duplicate BRDA record for line {} block {} branch {}; taken counts merged",
                            key.line, key.block, key.branch
                        ),
                    ));
                }
            }
        }
        if entry.record_count == 1 {
            entry.claimed = Some(builder.counts);
        } else {
            entry.claimed = None;
        }
    }
    for (kind, line, detail) in pending {
        report.push_diagnostic(kind, Some(source.clone()), line, detail);
    }
}

fn parse_line_number(
    value: &str,
    record: &str,
    text_line: u32,
    report: &mut CoverageReport,
) -> Option<u32> {
    let line = parse_u32(value, &format!("{record} line"), text_line, report)?;
    if line == 0 {
        report.push_diagnostic(
            CoverageDiagnosticKind::InvalidLineNumber,
            None,
            Some(text_line),
            format!("{record} line number must be positive, got 0"),
        );
        return None;
    }
    Some(line)
}

fn parse_count(
    value: &str,
    record: &str,
    text_line: u32,
    report: &mut CoverageReport,
) -> Option<u32> {
    parse_u32(value, &format!("{record} count"), text_line, report)
}

fn parse_u32(value: &str, label: &str, text_line: u32, report: &mut CoverageReport) -> Option<u32> {
    match value.parse::<u32>() {
        Ok(number) => Some(number),
        Err(_) => {
            report.push_diagnostic(
                CoverageDiagnosticKind::InvalidNumber,
                None,
                Some(text_line),
                format!("{label} is not a non-negative 32-bit integer: {value:?}"),
            );
            None
        }
    }
}

fn parse_u64(value: &str, label: &str, text_line: u32, report: &mut CoverageReport) -> Option<u64> {
    match value.parse::<u64>() {
        Ok(number) => Some(number),
        Err(_) => {
            report.push_diagnostic(
                CoverageDiagnosticKind::InvalidNumber,
                None,
                Some(text_line),
                format!("{label} is not a non-negative 64-bit integer: {value:?}"),
            );
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coverage_evidence::SuiteKind;

    fn options() -> LcovParseOptions<'static> {
        LcovParseOptions::new(
            Path::new("/workspace/repo"),
            EvidenceProvenance::new("unit", SuiteKind::Ordinary),
        )
    }

    fn parse(text: &str) -> CoverageReport {
        parse_lcov(text, options())
    }

    fn file<'a>(report: &'a CoverageReport, path: &str) -> &'a FileCoverage {
        report
            .files
            .get(&SourceFileId::new(path).expect("fixture path"))
            .expect("file in report")
    }

    #[test]
    fn parses_a_minimal_record() {
        let report = parse(
            "TN:unit\nSF:src/a.rs\nFN:3,helper\nFNDA:2,helper\nDA:3,2\nDA:4,0\nLF:2\nLH:1\nend_of_record\n",
        );
        assert_eq!(report.state, ReportState::Available);
        assert_eq!(report.records_seen, 1);
        assert_eq!(report.records_parsed, 1);
        assert_eq!(report.provenance.test_name.as_deref(), Some("unit"));
        let entry = file(&report, "src/a.rs");
        assert_eq!(entry.lines.get(&3).map(|hits| hits.hits), Some(2));
        assert_eq!(entry.lines.get(&4).map(|hits| hits.hits), Some(0));
        assert_eq!(entry.functions.len(), 1);
        assert_eq!(entry.claimed.as_ref().unwrap().lines_found, Some(2));
    }

    #[test]
    fn zero_hit_line_is_executable_not_absent() {
        let report = parse("SF:src/a.rs\nDA:7,0\nend_of_record\n");
        let entry = file(&report, "src/a.rs");
        assert!(entry.lines.contains_key(&7));
        assert!(!entry.lines.get(&7).unwrap().is_covered());
        assert!(!entry.lines.contains_key(&8));
    }

    #[test]
    fn duplicate_da_records_merge_hits_with_a_diagnostic() {
        let report = parse("SF:src/a.rs\nDA:7,2\nDA:7,3\nend_of_record\n");
        assert_eq!(file(&report, "src/a.rs").lines.get(&7).unwrap().hits, 5);
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::DuplicateLineRecord));
    }

    #[test]
    fn duplicate_sf_records_merge_and_clear_claimed_counts() {
        let report = parse(
            "SF:src/a.rs\nDA:1,1\nLF:1\nLH:1\nend_of_record\nSF:src/a.rs\nDA:2,1\nLF:1\nLH:1\nend_of_record\n",
        );
        let entry = file(&report, "src/a.rs");
        assert_eq!(entry.record_count, 2);
        assert_eq!(entry.lines.len(), 2);
        assert_eq!(entry.claimed, None);
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::DuplicateSourceRecord));
    }

    #[test]
    fn claimed_counts_mismatch_is_reported() {
        let report = parse("SF:src/a.rs\nDA:1,1\nLF:9\nLH:9\nend_of_record\n");
        assert!(report.is_mismatched());
        let mismatches: Vec<&str> = report
            .diagnostics
            .iter()
            .filter(|d| d.kind == CoverageDiagnosticKind::SummaryMismatch)
            .map(|d| d.detail.as_str())
            .collect();
        assert_eq!(mismatches.len(), 2, "{mismatches:?}");
    }

    #[test]
    fn invalid_da_values_are_diagnosed_without_losing_other_lines() {
        let report = parse(
            "SF:src/a.rs\nDA:0,1\nDA:-1,1\nDA:abc,1\nDA:5\nDA:9,1,checksum\nDA:10,2,checksum\nend_of_record\n",
        );
        let entry = file(&report, "src/a.rs");
        assert_eq!(entry.lines.len(), 2);
        assert!(entry.lines.contains_key(&9));
        assert!(entry.lines.contains_key(&10));
        let kinds: Vec<CoverageDiagnosticKind> =
            report.diagnostics.iter().map(|d| d.kind).collect();
        assert!(kinds.contains(&CoverageDiagnosticKind::InvalidLineNumber));
        assert!(kinds.contains(&CoverageDiagnosticKind::InvalidNumber));
        assert!(kinds.contains(&CoverageDiagnosticKind::MalformedRecord));
    }

    #[test]
    fn missing_end_of_record_keeps_data_and_warns() {
        let report = parse("SF:src/a.rs\nDA:1,1\n");
        assert!(file(&report, "src/a.rs").lines.contains_key(&1));
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::MissingEndOfRecord));
    }

    #[test]
    fn a_new_sf_terminates_the_previous_record() {
        let report = parse("SF:src/a.rs\nDA:1,1\nSF:src/b.rs\nDA:2,1\nend_of_record\n");
        assert_eq!(report.records_seen, 2);
        assert!(file(&report, "src/a.rs").lines.contains_key(&1));
        assert!(file(&report, "src/b.rs").lines.contains_key(&2));
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::MissingEndOfRecord));
    }

    #[test]
    fn unknown_records_are_ignored_but_reported() {
        let report = parse("SF:src/a.rs\nDA:1,1\nXYZ:1,2,3\nend_of_record\n");
        assert_eq!(file(&report, "src/a.rs").lines.len(), 1);
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::UnknownRecord));
    }

    #[test]
    fn record_before_sf_is_rejected() {
        let report = parse("DA:1,1\nSF:src/a.rs\nDA:2,1\nend_of_record\n");
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::RecordOutsideSource));
        assert_eq!(file(&report, "src/a.rs").lines.len(), 1);
    }

    #[test]
    fn path_aliases_collapse_to_one_identity() {
        let report = parse(
            "SF:./src/a.rs\nDA:1,1\nend_of_record\nSF:src\\a.rs\nDA:2,1\nend_of_record\nSF:/workspace/repo/src/a.rs\nDA:3,1\nend_of_record\n",
        );
        assert_eq!(report.files.len(), 1);
        let entry = file(&report, "src/a.rs");
        assert_eq!(entry.record_count, 3);
        assert_eq!(entry.lines.len(), 3);
    }

    #[test]
    fn out_of_repo_paths_are_explicitly_rejected() {
        let report = parse(
            "SF:/elsewhere/src/a.rs\nDA:1,1\nend_of_record\nSF:../src/b.rs\nDA:2,1\nend_of_record\n",
        );
        assert!(report.files.is_empty());
        assert_eq!(report.rejected_sources.len(), 2);
        assert_eq!(
            report.state,
            ReportState::Invalid {
                reason: "no record with a usable source path".to_string()
            }
        );
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::OutOfRepoSource));
    }

    #[test]
    fn crlf_and_blank_lines_are_handled() {
        let report = parse("SF:src/a.rs\r\n\r\nDA:1,1\r\nend_of_record\r\n");
        assert_eq!(file(&report, "src/a.rs").lines.len(), 1);
    }

    #[test]
    fn empty_report_is_invalid() {
        let report = parse("");
        assert!(matches!(report.state, ReportState::Invalid { .. }));
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::EmptyReport));
    }

    #[test]
    fn branch_records_keep_not_evaluated_distinct() {
        let report =
            parse("SF:src/a.rs\nDA:1,1\nBRDA:1,0,0,1\nBRDA:1,0,1,-\nBRF:2\nBRH:1\nend_of_record\n");
        let entry = file(&report, "src/a.rs");
        assert_eq!(entry.branches.len(), 2);
        let values: Vec<Option<u64>> = entry.branches.values().map(|hit| hit.taken).collect();
        assert_eq!(values, vec![Some(1), None]);
        assert!(!report.is_mismatched());
    }

    #[test]
    fn duplicate_branch_records_merge_taken_counts() {
        let report =
            parse("SF:src/a.rs\nDA:1,1\nBRDA:1,0,0,1\nBRDA:1,0,0,2\nBRF:1\nBRH:1\nend_of_record\n");
        let entry = file(&report, "src/a.rs");
        assert_eq!(entry.branches.len(), 1);
        assert_eq!(entry.branches.values().next().unwrap().taken, Some(3));
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::DuplicateLineRecord));
        assert!(!report.is_mismatched());
    }

    #[test]
    fn branch_summary_mismatch_is_detected() {
        let report = parse("SF:src/a.rs\nDA:1,1\nBRDA:1,0,0,1\nBRF:2\nBRH:2\nend_of_record\n");
        assert!(report.is_mismatched());
    }

    #[test]
    fn function_records_are_kept_sorted() {
        let report = parse(
            "SF:src/a.rs\nFN:9,zeta\nFN:2,alpha\nFNDA:3,zeta\nFNDA:1,alpha\nFNF:2\nFNH:2\nend_of_record\n",
        );
        let names: Vec<&str> = file(&report, "src/a.rs")
            .functions
            .iter()
            .map(|f| f.name.as_str())
            .collect();
        assert_eq!(names, vec!["alpha", "zeta"]);
        assert!(!report.is_mismatched());
    }

    #[test]
    fn fnda_without_fn_is_dropped() {
        let report = parse("SF:src/a.rs\nFNDA:1,orphan\nend_of_record\n");
        assert!(file(&report, "src/a.rs").functions.is_empty());
        assert!(report.diagnostics.iter().any(|d| {
            d.kind == CoverageDiagnosticKind::MalformedRecord && d.detail.contains("orphan")
        }));
    }

    #[test]
    fn record_limit_truncates_deterministically() {
        let mut text = String::new();
        for index in 0..5 {
            text.push_str(&format!("SF:src/f{index}.rs\nDA:1,1\nend_of_record\n"));
        }
        let limits = LcovLimits {
            max_records: 2,
            ..LcovLimits::default()
        };
        let report = parse_lcov(&text, options().with_limits(limits));
        assert!(report.truncated);
        assert_eq!(report.records_seen, 2);
        assert_eq!(report.files.len(), 2);
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::Truncated));
    }

    #[test]
    fn text_line_limit_truncates_and_discards_the_open_record() {
        let limits = LcovLimits {
            max_text_lines: 2,
            ..LcovLimits::default()
        };
        let report = parse_lcov(
            "SF:src/a.rs\nDA:1,1\nDA:2,1\nend_of_record\n",
            options().with_limits(limits),
        );
        assert!(report.truncated);
        assert!(report.files.is_empty());
        assert_eq!(report.records_seen, 0);
    }

    #[test]
    fn byte_limit_parses_only_complete_lines() {
        let text = "SF:src/a.rs\nDA:1,1\nend_of_record\n";
        let limits = LcovLimits {
            max_bytes: 20,
            ..LcovLimits::default()
        };
        let report = parse_lcov(text, options().with_limits(limits));
        assert!(report.truncated);
        // The prefix ends after "DA:1,1\n"; the open record is discarded.
        assert!(report.files.is_empty());
    }

    #[test]
    fn large_report_is_bounded_and_deterministic() {
        let mut text = String::from("SF:src/big.rs\n");
        for line in 1..=20_000u32 {
            text.push_str(&format!("DA:{line},{}\n", line % 3));
        }
        text.push_str("end_of_record\n");
        let first = parse(&text);
        let second = parse(&text);
        assert_eq!(first, second);
        let entry = file(&first, "src/big.rs");
        assert_eq!(entry.lines.len(), 20_000);
        assert_eq!(entry.lines.get(&3).unwrap().hits, 0);
        assert_eq!(entry.lines.get(&4).unwrap().hits, 1);
    }

    #[test]
    fn read_failure_is_unavailable_evidence() {
        let report = parse_lcov_file(Path::new("/definitely/not/here/coverage.info"), options());
        assert!(matches!(report.state, ReportState::Unavailable { .. }));
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::ReadFailed));
    }

    #[test]
    fn non_utf8_report_is_unavailable_evidence() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("coverage.info");
        std::fs::write(&path, [0x53u8, 0x46, 0x3a, 0xff, 0xfe, 0x0a]).unwrap();
        let report = parse_lcov_file(&path, options());
        assert!(matches!(report.state, ReportState::Unavailable { .. }));
        assert!(report
            .diagnostics
            .iter()
            .any(|d| d.kind == CoverageDiagnosticKind::ReadFailed));
    }

    #[test]
    fn provenance_is_preserved() {
        let provenance = EvidenceProvenance::new("formal-billing", SuiteKind::Formal)
            .with_report_path("target/formal.info");
        let report = parse_lcov(
            "SF:src/a.rs\nDA:1,1\nend_of_record\n",
            LcovParseOptions::new(Path::new("/workspace/repo"), provenance.clone()),
        );
        assert_eq!(report.provenance, provenance);
    }

    #[test]
    fn diagnostics_are_capped() {
        let mut text = String::from("SF:src/a.rs\n");
        for _ in 0..(super::super::MAX_DIAGNOSTICS + 20) {
            text.push_str("XYZ:1\n");
        }
        text.push_str("end_of_record\n");
        let report = parse(&text);
        assert_eq!(report.diagnostics.len(), super::super::MAX_DIAGNOSTICS);
        assert!(report.diagnostics_truncated);
    }
}
