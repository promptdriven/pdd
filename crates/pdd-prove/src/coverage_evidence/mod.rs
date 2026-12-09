//! Bounded, deterministic coverage evidence for changed lines.
//!
//! Reports are normalized into repository-relative source identities, and each
//! report keeps its own provenance: an ordinary test suite, a formal suite, or
//! a vector suite. Provenance is never merged away.
//!
//! LCOV line records list executable lines only. A line that is absent from a
//! report is therefore [`LineEvidenceClass::NotListed`] (unknown), never
//! [`LineEvidenceClass::UncoveredExecutable`]. Non-executable lines and
//! executable-but-missing lines can be told apart only when the caller
//! supplies an explicit executable-line map.
//!
//! Coverage is evidence of execution, not semantic correctness, and line-only
//! data never yields a branch-coverage claim.

use pdd_infra::path::{is_canonical_repo_path, normalize_posix_path};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::Deref;
use std::path::Path;

pub mod lcov;

pub use lcov::{parse_lcov, parse_lcov_file, LcovLimits, LcovParseOptions};

/// Report format label for LCOV trace files.
pub const FORMAT_LCOV: &str = "lcov";

/// Upper bound on retained diagnostics per report. Further diagnostics set
/// [`CoverageReport::diagnostics_truncated`].
pub const MAX_DIAGNOSTICS: usize = 200;

// ---------------------------------------------------------------------------
// Source identity
// ---------------------------------------------------------------------------

/// A normalized, repository-relative POSIX source path.
///
/// Equality is the normalized identity: `./src/a.rs`, `src\a.rs`,
/// `src//a.rs`, `src/./a.rs` and an absolute path inside the repository all
/// collapse to `src/a.rs`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct SourceFileId(String);

/// Why a raw report path could not become a [`SourceFileId`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PathRejection {
    /// The path was empty or whitespace only.
    Empty,
    /// The path escapes the repository root (`../x`, or an absolute path
    /// outside it).
    OutsideRepo { normalized: String },
    /// The path is repository-relative but not a canonical file path.
    Invalid { normalized: String, reason: String },
}

impl fmt::Display for PathRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PathRejection::Empty => write!(f, "empty source path"),
            PathRejection::OutsideRepo { normalized } => {
                write!(f, "source path is outside the repository: {normalized}")
            }
            PathRejection::Invalid { normalized, reason } => {
                write!(f, "invalid source path {normalized:?}: {reason}")
            }
        }
    }
}

/// A raw path that was rejected while building evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RejectedSource {
    pub raw: String,
    pub rejection: PathRejection,
}

impl SourceFileId {
    /// Build an identity from an already-normalized repository-relative path.
    pub fn new(normalized: impl Into<String>) -> Option<Self> {
        let normalized = normalized.into();
        is_canonical_repo_path(&normalized).then_some(Self(normalized))
    }

    /// Normalize a path as written in a coverage report against `repo_root`.
    ///
    /// Backslashes become `/`, relative aliases are collapsed, and absolute
    /// paths are made relative when they fall inside `repo_root`. Paths that
    /// escape the root are rejected, never silently clamped. A leading
    /// `scheme:` other than a Windows drive letter is rejected as a URI.
    ///
    /// Normalization is lexical only: `.`/`..` segments and separators are
    /// collapsed, but symlinks are not resolved and the filesystem is not
    /// consulted. `repo_root` should be the repository root in the same form
    /// as the report paths: absolute `SF:` entries need an absolute root,
    /// while a relative root only matches relative paths.
    pub fn normalize(raw: &str, repo_root: &Path) -> Result<Self, PathRejection> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(PathRejection::Empty);
        }
        if has_uri_scheme(trimmed) {
            return Err(PathRejection::Invalid {
                normalized: trimmed.to_string(),
                reason: "URI schemes are not repository paths".to_string(),
            });
        }
        let mut path = trimmed.replace('\\', "/");
        let absolute = path.starts_with('/') || is_drive_path(&path);
        if absolute {
            let root = repo_root_posix(repo_root);
            match strip_repo_prefix(&path, &root) {
                Some(relative) => path = relative,
                None => {
                    return Err(PathRejection::OutsideRepo {
                        normalized: normalize_posix_path(&path),
                    })
                }
            }
        }
        let normalized = normalize_posix_path(&path);
        if normalized == ".." || normalized.starts_with("../") {
            return Err(PathRejection::OutsideRepo { normalized });
        }
        if !is_canonical_repo_path(&normalized) {
            return Err(PathRejection::Invalid {
                normalized,
                reason: "expected a relative file path without `.`/`..`/`.git` segments"
                    .to_string(),
            });
        }
        Ok(Self(normalized))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for SourceFileId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for SourceFileId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = String::deserialize(deserializer)?;
        Self::new(raw.clone()).ok_or_else(|| {
            serde::de::Error::custom(format!("not a canonical repository path: {raw:?}"))
        })
    }
}

fn is_drive_path(path: &str) -> bool {
    let bytes = path.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':'
}

/// True for a leading `scheme:` that is not a single-letter Windows drive.
fn has_uri_scheme(path: &str) -> bool {
    let mut candidate = path;
    while let Some(rest) = candidate.strip_prefix("./") {
        candidate = rest;
    }
    let Some(colon) = candidate.find(':') else {
        return false;
    };
    let scheme = &candidate[..colon];
    // One letter before ':' is a drive path, handled separately.
    if scheme.len() < 2 || !scheme.as_bytes()[0].is_ascii_alphabetic() {
        return false;
    }
    scheme
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'-' | b'.'))
}

fn repo_root_posix(root: &Path) -> String {
    let text = root.to_string_lossy().replace('\\', "/");
    let trimmed = text.trim_end_matches('/');
    if trimmed.is_empty() {
        "/".to_string()
    } else {
        trimmed.to_string()
    }
}

fn strip_repo_prefix(path: &str, root: &str) -> Option<String> {
    let path_trimmed = path.trim_end_matches('/');
    let root_trimmed = root.trim_end_matches('/');
    if path_trimmed == root_trimmed {
        return Some(String::new());
    }
    let prefix = format!("{root_trimmed}/");
    if let Some(rest) = path.strip_prefix(&prefix) {
        return Some(rest.to_string());
    }
    // Windows paths are case-insensitive for the drive and directories. Keep
    // the comparison exact everywhere else so a POSIX path is never folded.
    if cfg!(windows) {
        if path.len() >= prefix.len() {
            if let Some(head) = path.get(..prefix.len()) {
                if head.eq_ignore_ascii_case(&prefix) {
                    return path.get(prefix.len()..).map(str::to_string);
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Report model
// ---------------------------------------------------------------------------

/// What produced a report. Kept on every report so formal, vector and ordinary
/// test evidence are never merged into one provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvidenceProvenance {
    pub suite: String,
    pub kind: SuiteKind,
    #[serde(
        rename = "reportPath",
        default,
        skip_serializing_if = "Option::is_none"
    )]
    pub report_path: Option<String>,
    #[serde(rename = "testName", default, skip_serializing_if = "Option::is_none")]
    pub test_name: Option<String>,
}

impl EvidenceProvenance {
    pub fn new(suite: impl Into<String>, kind: SuiteKind) -> Self {
        Self {
            suite: suite.into(),
            kind,
            report_path: None,
            test_name: None,
        }
    }

    pub fn with_report_path(mut self, path: impl Into<String>) -> Self {
        self.report_path = Some(path.into());
        self
    }
}

/// The three evidence families kept apart in this module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SuiteKind {
    /// Ordinary unit or integration tests.
    Ordinary,
    /// Formal verification or formal-test suites.
    Formal,
    /// Vector or property-based suites.
    Vector,
}

/// Whether a report could be used at all.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReportState {
    /// At least one record parsed and the source identities are usable.
    Available,
    /// The report could not be read or supplied.
    Unavailable { reason: String },
    /// The report was read but contains no usable record.
    Invalid { reason: String },
}

impl ReportState {
    pub fn is_available(&self) -> bool {
        matches!(self, ReportState::Available)
    }

    pub fn reason(&self) -> Option<&str> {
        match self {
            ReportState::Available => None,
            ReportState::Unavailable { reason } | ReportState::Invalid { reason } => Some(reason),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LineHits {
    pub hits: u64,
}

impl LineHits {
    pub fn is_covered(&self) -> bool {
        self.hits > 0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct BranchKey {
    pub line: u32,
    pub block: u32,
    pub branch: u32,
}

/// One branch destination. `taken` is `None` when the report wrote `-`, which
/// means the branch was instrumented but never evaluated.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchHits {
    pub taken: Option<u64>,
}

impl BranchHits {
    pub fn is_hit(&self) -> bool {
        matches!(self.taken, Some(taken) if taken > 0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionRecord {
    pub name: String,
    pub start_line: u32,
    pub hits: u64,
}

/// Counts the report itself claims (`LF`, `LH`, `FNF`, `FNH`, `BRF`, `BRH`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReportCounts {
    pub lines_found: Option<u32>,
    pub lines_hit: Option<u32>,
    pub functions_found: Option<u32>,
    pub functions_hit: Option<u32>,
    pub branches_found: Option<u32>,
    pub branches_hit: Option<u32>,
}

impl ReportCounts {
    pub fn is_empty(&self) -> bool {
        self.lines_found.is_none()
            && self.lines_hit.is_none()
            && self.functions_found.is_none()
            && self.functions_hit.is_none()
            && self.branches_found.is_none()
            && self.branches_hit.is_none()
    }
}

/// Coverage of one source file inside one report. Multiple `SF` records for
/// the same file in one report are merged here; separate reports stay separate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FileCoverage {
    pub file: SourceFileId,
    /// Number of `SF` records merged into this entry.
    pub record_count: usize,
    /// Executable lines only, keyed by line number. A line with `hits == 0` is
    /// executable and uncovered; an absent line is unknown.
    pub lines: BTreeMap<u32, LineHits>,
    pub functions: Vec<FunctionRecord>,
    pub branches: BTreeMap<BranchKey, BranchHits>,
    /// Counts claimed by the report, kept only when exactly one record
    /// described this file (duplicate records make them non-comparable).
    pub claimed: Option<ReportCounts>,
}

impl FileCoverage {
    pub fn new(file: SourceFileId) -> Self {
        Self {
            file,
            record_count: 0,
            lines: BTreeMap::new(),
            functions: Vec::new(),
            branches: BTreeMap::new(),
            claimed: None,
        }
    }

    /// True when this file carries branch evidence (a `BRDA` record or an
    /// explicit `BRF` count, including `BRF:0`).
    pub fn has_branch_data(&self) -> bool {
        !self.branches.is_empty()
            || self
                .claimed
                .as_ref()
                .and_then(|counts| counts.branches_found)
                .is_some()
    }
}

/// One coverage report with its own provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageReport {
    pub provenance: EvidenceProvenance,
    pub format: String,
    pub state: ReportState,
    pub files: BTreeMap<SourceFileId, FileCoverage>,
    pub rejected_sources: Vec<RejectedSource>,
    pub diagnostics: Vec<CoverageDiagnostic>,
    pub diagnostics_truncated: bool,
    /// The report claims counts that disagree with its own records. Tracked
    /// separately from `diagnostics` so the diagnostic cap cannot hide it.
    pub mismatched: bool,
    /// `SF` records seen, including rejected ones.
    pub records_seen: usize,
    /// Records accepted with a valid source identity.
    pub records_parsed: usize,
    /// Input was cut at a limit, so the report is a prefix.
    pub truncated: bool,
}

impl CoverageReport {
    pub fn new(provenance: EvidenceProvenance, format: impl Into<String>) -> Self {
        Self {
            provenance,
            format: format.into(),
            state: ReportState::Available,
            files: BTreeMap::new(),
            rejected_sources: Vec::new(),
            diagnostics: Vec::new(),
            diagnostics_truncated: false,
            mismatched: false,
            records_seen: 0,
            records_parsed: 0,
            truncated: false,
        }
    }

    /// An explicit "no report" value, so callers can record a suite that
    /// produced nothing instead of silently omitting it.
    pub fn unavailable(provenance: EvidenceProvenance, reason: impl Into<String>) -> Self {
        let reason = reason.into();
        let mut report = Self::new(provenance, FORMAT_LCOV);
        report.state = ReportState::Unavailable {
            reason: reason.clone(),
        };
        report.push_diagnostic(CoverageDiagnosticKind::ReadFailed, None, None, reason);
        report
    }

    pub(crate) fn push_diagnostic(
        &mut self,
        kind: CoverageDiagnosticKind,
        source: Option<SourceFileId>,
        line: Option<u32>,
        detail: impl Into<String>,
    ) {
        if kind == CoverageDiagnosticKind::SummaryMismatch {
            self.mismatched = true;
        }
        if self.diagnostics.len() >= MAX_DIAGNOSTICS {
            self.diagnostics_truncated = true;
            return;
        }
        self.diagnostics.push(CoverageDiagnostic {
            kind,
            source,
            line,
            detail: detail.into(),
        });
    }

    /// True when the report claims counts that disagree with its own records.
    pub fn is_mismatched(&self) -> bool {
        self.mismatched
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageDiagnostic {
    pub kind: CoverageDiagnosticKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<SourceFileId>,
    /// 1-based line number in the report text.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<u32>,
    pub detail: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CoverageDiagnosticKind {
    /// A known record had a bad shape or value.
    MalformedRecord,
    /// An unrecognized record was ignored (LCOV consumers must ignore them).
    UnknownRecord,
    /// A record appeared before any `SF` record.
    RecordOutsideSource,
    /// A record ended without `end_of_record`.
    MissingEndOfRecord,
    /// The same line appeared twice in one record.
    DuplicateLineRecord,
    /// The same file appeared in more than one `SF` record.
    DuplicateSourceRecord,
    /// The same function name appeared with conflicting data.
    DuplicateFunctionRecord,
    /// `SF` path was empty or not a usable repository path.
    InvalidSourcePath,
    /// `SF` path was absolute and outside the repository root.
    OutOfRepoSource,
    /// `LF`/`LH`/`FNF`/`FNH`/`BRF`/`BRH` disagreed with the records.
    SummaryMismatch,
    /// A count overflowed or a number was negative.
    InvalidNumber,
    /// A line number was zero or otherwise invalid.
    InvalidLineNumber,
    /// The report had no usable record.
    EmptyReport,
    /// Parsing stopped at a configured limit.
    Truncated,
    /// The report could not be read.
    ReadFailed,
}

// ---------------------------------------------------------------------------
// Changed lines and executable-line hints
// ---------------------------------------------------------------------------

/// A set of source lines grouped by file, sorted and deduplicated.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct LineIndex(BTreeMap<SourceFileId, BTreeSet<u32>>);

impl LineIndex {
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a line. Returns false for line 0, which is never a source line.
    pub fn insert(&mut self, file: SourceFileId, line: u32) -> bool {
        if line == 0 {
            return false;
        }
        self.0.entry(file).or_default().insert(line)
    }

    pub fn contains(&self, file: &SourceFileId, line: u32) -> bool {
        self.0.get(file).is_some_and(|lines| lines.contains(&line))
    }

    /// True when the index has any entry for `file`, even an empty one.
    pub fn has_file(&self, file: &SourceFileId) -> bool {
        self.0.contains_key(file)
    }

    pub fn lines(&self, file: &SourceFileId) -> Option<&BTreeSet<u32>> {
        self.0.get(file)
    }

    pub fn entries(&self) -> impl Iterator<Item = (&SourceFileId, &BTreeSet<u32>)> {
        self.0.iter()
    }

    /// Total number of lines across files.
    pub fn len(&self) -> usize {
        self.0.values().map(BTreeSet::len).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.0.values().all(BTreeSet::is_empty)
    }
}

impl From<BTreeMap<SourceFileId, BTreeSet<u32>>> for LineIndex {
    fn from(map: BTreeMap<SourceFileId, BTreeSet<u32>>) -> Self {
        Self(map)
    }
}

/// Lines changed by the work under review.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ChangedLines(LineIndex);

/// Lines a trusted instrumenter says are executable. Optional input: without
/// it a line absent from a report stays unknown.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ExecutableLines(LineIndex);

impl Deref for ChangedLines {
    type Target = LineIndex;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Deref for ExecutableLines {
    type Target = LineIndex;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl ChangedLines {
    pub fn from_index(index: LineIndex) -> Self {
        Self(index)
    }
}

impl ExecutableLines {
    pub fn from_index(index: LineIndex) -> Self {
        Self(index)
    }
}

/// Normalize a caller-provided `path -> lines` map. Rejected paths are
/// returned instead of dropped silently.
pub fn normalize_line_index(
    raw: &BTreeMap<String, Vec<u32>>,
    repo_root: &Path,
) -> (LineIndex, Vec<RejectedSource>) {
    let mut index = LineIndex::new();
    let mut rejected = Vec::new();
    for (path, lines) in raw {
        match SourceFileId::normalize(path, repo_root) {
            Ok(file) => {
                for &line in lines {
                    index.insert(file.clone(), line);
                }
            }
            Err(rejection) => rejected.push(RejectedSource {
                raw: path.clone(),
                rejection,
            }),
        }
    }
    (index, rejected)
}

/// Normalize changed-line input. Convenience over [`normalize_line_index`].
pub fn normalize_changed_lines(
    raw: &BTreeMap<String, Vec<u32>>,
    repo_root: &Path,
) -> (ChangedLines, Vec<RejectedSource>) {
    let (index, rejected) = normalize_line_index(raw, repo_root);
    (ChangedLines::from_index(index), rejected)
}

// ---------------------------------------------------------------------------
// Changed-line categorization
// ---------------------------------------------------------------------------

/// What one suite's report says about one changed line.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LineEvidenceClass {
    /// Executable and hit at least once.
    Covered,
    /// Executable with zero hits.
    UncoveredExecutable,
    /// The file is in the report but the line is absent. Unknown: LCOV lists
    /// executable lines only and may omit data.
    NotListed,
    /// The report has no record for the file.
    FileNotInReport,
    /// The executable-line map says this line cannot execute.
    NonExecutable,
    /// The executable-line map says this line can execute, but the report
    /// does not list it. Missing data, not "uncovered".
    MissingExecutableData,
    /// The report is unavailable or invalid.
    Unknown,
}

/// One changed line in one suite, with that suite's provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuiteLineEvidence {
    pub file: SourceFileId,
    pub line: u32,
    pub class: LineEvidenceClass,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hits: Option<u64>,
}

/// Per-suite counts over the changed lines only.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuiteLineCounts {
    pub changed_lines: usize,
    pub covered: usize,
    pub uncovered: usize,
    pub not_listed: usize,
    pub file_missing: usize,
    pub non_executable: usize,
    pub missing_executable: usize,
    pub unknown: usize,
}

/// One suite's categorized evidence. Lines are sorted by file then line.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuiteEvidence {
    pub provenance: EvidenceProvenance,
    pub state: ReportState,
    /// The report claims counts that disagree with its records.
    pub mismatched: bool,
    pub counts: SuiteLineCounts,
    pub lines: Vec<SuiteLineEvidence>,
}

/// One suite's class for one changed line inside an aggregate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuiteLineClass {
    pub suite: String,
    pub kind: SuiteKind,
    pub class: LineEvidenceClass,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hits: Option<u64>,
}

/// Combined class across suites. Provenance stays in `suites`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AggregateLineClass {
    /// At least one suite covered the line and none reported it uncovered.
    Covered,
    /// At least one suite reported it executable-uncovered and none covered.
    Uncovered,
    /// One suite covered it and another reported it executable-uncovered.
    Conflicting,
    /// The executable-line map expects the line but no report lists it.
    MissingExecutableData,
    /// The executable-line map says the line cannot execute.
    NonExecutable,
    /// The file is present but no suite lists the line.
    NotListed,
    /// No available suite has the file.
    FileMissing,
    /// No usable report, so nothing is known.
    Unavailable,
}

/// One changed line with every suite's evidence preserved.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChangedLineAggregate {
    pub file: SourceFileId,
    pub line: u32,
    pub class: AggregateLineClass,
    pub suites: Vec<SuiteLineClass>,
}

/// Deterministic summary over changed lines.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageSummary {
    pub changed_files: usize,
    pub changed_lines: usize,
    pub suites: usize,
    pub suites_available: usize,
    pub suites_unavailable: usize,
    pub covered: usize,
    pub uncovered: usize,
    pub conflicting: usize,
    pub missing_executable: usize,
    pub non_executable: usize,
    pub not_listed: usize,
    pub file_missing: usize,
    pub unavailable: usize,
    /// Covered / (covered + uncovered) in basis points (10000 = 100%).
    /// Conflicting and unknown lines are excluded and counted above.
    pub line_coverage_basis_points: Option<u32>,
    pub branch_sites_found: usize,
    pub branch_sites_hit: usize,
    /// Every available suite that contains a changed file also supplied
    /// branch data for it.
    pub branch_data_complete: bool,
    /// Only present when branch data is complete and at least one branch site
    /// exists on a changed line.
    pub branch_coverage_basis_points: Option<u32>,
}

/// Input to [`evaluate_coverage`].
#[derive(Debug, Clone, Copy)]
pub struct CoverageRequest<'a> {
    pub reports: &'a [CoverageReport],
    pub changed: &'a ChangedLines,
    pub executable: Option<&'a ExecutableLines>,
}

/// Changed-line evidence across all suites plus the summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageEvaluation {
    pub suites: Vec<SuiteEvidence>,
    pub lines: Vec<ChangedLineAggregate>,
    pub summary: CoverageSummary,
}

/// Categorize one report against the changed lines.
pub fn categorize_suite(
    report: &CoverageReport,
    changed: &ChangedLines,
    executable: Option<&ExecutableLines>,
) -> SuiteEvidence {
    let mut lines = Vec::new();
    let mut counts = SuiteLineCounts::default();
    for (file, line_numbers) in changed.entries() {
        for &line in line_numbers {
            let (class, hits) = classify_line(report, file, line, executable);
            match class {
                LineEvidenceClass::Covered => counts.covered += 1,
                LineEvidenceClass::UncoveredExecutable => counts.uncovered += 1,
                LineEvidenceClass::NotListed => counts.not_listed += 1,
                LineEvidenceClass::FileNotInReport => counts.file_missing += 1,
                LineEvidenceClass::NonExecutable => counts.non_executable += 1,
                LineEvidenceClass::MissingExecutableData => counts.missing_executable += 1,
                LineEvidenceClass::Unknown => counts.unknown += 1,
            }
            counts.changed_lines += 1;
            lines.push(SuiteLineEvidence {
                file: file.clone(),
                line,
                class,
                hits,
            });
        }
    }
    SuiteEvidence {
        provenance: report.provenance.clone(),
        state: report.state.clone(),
        mismatched: report.is_mismatched(),
        counts,
        lines,
    }
}

fn classify_line(
    report: &CoverageReport,
    file: &SourceFileId,
    line: u32,
    executable: Option<&ExecutableLines>,
) -> (LineEvidenceClass, Option<u64>) {
    if !report.state.is_available() {
        return (LineEvidenceClass::Unknown, None);
    }
    let Some(file_coverage) = report.files.get(file) else {
        return (LineEvidenceClass::FileNotInReport, None);
    };
    match file_coverage.lines.get(&line) {
        Some(hits) if hits.is_covered() => (LineEvidenceClass::Covered, Some(hits.hits)),
        Some(hits) => (LineEvidenceClass::UncoveredExecutable, Some(hits.hits)),
        None => match executable {
            Some(executable) if executable.contains(file, line) => {
                (LineEvidenceClass::MissingExecutableData, None)
            }
            Some(executable) if executable.has_file(file) => {
                (LineEvidenceClass::NonExecutable, None)
            }
            _ => (LineEvidenceClass::NotListed, None),
        },
    }
}

fn aggregate_line(suites: &[SuiteLineClass]) -> AggregateLineClass {
    let usable: Vec<&SuiteLineClass> = suites
        .iter()
        .filter(|suite| suite.class != LineEvidenceClass::Unknown)
        .collect();
    if usable.is_empty() {
        return AggregateLineClass::Unavailable;
    }
    let covered = usable
        .iter()
        .any(|suite| suite.class == LineEvidenceClass::Covered);
    let uncovered = usable
        .iter()
        .any(|suite| suite.class == LineEvidenceClass::UncoveredExecutable);
    if covered && uncovered {
        return AggregateLineClass::Conflicting;
    }
    if covered {
        return AggregateLineClass::Covered;
    }
    if uncovered {
        return AggregateLineClass::Uncovered;
    }
    if usable
        .iter()
        .any(|suite| suite.class == LineEvidenceClass::MissingExecutableData)
    {
        return AggregateLineClass::MissingExecutableData;
    }
    if usable
        .iter()
        .any(|suite| suite.class == LineEvidenceClass::NonExecutable)
    {
        return AggregateLineClass::NonExecutable;
    }
    if usable
        .iter()
        .any(|suite| suite.class == LineEvidenceClass::NotListed)
    {
        return AggregateLineClass::NotListed;
    }
    if usable
        .iter()
        .any(|suite| suite.class == LineEvidenceClass::FileNotInReport)
    {
        return AggregateLineClass::FileMissing;
    }
    AggregateLineClass::Unavailable
}

/// Basis points with integer half-up rounding; deterministic across platforms.
pub fn basis_points(part: usize, whole: usize) -> Option<u32> {
    if whole == 0 {
        return None;
    }
    let part = part as u64;
    let whole = whole as u64;
    Some(((part * 10_000 + whole / 2) / whole) as u32)
}

/// Categorize every changed line in every suite, preserving provenance, then
/// summarize without merging unknown data into "uncovered".
pub fn evaluate_coverage(request: CoverageRequest<'_>) -> CoverageEvaluation {
    let suites: Vec<SuiteEvidence> = request
        .reports
        .iter()
        .map(|report| categorize_suite(report, request.changed, request.executable))
        .collect();

    // Index each suite's evidence so the aggregate pass is linear in changed
    // lines rather than quadratic.
    let lookups: Vec<BTreeMap<(SourceFileId, u32), &SuiteLineEvidence>> = suites
        .iter()
        .map(|suite| {
            suite
                .lines
                .iter()
                .map(|line| ((line.file.clone(), line.line), line))
                .collect()
        })
        .collect();

    let mut lines = Vec::new();
    for (file, line_numbers) in request.changed.entries() {
        for &line in line_numbers {
            let per_suite: Vec<SuiteLineClass> = suites
                .iter()
                .zip(&lookups)
                .filter_map(|(suite, lookup)| {
                    lookup
                        .get(&(file.clone(), line))
                        .map(|evidence| SuiteLineClass {
                            suite: suite.provenance.suite.clone(),
                            kind: suite.provenance.kind,
                            class: evidence.class,
                            hits: evidence.hits,
                        })
                })
                .collect();
            let class = aggregate_line(&per_suite);
            lines.push(ChangedLineAggregate {
                file: file.clone(),
                line,
                class,
                suites: per_suite,
            });
        }
    }

    let summary = summarize(request, &suites, &lines);
    CoverageEvaluation {
        suites,
        lines,
        summary,
    }
}

fn summarize(
    request: CoverageRequest<'_>,
    suites: &[SuiteEvidence],
    lines: &[ChangedLineAggregate],
) -> CoverageSummary {
    let mut summary = CoverageSummary {
        changed_files: request.changed.entries().count(),
        changed_lines: lines.len(),
        suites: suites.len(),
        ..CoverageSummary::default()
    };
    for suite in suites {
        if suite.state.is_available() {
            summary.suites_available += 1;
        } else {
            summary.suites_unavailable += 1;
        }
    }
    for line in lines {
        match line.class {
            AggregateLineClass::Covered => summary.covered += 1,
            AggregateLineClass::Uncovered => summary.uncovered += 1,
            AggregateLineClass::Conflicting => summary.conflicting += 1,
            AggregateLineClass::MissingExecutableData => summary.missing_executable += 1,
            AggregateLineClass::NonExecutable => summary.non_executable += 1,
            AggregateLineClass::NotListed => summary.not_listed += 1,
            AggregateLineClass::FileMissing => summary.file_missing += 1,
            AggregateLineClass::Unavailable => summary.unavailable += 1,
        }
    }
    summary.line_coverage_basis_points =
        basis_points(summary.covered, summary.covered + summary.uncovered);

    // Branch evidence is only claimed for changed lines, and only when every
    // available suite that contains the file supplied trustworthy branch data:
    // the report must not be truncated and its own BRF/BRH counts must agree
    // with its BRDA records. Line-only or inconsistent reports therefore never
    // produce a branch percentage.
    summary.branch_data_complete = true;
    let mut any_branch_data = false;
    for report in request.reports.iter().filter(|r| r.state.is_available()) {
        if report.is_mismatched() || report.truncated {
            summary.branch_data_complete = false;
            continue;
        }
        for (file, line_numbers) in request.changed.entries() {
            let Some(file_coverage) = report.files.get(file) else {
                continue;
            };
            if file_coverage.has_branch_data() {
                any_branch_data = true;
                for (key, hits) in &file_coverage.branches {
                    if line_numbers.contains(&key.line) {
                        summary.branch_sites_found += 1;
                        if hits.is_hit() {
                            summary.branch_sites_hit += 1;
                        }
                    }
                }
            } else {
                summary.branch_data_complete = false;
            }
        }
    }
    if !any_branch_data {
        summary.branch_data_complete = false;
    }
    if summary.branch_data_complete {
        summary.branch_coverage_basis_points =
            basis_points(summary.branch_sites_hit, summary.branch_sites_found);
    }
    summary
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file_id(path: &str) -> SourceFileId {
        SourceFileId::new(path).expect("canonical fixture path")
    }

    fn provenance(suite: &str, kind: SuiteKind) -> EvidenceProvenance {
        EvidenceProvenance::new(suite, kind)
    }

    fn report_with(
        suite: &str,
        kind: SuiteKind,
        records: &[(&str, &[(u32, u64)])],
    ) -> CoverageReport {
        let mut report = CoverageReport::new(provenance(suite, kind), FORMAT_LCOV);
        for (path, lines) in records {
            let file = file_id(path);
            let mut entry = FileCoverage::new(file.clone());
            entry.record_count = 1;
            for &(line, hits) in *lines {
                entry.lines.insert(line, LineHits { hits });
            }
            report.files.insert(file, entry);
        }
        report
    }

    fn changed(entries: &[(&str, &[u32])]) -> ChangedLines {
        let mut index = LineIndex::new();
        for (path, lines) in entries {
            for &line in *lines {
                index.insert(file_id(path), line);
            }
        }
        ChangedLines::from_index(index)
    }

    fn executable(entries: &[(&str, &[u32])]) -> ExecutableLines {
        let mut index = LineIndex::new();
        for (path, lines) in entries {
            for &line in *lines {
                index.insert(file_id(path), line);
            }
        }
        ExecutableLines::from_index(index)
    }

    fn evaluate(
        reports: &[CoverageReport],
        changed: &ChangedLines,
        executable: Option<&ExecutableLines>,
    ) -> CoverageEvaluation {
        evaluate_coverage(CoverageRequest {
            reports,
            changed,
            executable,
        })
    }

    #[test]
    fn source_identity_collapses_aliases() {
        let root = Path::new("/workspace/repo");
        let expected = file_id("src/lib.rs");
        for raw in [
            "src/lib.rs",
            "./src/lib.rs",
            "src//lib.rs",
            "src/./lib.rs",
            "src\\lib.rs",
            "/workspace/repo/src/lib.rs",
        ] {
            assert_eq!(
                SourceFileId::normalize(raw, root),
                Ok(expected.clone()),
                "{raw}"
            );
        }
    }

    #[test]
    fn source_identity_rejects_outside_and_invalid() {
        let root = Path::new("/workspace/repo");
        assert_eq!(
            SourceFileId::normalize("/elsewhere/src/lib.rs", root),
            Err(PathRejection::OutsideRepo {
                normalized: "/elsewhere/src/lib.rs".to_string()
            })
        );
        assert_eq!(
            SourceFileId::normalize("../src/lib.rs", root),
            Err(PathRejection::OutsideRepo {
                normalized: "../src/lib.rs".to_string()
            })
        );
        assert_eq!(
            SourceFileId::normalize("   ", root),
            Err(PathRejection::Empty)
        );
        assert!(matches!(
            SourceFileId::normalize(".git/config", root),
            Err(PathRejection::Invalid { .. })
        ));
        assert!(matches!(
            SourceFileId::normalize("https://example.com/a.rs", root),
            Err(PathRejection::Invalid { .. })
        ));
        assert!(matches!(
            SourceFileId::normalize("file:/tmp/a.rs", root),
            Err(PathRejection::Invalid { .. })
        ));
    }

    #[test]
    fn changed_lines_reject_zero_and_deduplicate() {
        let file = file_id("src/a.rs");
        let mut index = LineIndex::new();
        assert!(!index.insert(file.clone(), 0));
        assert!(index.insert(file.clone(), 7));
        assert!(!index.insert(file.clone(), 7));
        assert_eq!(index.len(), 1);
        assert!(index.contains(&file, 7));
    }

    #[test]
    fn fully_covered_change() {
        let report = report_with(
            "unit",
            SuiteKind::Ordinary,
            &[("src/a.rs", &[(1, 1), (2, 3)])],
        );
        let changed = changed(&[("src/a.rs", &[1, 2])]);
        let evaluation = evaluate(&[report], &changed, None);
        assert_eq!(evaluation.summary.covered, 2);
        assert_eq!(evaluation.summary.uncovered, 0);
        assert_eq!(evaluation.summary.unavailable, 0);
        assert_eq!(evaluation.summary.line_coverage_basis_points, Some(10_000));
    }

    #[test]
    fn partially_covered_change_and_uncovered_executable() {
        let report = report_with(
            "unit",
            SuiteKind::Ordinary,
            &[("src/a.rs", &[(10, 2), (11, 0)])],
        );
        let changed = changed(&[("src/a.rs", &[10, 11])]);
        let evaluation = evaluate(&[report], &changed, None);
        assert_eq!(evaluation.summary.covered, 1);
        assert_eq!(evaluation.summary.uncovered, 1);
        assert_eq!(evaluation.summary.line_coverage_basis_points, Some(5_000));
        assert_eq!(evaluation.lines[1].class, AggregateLineClass::Uncovered);
    }

    #[test]
    fn missing_line_is_not_uncovered() {
        let report = report_with("unit", SuiteKind::Ordinary, &[("src/a.rs", &[(10, 1)])]);
        let changed = changed(&[("src/a.rs", &[10, 11])]);
        let evaluation = evaluate(&[report], &changed, None);
        assert_eq!(evaluation.summary.covered, 1);
        assert_eq!(evaluation.summary.uncovered, 0);
        assert_eq!(evaluation.summary.not_listed, 1);
        assert_eq!(evaluation.lines[1].class, AggregateLineClass::NotListed);
    }

    #[test]
    fn non_executable_changed_line_needs_an_explicit_map() {
        let report = report_with("unit", SuiteKind::Ordinary, &[("src/a.rs", &[(10, 1)])]);
        let changed = changed(&[("src/a.rs", &[10, 11])]);
        let map = executable(&[("src/a.rs", &[10])]);
        let evaluation = evaluate(&[report], &changed, Some(&map));
        assert_eq!(evaluation.summary.non_executable, 1);
        assert_eq!(evaluation.lines[1].class, AggregateLineClass::NonExecutable);
    }

    #[test]
    fn executable_line_missing_from_report_is_missing_data() {
        let report = report_with("unit", SuiteKind::Ordinary, &[("src/a.rs", &[(10, 1)])]);
        let changed = changed(&[("src/a.rs", &[10, 11])]);
        let map = executable(&[("src/a.rs", &[10, 11])]);
        let evaluation = evaluate(&[report], &changed, Some(&map));
        assert_eq!(evaluation.summary.missing_executable, 1);
        assert_eq!(
            evaluation.lines[1].class,
            AggregateLineClass::MissingExecutableData
        );
    }

    #[test]
    fn missing_file_is_distinct_from_missing_line() {
        let report = report_with("unit", SuiteKind::Ordinary, &[("src/other.rs", &[(1, 1)])]);
        let changed = changed(&[("src/a.rs", &[1])]);
        let evaluation = evaluate(&[report], &changed, None);
        assert_eq!(evaluation.summary.file_missing, 1);
        assert_eq!(evaluation.lines[0].class, AggregateLineClass::FileMissing);
    }

    #[test]
    fn multiple_suites_keep_provenance_separate() {
        let ordinary = report_with("unit", SuiteKind::Ordinary, &[("src/a.rs", &[(1, 1)])]);
        let formal = report_with(
            "formal-billing",
            SuiteKind::Formal,
            &[("src/a.rs", &[(1, 0)])],
        );
        let vector = report_with("vectors", SuiteKind::Vector, &[("src/a.rs", &[(1, 2)])]);
        let changed = changed(&[("src/a.rs", &[1])]);
        let evaluation = evaluate(&[ordinary, formal, vector], &changed, None);
        assert_eq!(evaluation.suites.len(), 3);
        let line = &evaluation.lines[0];
        assert_eq!(line.class, AggregateLineClass::Conflicting);
        let kinds: Vec<SuiteKind> = line.suites.iter().map(|s| s.kind).collect();
        assert_eq!(
            kinds,
            vec![SuiteKind::Ordinary, SuiteKind::Formal, SuiteKind::Vector]
        );
        let suites: Vec<&str> = line.suites.iter().map(|s| s.suite.as_str()).collect();
        assert_eq!(suites, vec!["unit", "formal-billing", "vectors"]);
    }

    #[test]
    fn conflicting_evidence_is_not_a_coverage_claim() {
        let ordinary = report_with("unit", SuiteKind::Ordinary, &[("src/a.rs", &[(1, 1)])]);
        let formal = report_with("formal", SuiteKind::Formal, &[("src/a.rs", &[(1, 0)])]);
        let changed = changed(&[("src/a.rs", &[1])]);
        let evaluation = evaluate(&[ordinary, formal], &changed, None);
        assert_eq!(evaluation.summary.conflicting, 1);
        assert_eq!(evaluation.summary.covered, 0);
        assert_eq!(evaluation.summary.uncovered, 0);
        assert_eq!(evaluation.summary.line_coverage_basis_points, None);
    }

    #[test]
    fn unavailable_report_is_explicit_unknown() {
        let report = CoverageReport::unavailable(
            provenance("unit", SuiteKind::Ordinary),
            "no lcov file was produced",
        );
        let changed = changed(&[("src/a.rs", &[1])]);
        let evaluation = evaluate(&[report], &changed, None);
        assert_eq!(evaluation.summary.suites_unavailable, 1);
        assert_eq!(evaluation.summary.unavailable, 1);
        assert_eq!(evaluation.lines[0].class, AggregateLineClass::Unavailable);
        assert_eq!(evaluation.suites[0].counts.unknown, 1);
    }

    #[test]
    fn branch_coverage_is_never_claimed_from_line_data() {
        let report = report_with("unit", SuiteKind::Ordinary, &[("src/a.rs", &[(1, 1)])]);
        let changed = changed(&[("src/a.rs", &[1])]);
        let evaluation = evaluate(&[report], &changed, None);
        assert_eq!(evaluation.summary.branch_coverage_basis_points, None);
        assert!(!evaluation.summary.branch_data_complete);
        assert_eq!(evaluation.summary.branch_sites_found, 0);
    }

    #[test]
    fn branch_coverage_needs_complete_branch_data() {
        let mut complete = report_with("unit", SuiteKind::Ordinary, &[("src/a.rs", &[(1, 1)])]);
        let file = file_id("src/a.rs");
        let entry = complete.files.get_mut(&file).unwrap();
        entry.branches.insert(
            BranchKey {
                line: 1,
                block: 0,
                branch: 0,
            },
            BranchHits { taken: Some(1) },
        );
        entry.branches.insert(
            BranchKey {
                line: 1,
                block: 0,
                branch: 1,
            },
            BranchHits { taken: Some(0) },
        );
        let changed = changed(&[("src/a.rs", &[1])]);
        let evaluation = evaluate(&[complete.clone()], &changed, None);
        assert!(evaluation.summary.branch_data_complete);
        assert_eq!(evaluation.summary.branch_sites_found, 2);
        assert_eq!(evaluation.summary.branch_sites_hit, 1);
        assert_eq!(evaluation.summary.branch_coverage_basis_points, Some(5_000));

        let line_only = report_with("other", SuiteKind::Ordinary, &[("src/a.rs", &[(1, 1)])]);
        let evaluation = evaluate(&[complete, line_only], &changed, None);
        assert!(!evaluation.summary.branch_data_complete);
        assert_eq!(evaluation.summary.branch_coverage_basis_points, None);
    }

    #[test]
    fn mismatched_branch_counts_never_yield_a_branch_percentage() {
        // BRF:2 with a single BRDA record is internally inconsistent. The
        // report flags the mismatch, and the summary must refuse a branch
        // percentage instead of claiming 100% from partial data.
        let report = lcov::parse_lcov(
            "SF:src/a.rs\nDA:1,1\nBRDA:1,0,0,1\nBRF:2\nBRH:1\nend_of_record\n",
            lcov::LcovParseOptions::new(
                Path::new("/workspace/repo"),
                provenance("unit", SuiteKind::Ordinary),
            ),
        );
        assert!(report.is_mismatched());
        let changed = changed(&[("src/a.rs", &[1])]);
        let evaluation = evaluate(&[report], &changed, None);
        assert_eq!(evaluation.summary.branch_sites_found, 0);
        assert!(!evaluation.summary.branch_data_complete);
        assert_eq!(evaluation.summary.branch_coverage_basis_points, None);
    }

    #[test]
    fn output_is_deterministic_and_sorted() {
        let report = report_with(
            "unit",
            SuiteKind::Ordinary,
            &[("src/b.rs", &[(3, 1), (1, 0)]), ("src/a.rs", &[(2, 1)])],
        );
        let changed = changed(&[("src/b.rs", &[3, 1]), ("src/a.rs", &[2])]);
        let first = evaluate(&[report.clone()], &changed, None);
        let second = evaluate(&[report], &changed, None);
        assert_eq!(first, second);
        let order: Vec<(&str, u32)> = first
            .lines
            .iter()
            .map(|line| (line.file.as_str(), line.line))
            .collect();
        assert_eq!(
            order,
            vec![("src/a.rs", 2), ("src/b.rs", 1), ("src/b.rs", 3)]
        );
    }

    #[test]
    fn basis_points_are_integer_and_rounded() {
        assert_eq!(basis_points(0, 0), None);
        assert_eq!(basis_points(1, 3), Some(3_333));
        assert_eq!(basis_points(2, 3), Some(6_667));
        assert_eq!(basis_points(3, 3), Some(10_000));
    }

    #[test]
    fn normalize_changed_lines_reports_rejected_paths() {
        let root = Path::new("/workspace/repo");
        let mut raw = BTreeMap::new();
        raw.insert("./src/a.rs".to_string(), vec![3, 4]);
        raw.insert("/outside/b.rs".to_string(), vec![1]);
        let (index, rejected) = normalize_changed_lines(&raw, root);
        assert_eq!(index.len(), 2);
        assert!(index.contains(&file_id("src/a.rs"), 3));
        assert_eq!(rejected.len(), 1);
        assert!(matches!(
            rejected[0].rejection,
            PathRejection::OutsideRepo { .. }
        ));
    }

    #[test]
    fn report_state_helpers() {
        assert!(ReportState::Available.is_available());
        assert_eq!(ReportState::Available.reason(), None);
        assert_eq!(
            ReportState::Invalid {
                reason: "empty".to_string()
            }
            .reason(),
            Some("empty")
        );
    }
}
