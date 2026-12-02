use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::OnceLock;

const LINKS_SUFFIX: &str = "#dependencies";

pub fn issue_key(value: &str) -> Option<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(
            r"^https://github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)/issues/([1-9][0-9]*)/?$",
        )
        .expect("valid regex")
    });
    let caps = re.captures(value)?;
    Some(format!(
        "https://github.com/{}/issues/{}",
        caps[1].to_ascii_lowercase(),
        &caps[2]
    ))
}

fn issue_repository(value: &str) -> Option<String> {
    let key = issue_key(value)?;
    let parts: Vec<&str> = key.split('/').collect();
    if parts.len() >= 5 {
        Some(format!("{}/{}", parts[3], parts[4]))
    } else {
        None
    }
}

fn locator(x: &str) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    if let Some(k) = issue_key(x) {
        return k;
    }
    let re = RE
        .get_or_init(|| Regex::new(r"^(https://github\.com/)([^/]+/[^/]+)").expect("valid regex"));
    re.replace(x, |caps: &regex::Captures<'_>| {
        format!("{}{}", &caps[1], caps[2].to_ascii_lowercase())
    })
    .into_owned()
}

fn coverage_issue_key(value: &str) -> Option<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"#issuecomment-[1-9][0-9]*$").expect("valid regex"));
    let stripped = re.replace(value, "");
    issue_key(&stripped)
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct RevisionRow {
    pub key: String,
    pub revision: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct ConditionSource {
    pub text: String,
    pub source: String,
    #[serde(default)]
    pub inputs: Vec<RevisionRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnapshotIssue {
    pub key: String,
    #[serde(default, rename = "nodeId")]
    pub node_id: String,
    #[serde(default)]
    pub title: String,
    #[serde(default)]
    pub revision: String,
    #[serde(default)]
    pub state: String,
    #[serde(default)]
    pub authority: String,
    #[serde(default)]
    pub conditions: Vec<String>,
    #[serde(default)]
    pub execution: String,
    #[serde(default)]
    pub holds: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assignees: Option<Vec<String>>,
    #[serde(
        default,
        rename = "conditionSources",
        skip_serializing_if = "Option::is_none"
    )]
    pub condition_sources: Option<Vec<ConditionSource>>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct SnapshotEdge {
    pub dependent: String,
    pub blocker: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct ReviewDependency {
    pub key: String,
    #[serde(default)]
    pub reason: String,
    #[serde(default)]
    pub evidence: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnapshotReview {
    pub id: String,
    #[serde(default)]
    pub analysis: String,
    #[serde(default)]
    pub base: Vec<String>,
    #[serde(default)]
    pub continuation: String,
    pub issue: String,
    #[serde(default)]
    pub inputs: Vec<RevisionRow>,
    #[serde(default)]
    pub candidates: Vec<RevisionRow>,
    #[serde(default)]
    pub outcome: String,
    #[serde(default)]
    pub dependencies: Vec<ReviewDependency>,
    #[serde(default)]
    pub questions: Vec<String>,
    #[serde(default)]
    pub effects: String,
    #[serde(default)]
    pub authority: String,
    #[serde(default)]
    pub intact: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnapshotImpact {
    #[serde(default)]
    pub id: String,
    #[serde(default)]
    pub host: String,
    #[serde(default)]
    pub inputs: Vec<RevisionRow>,
    #[serde(default)]
    pub reviews: Vec<String>,
    #[serde(default)]
    pub affected: Vec<String>,
    #[serde(default)]
    pub complete: bool,
    #[serde(default)]
    pub authority: String,
    #[serde(default)]
    pub trusted: bool,
    #[serde(default)]
    pub intact: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoverageIssueRow {
    pub key: String,
    pub issue: bool,
    pub authority: bool,
    pub comments: bool,
    #[serde(rename = "blockedBy")]
    pub blocked_by: bool,
    pub blocking: bool,
    pub timeline: bool,
    pub context: bool,
    pub execution: bool,
    #[serde(rename = "reviewImpact")]
    pub review_impact: bool,
    #[serde(default)]
    pub missing: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnapshotCoverage {
    pub scope: bool,
    pub issues: Vec<CoverageIssueRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencySnapshot {
    pub repository: String,
    #[serde(default, rename = "capturedAt")]
    pub captured_at: String,
    pub complete: bool,
    pub issues: Vec<SnapshotIssue>,
    pub edges: Vec<SnapshotEdge>,
    pub reviews: Vec<SnapshotReview>,
    pub impacts: Vec<SnapshotImpact>,
    pub inputs: Vec<RevisionRow>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub coverage: Option<SnapshotCoverage>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectedFact {
    #[serde(default)]
    pub kind: String,
    #[serde(default)]
    pub text: String,
    #[serde(default)]
    pub issue: String,
    #[serde(default)]
    pub source: String,
    #[serde(default)]
    pub inputs: Vec<RevisionRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectedEdge {
    pub dependent: String,
    pub blocker: String,
    #[serde(default)]
    pub reason: String,
    #[serde(default)]
    pub evidence: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectedGroup {
    #[serde(default, rename = "rootCause")]
    pub root_cause: String,
    #[serde(default)]
    pub members: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub umbrella: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectedNode {
    pub key: String,
    #[serde(default)]
    pub title: String,
    #[serde(default, rename = "reviewState")]
    pub review_state: String,
    #[serde(default, rename = "dependencyState")]
    pub dependency_state: String,
    #[serde(default, rename = "executionState")]
    pub execution_state: String,
    #[serde(default)]
    pub eligible: bool,
    #[serde(default)]
    pub reasons: Vec<String>,
    #[serde(default)]
    pub blockers: Vec<String>,
    #[serde(default)]
    pub review: String,
    #[serde(default, rename = "nativeState")]
    pub native_state: String,
    #[serde(default)]
    pub facts: Vec<ProjectedFact>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectedGraph {
    pub repository: String,
    #[serde(default, rename = "capturedAt")]
    pub captured_at: String,
    #[serde(default)]
    pub complete: bool,
    #[serde(default)]
    pub nodes: Vec<ProjectedNode>,
    #[serde(default)]
    pub edges: Vec<ProjectedEdge>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub groups: Vec<ProjectedGroup>,
}

struct Observations {
    issue_order: Vec<String>,
    issues: HashMap<String, SnapshotIssue>,
    edges: Vec<SnapshotEdge>,
    reviews: Vec<SnapshotReview>,
}

fn observations(snapshot: &DependencySnapshot) -> Result<Observations, String> {
    let mut issues: HashMap<String, SnapshotIssue> = HashMap::new();
    let mut issue_order: Vec<String> = Vec::new();
    for raw in &snapshot.issues {
        let key = issue_key(&raw.key).ok_or_else(|| "invalid-snapshot".to_string())?;
        if issues.contains_key(&key) {
            continue;
        }
        let mut cloned = raw.clone();
        cloned.key = key.clone();
        issue_order.push(key.clone());
        issues.insert(key, cloned);
    }

    let mut edges = Vec::new();
    let mut seen_edges = HashSet::new();
    for raw in &snapshot.edges {
        let dependent = issue_key(&raw.dependent).ok_or_else(|| "invalid-snapshot".to_string())?;
        let blocker = issue_key(&raw.blocker).ok_or_else(|| "invalid-snapshot".to_string())?;
        for k in [&dependent, &blocker] {
            if !issues.contains_key(k) {
                issue_order.push(k.clone());
                issues.insert(
                    k.clone(),
                    SnapshotIssue {
                        key: k.clone(),
                        node_id: String::new(),
                        title: k.clone(),
                        revision: String::new(),
                        state: "unknown".to_string(),
                        authority: "unknown".to_string(),
                        conditions: Vec::new(),
                        execution: "unknown".to_string(),
                        holds: Vec::new(),
                        assignees: None,
                        condition_sources: None,
                    },
                );
            }
        }
        let id = format!("{dependent}\n{blocker}");
        if seen_edges.insert(id) {
            edges.push(SnapshotEdge { dependent, blocker });
        }
    }

    let reviews: Vec<SnapshotReview> = snapshot
        .reviews
        .iter()
        .map(|r| {
            let mut cloned = r.clone();
            cloned.issue = issue_key(&r.issue).unwrap_or_default();
            cloned.inputs = r
                .inputs
                .iter()
                .map(|row| RevisionRow {
                    key: locator(&row.key),
                    revision: row.revision.clone(),
                })
                .collect();
            cloned.candidates = r
                .candidates
                .iter()
                .map(|row| RevisionRow {
                    key: locator(&row.key),
                    revision: row.revision.clone(),
                })
                .collect();
            cloned.dependencies = r
                .dependencies
                .iter()
                .map(|d| ReviewDependency {
                    key: issue_key(&d.key).unwrap_or_default(),
                    reason: d.reason.clone(),
                    evidence: d.evidence.clone(),
                })
                .collect();
            cloned
        })
        .collect();

    Ok(Observations {
        issue_order,
        issues,
        edges,
        reviews,
    })
}

struct ReviewSelection<'a> {
    state: &'static str,
    head: Option<&'a SnapshotReview>,
    heads: Vec<&'a SnapshotReview>,
}

fn same_json_value<T: Serialize>(a: &T, b: &T) -> bool {
    serde_json::to_string(a).ok() == serde_json::to_string(b).ok()
}

fn select_review<'a>(records: &[&'a SnapshotReview], display: bool) -> ReviewSelection<'a> {
    let considered: Vec<&'a SnapshotReview> = records
        .iter()
        .copied()
        .filter(|r| r.authority != "outsider")
        .collect();
    let by_id: HashMap<&str, &'a SnapshotReview> =
        considered.iter().map(|r| (r.id.as_str(), *r)).collect();
    let mut valid: HashMap<&str, bool> = HashMap::new();
    let mut visiting: HashSet<&str> = HashSet::new();

    fn accepted<'a>(
        r: &'a SnapshotReview,
        by_id: &HashMap<&str, &'a SnapshotReview>,
        valid: &mut HashMap<&'a str, bool>,
        visiting: &mut HashSet<&'a str>,
        display: bool,
    ) -> bool {
        if let Some(&v) = valid.get(r.id.as_str()) {
            return v;
        }
        if visiting.contains(r.id.as_str()) {
            return false;
        }
        visiting.insert(r.id.as_str());
        let auth_ok = r.authority == "trusted" || (display && r.authority == "unverified");
        let mut ok = auth_ok
            && r.intact
            && matches!(r.outcome.as_str(), "complete" | "question" | "pending")
            && !r.analysis.is_empty()
            && r.base
                .iter()
                .all(|id| id != &r.id && by_id.contains_key(id.as_str()));
        if ok && !r.continuation.is_empty() {
            if let Some(&intent) = by_id.get(r.continuation.as_str()) {
                ok = intent.outcome == "pending"
                    && intent.effects == "pending"
                    && accepted(intent, by_id, valid, visiting, display)
                    && r.outcome == "complete"
                    && r.effects == "confirmed"
                    && r.analysis == intent.analysis
                    && r.base == intent.base
                    && r.issue == intent.issue
                    && same_json_value(&r.inputs, &intent.inputs)
                    && same_json_value(&r.candidates, &intent.candidates)
                    && same_json_value(&r.dependencies, &intent.dependencies);
            } else {
                ok = false;
            }
        }
        if ok {
            for id in &r.base {
                if visiting.contains(id.as_str()) {
                    ok = false;
                    break;
                }
                if let Some(&base) = by_id.get(id.as_str()) {
                    let b_auth =
                        base.authority == "trusted" || (display && base.authority == "unverified");
                    if b_auth && base.intact && !accepted(base, by_id, valid, visiting, display) {
                        ok = false;
                        break;
                    }
                }
            }
        }
        visiting.remove(r.id.as_str());
        valid.insert(r.id.as_str(), ok);
        ok
    }

    for r in &considered {
        accepted(r, &by_id, &mut valid, &mut visiting, display);
    }

    let mut superseded: HashSet<&str> = HashSet::new();
    for r in &considered {
        if valid.get(r.id.as_str()).copied() == Some(true) {
            for id in &r.base {
                superseded.insert(id.as_str());
            }
            if !r.continuation.is_empty() {
                superseded.insert(r.continuation.as_str());
            }
        }
    }

    let heads: Vec<&'a SnapshotReview> = considered
        .into_iter()
        .filter(|r| !superseded.contains(r.id.as_str()))
        .collect();
    if heads
        .iter()
        .any(|r| valid.get(r.id.as_str()).copied() != Some(true))
    {
        return ReviewSelection {
            state: "unverified",
            head: None,
            heads,
        };
    }
    if heads.len() > 1 {
        return ReviewSelection {
            state: "conflict",
            head: None,
            heads,
        };
    }
    let head = heads.first().copied();
    ReviewSelection {
        state: if head.is_some() {
            "selected"
        } else {
            "unchecked"
        },
        head,
        heads,
    }
}

enum CoverageState<'a> {
    ImplicitAll,
    Unavailable,
    ByIssue(HashMap<String, &'a CoverageIssueRow>),
}

fn coverage_rows(snapshot: &DependencySnapshot) -> CoverageState<'_> {
    let Some(ref cov) = snapshot.coverage else {
        return if snapshot.complete {
            CoverageState::ImplicitAll
        } else {
            CoverageState::Unavailable
        };
    };
    if !cov.scope {
        return CoverageState::Unavailable;
    }
    let mut map = HashMap::new();
    for row in &cov.issues {
        let Some(k) = issue_key(&row.key) else {
            return CoverageState::Unavailable;
        };
        if map.contains_key(&k) {
            return CoverageState::Unavailable;
        }
        map.insert(k, row);
    }
    let issue_keys: HashSet<String> = snapshot
        .issues
        .iter()
        .filter_map(|i| issue_key(&i.key))
        .collect();
    if issue_keys.len() != map.len() || issue_keys.iter().any(|k| !map.contains_key(k)) {
        return CoverageState::Unavailable;
    }
    CoverageState::ByIssue(map)
}

fn row_core_covered(row: &CoverageIssueRow) -> bool {
    row.issue
        && row.authority
        && row.comments
        && row.blocked_by
        && row.blocking
        && row.timeline
        && row.context
        && row.execution
}

fn subject_covered(
    key: &str,
    outgoing: &HashMap<&str, Vec<&str>>,
    coverage: &CoverageState<'_>,
) -> bool {
    match coverage {
        CoverageState::ImplicitAll => true,
        CoverageState::Unavailable => false,
        CoverageState::ByIssue(map) => {
            let mut visited = HashSet::new();
            let mut todo = vec![key];
            while let Some(cur) = todo.pop() {
                if !visited.insert(cur) {
                    continue;
                }
                let Some(row) = map.get(cur) else {
                    return false;
                };
                if !row_core_covered(row) {
                    return false;
                }
                if let Some(nexts) = outgoing.get(cur) {
                    todo.extend(nexts.iter().copied());
                }
            }
            true
        }
    }
}

fn coverage_reasons(
    key: &str,
    outgoing: &HashMap<&str, Vec<&str>>,
    coverage: &CoverageState<'_>,
    snapshot: &DependencySnapshot,
) -> Vec<String> {
    match coverage {
        CoverageState::ImplicitAll => Vec::new(),
        CoverageState::Unavailable => {
            let scope_false = snapshot.coverage.as_ref().is_some_and(|c| !c.scope);
            vec![if scope_false {
                "Open issue index unavailable".to_string()
            } else {
                "Observation coverage unavailable".to_string()
            }]
        }
        CoverageState::ByIssue(map) => {
            let mut result = Vec::new();
            let mut seen = HashSet::new();
            let mut todo = vec![key];
            while let Some(cur) = todo.pop() {
                if !seen.insert(cur) {
                    continue;
                }
                let Some(row) = map.get(cur) else {
                    result.push(format!("Observation unavailable: issue {cur}"));
                    continue;
                };
                for (name, ok) in [
                    ("issue", row.issue),
                    ("authority", row.authority),
                    ("comments", row.comments),
                    ("blockedBy", row.blocked_by),
                    ("blocking", row.blocking),
                    ("timeline", row.timeline),
                    ("context", row.context),
                    ("execution", row.execution),
                ] {
                    if !ok {
                        result.push(format!("Observation unavailable: {name} {cur}"));
                    }
                }
                if let Some(nexts) = outgoing.get(cur) {
                    todo.extend(nexts.iter().copied());
                }
            }
            result
        }
    }
}

fn pdd_links(reviews: &[SnapshotReview]) -> (HashSet<String>, Vec<(String, String)>) {
    let mut written = HashSet::new();
    let mut confirmed = Vec::new();
    for r in reviews {
        if !r.issue.is_empty()
            && r.authority == "trusted"
            && r.intact
            && matches!(r.effects.as_str(), "pending" | "confirmed")
        {
            for d in &r.dependencies {
                if !d.key.is_empty() {
                    written.insert(format!("{}\n{}", r.issue, d.key));
                    if r.effects == "confirmed" {
                        confirmed.push((r.issue.clone(), d.key.clone()));
                    }
                }
            }
        }
    }
    (written, confirmed)
}

fn link_row(
    issue: &str,
    edges: &[SnapshotEdge],
    reviews: &[SnapshotReview],
    named: &[&str],
) -> RevisionRow {
    let own: HashSet<&str> = named.iter().copied().collect();
    let (written, confirmed) = pdd_links(reviews);
    let mut links: Vec<String> = Vec::new();
    for e in edges {
        if e.dependent == issue && !own.contains(e.blocker.as_str()) {
            links.push(format!("blocked-by {}", e.blocker));
        }
        if e.blocker == issue && !written.contains(&format!("{}\n{issue}", e.dependent)) {
            links.push(format!("blocking {}", e.dependent));
        }
    }
    for (dep, blk) in &confirmed {
        if blk == issue
            && !edges
                .iter()
                .any(|e| &e.dependent == dep && e.blocker == issue)
        {
            links.push(format!("blocking-removed {dep}"));
        }
    }
    links.sort();
    links.dedup();
    RevisionRow {
        key: format!("{issue}{LINKS_SUFFIX}"),
        revision: serde_json::to_string(&links).unwrap_or_else(|_| "[]".to_string()),
    }
}

fn saved_link_row(revision: &str, issue: &str, written: &HashSet<String>) -> String {
    let Ok(Value::Array(list)) = serde_json::from_str::<Value>(revision) else {
        return revision.to_string();
    };
    let mut kept: Vec<Value> = list
        .into_iter()
        .filter(|item| {
            !item.as_str().is_some_and(|s| {
                s.strip_prefix("blocking ")
                    .is_some_and(|rest| written.contains(&format!("{rest}\n{issue}")))
            })
        })
        .collect();
    kept.sort_by(|a, b| a.as_str().unwrap_or("").cmp(b.as_str().unwrap_or("")));
    serde_json::to_string(&kept).unwrap_or_else(|_| revision.to_string())
}

fn current_rows(
    head: &SnapshotReview,
    snapshot: &DependencySnapshot,
    issues: &HashMap<String, SnapshotIssue>,
    edges: &[SnapshotEdge],
    reviews: &[SnapshotReview],
) -> HashMap<String, String> {
    let mut current: HashMap<String, String> = HashMap::new();
    for row in &snapshot.inputs {
        current.insert(locator(&row.key), row.revision.clone());
    }
    for issue in issues.values() {
        if !issue.revision.is_empty() {
            current.insert(issue.key.clone(), issue.revision.clone());
        }
    }
    let named: Vec<&str> = head.dependencies.iter().map(|d| d.key.as_str()).collect();
    let lr = link_row(&head.issue, edges, reviews, &named);
    current.insert(lr.key, lr.revision);
    current
}

fn freshness_inputs(
    head: &SnapshotReview,
    snapshot: &DependencySnapshot,
    issues: &HashMap<String, SnapshotIssue>,
    edges: &[SnapshotEdge],
    reviews: &[SnapshotReview],
) -> (HashMap<String, String>, Vec<(String, String)>) {
    let current = current_rows(head, snapshot, issues, edges, reviews);
    let (written, _) = pdd_links(reviews);
    let links_key = format!("{}{LINKS_SUFFIX}", head.issue);
    let candidates: HashMap<&str, &str> = head
        .candidates
        .iter()
        .map(|c| (c.key.as_str(), c.revision.as_str()))
        .collect();
    let mut required: BTreeMap<String, String> = BTreeMap::new();
    for i in &head.inputs {
        let rev = if i.key == links_key {
            saved_link_row(&i.revision, &head.issue, &written)
        } else {
            i.revision.clone()
        };
        required.insert(i.key.clone(), rev);
    }
    for d in &head.dependencies {
        if !required.contains_key(&d.key) {
            if let Some(&rev) = candidates.get(d.key.as_str()) {
                required.insert(d.key.clone(), rev.to_string());
            }
        }
    }
    let deficits: Vec<(String, String)> = required
        .into_iter()
        .filter(|(k, rev)| current.get(k) != Some(rev))
        .collect();
    (current, deficits)
}

fn is_answered(head: &SnapshotReview, snapshot: &DependencySnapshot) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    if head.outcome != "question" {
        return false;
    }
    let re = RE.get_or_init(|| Regex::new(r"#issuecomment-[1-9][0-9]*$").expect("valid regex"));
    snapshot.inputs.iter().any(|r| {
        let loc = locator(&r.key);
        re.is_match(&loc)
            && coverage_issue_key(&loc).as_deref() == Some(head.issue.as_str())
            && !head.inputs.iter().any(|i| i.key == loc)
    })
}

fn named_link_removed(head: &SnapshotReview, edges: &[SnapshotEdge]) -> bool {
    head.outcome == "complete"
        && head.dependencies.iter().any(|d| {
            !edges
                .iter()
                .any(|e| e.dependent == head.issue && e.blocker == d.key)
        })
}

fn is_fresh(
    head: &SnapshotReview,
    snapshot: &DependencySnapshot,
    issues: &HashMap<String, SnapshotIssue>,
    edges: &[SnapshotEdge],
    reviews: &[SnapshotReview],
) -> bool {
    if named_link_removed(head, edges) || is_answered(head, snapshot) {
        return false;
    }
    let (current, deficits) = freshness_inputs(head, snapshot, issues, edges, reviews);
    let coverage = coverage_rows(snapshot);
    let head_repo = issue_repository(&head.issue);
    let impacts: Vec<&SnapshotImpact> = snapshot
        .impacts
        .iter()
        .filter(|i| {
            head_repo.is_some()
                && issue_repository(&i.host) == head_repo
                && i.authority != "outsider"
                && i.reviews.iter().any(|rid| rid == &head.id)
                && i.inputs
                    .iter()
                    .all(|r| current.get(&locator(&r.key)) == Some(&r.revision))
        })
        .collect();
    let is_trusted = |i: &&SnapshotImpact| {
        i.intact && (i.authority == "trusted" || (i.authority.is_empty() && i.trusted))
    };
    let is_affected = |i: &&SnapshotImpact| {
        i.affected
            .iter()
            .any(|k| issue_key(k).as_deref() == Some(head.issue.as_str()))
    };
    if impacts
        .iter()
        .any(|i| i.complete && is_trusted(i) && is_affected(i))
    {
        return false;
    }
    if !deficits.is_empty() && matches!(coverage, CoverageState::Unavailable) {
        return false;
    }
    for (key, _) in &deficits {
        let Some(cur_rev) = current.get(key) else {
            return false;
        };
        if let CoverageState::ByIssue(ref map) = coverage {
            if let Some(ic) = coverage_issue_key(key) {
                if !map.get(&ic).is_some_and(|r| r.review_impact) {
                    return false;
                }
            }
        }
        let covering: Vec<&SnapshotImpact> = impacts
            .iter()
            .copied()
            .filter(|i| {
                i.inputs
                    .iter()
                    .any(|r| locator(&r.key) == *key && &r.revision == cur_rev)
            })
            .collect();
        if covering.iter().any(|i| !is_trusted(i) || is_affected(i)) {
            return false;
        }
        if !covering.iter().any(|i| i.complete && is_trusted(i)) {
            return false;
        }
    }
    true
}

fn unique_ordered(items: Vec<String>) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for item in items {
        if seen.insert(item.clone()) {
            out.push(item);
        }
    }
    out
}

pub fn project_issue_graph(snapshot: &DependencySnapshot) -> Result<ProjectedGraph, String> {
    let obs = observations(snapshot)?;
    let coverage = coverage_rows(snapshot);

    let mut selected: HashMap<&str, ReviewSelection<'_>> = HashMap::new();
    for key in &obs.issue_order {
        let recs: Vec<&SnapshotReview> = obs.reviews.iter().filter(|r| r.issue == *key).collect();
        selected.insert(key.as_str(), select_review(&recs, false));
    }

    let mut outgoing: HashMap<&str, Vec<&str>> = HashMap::new();
    for key in &obs.issue_order {
        let blockers: Vec<&str> = obs
            .edges
            .iter()
            .filter(|e| e.dependent == *key)
            .map(|e| e.blocker.as_str())
            .collect();
        outgoing.insert(key.as_str(), blockers);
    }

    fn reaches_cycle<'a>(
        key: &'a str,
        outgoing: &HashMap<&'a str, Vec<&'a str>>,
        stack: &mut HashSet<&'a str>,
        done: &mut HashSet<&'a str>,
    ) -> bool {
        if stack.contains(key) {
            return true;
        }
        if done.contains(key) {
            return false;
        }
        stack.insert(key);
        if let Some(nexts) = outgoing.get(key) {
            for &next in nexts {
                if reaches_cycle(next, outgoing, stack, done) {
                    return true;
                }
            }
        }
        stack.remove(key);
        done.insert(key);
        false
    }

    let mut own_facts: HashMap<&str, Vec<ProjectedFact>> = HashMap::new();
    for key in &obs.issue_order {
        let issue = &obs.issues[key];
        let mut facts = Vec::new();
        for text in &issue.conditions {
            let prov = issue
                .condition_sources
                .as_ref()
                .and_then(|cs| cs.iter().find(|x| &x.text == text));
            facts.push(ProjectedFact {
                kind: "condition".to_string(),
                text: text.clone(),
                issue: key.clone(),
                source: prov
                    .map(|p| p.source.clone())
                    .unwrap_or_else(|| key.clone()),
                inputs: prov.map(|p| p.inputs.clone()).unwrap_or_else(|| {
                    vec![RevisionRow {
                        key: key.clone(),
                        revision: issue.revision.clone(),
                    }]
                }),
            });
        }
        if let Some(sel) = selected.get(key.as_str()) {
            for r in &sel.heads {
                let src = if !r.id.is_empty() && r.id.chars().all(|c| c.is_ascii_digit()) {
                    format!("{key}#issuecomment-{}", r.id)
                } else {
                    key.clone()
                };
                for q in &r.questions {
                    facts.push(ProjectedFact {
                        kind: "question".to_string(),
                        text: q.clone(),
                        issue: key.clone(),
                        source: src.clone(),
                        inputs: r.inputs.clone(),
                    });
                }
            }
        }
        own_facts.insert(key.as_str(), facts);
    }

    let graph_edges: Vec<ProjectedEdge> = obs
        .edges
        .iter()
        .map(|e| {
            let head = selected.get(e.dependent.as_str()).and_then(|s| s.head);
            if let Some(h) = head {
                if is_fresh(h, snapshot, &obs.issues, &obs.edges, &obs.reviews) {
                    if let Some(dep) = h.dependencies.iter().find(|d| d.key == e.blocker) {
                        return ProjectedEdge {
                            dependent: e.dependent.clone(),
                            blocker: e.blocker.clone(),
                            reason: dep.reason.clone(),
                            evidence: dep.evidence.clone(),
                        };
                    }
                }
            }
            let dep_recs: Vec<&SnapshotReview> = obs
                .reviews
                .iter()
                .filter(|r| r.issue == e.dependent)
                .collect();
            let observed = select_review(&dep_recs, true).head;
            if let Some(obs_head) = observed {
                let (_, deficits) =
                    freshness_inputs(obs_head, snapshot, &obs.issues, &obs.edges, &obs.reviews);
                let changed: HashSet<&str> = deficits.iter().map(|(k, _)| k.as_str()).collect();
                if obs_head
                    .inputs
                    .iter()
                    .all(|i| !changed.contains(i.key.as_str()))
                {
                    if let Some(dep) = obs_head.dependencies.iter().find(|d| d.key == e.blocker) {
                        return ProjectedEdge {
                            dependent: e.dependent.clone(),
                            blocker: e.blocker.clone(),
                            reason: format!("Unverified saved reason: {}", dep.reason),
                            evidence: dep.evidence.clone(),
                        };
                    }
                }
            }
            ProjectedEdge {
                dependent: e.dependent.clone(),
                blocker: e.blocker.clone(),
                reason: "GitHub dependency; no saved reason".to_string(),
                evidence: Vec::new(),
            }
        })
        .collect();

    let mut base_inputs: HashSet<String> =
        snapshot.inputs.iter().map(|r| locator(&r.key)).collect();
    for k in &obs.issue_order {
        base_inputs.insert(k.clone());
    }

    let mut nodes = Vec::with_capacity(obs.issue_order.len());
    for key in &obs.issue_order {
        let issue = &obs.issues[key];
        let sel = &selected[key.as_str()];
        let head = sel.head;
        let blockers = &outgoing[key.as_str()];
        let mut reasons: Vec<String> = Vec::new();
        let mut covered = subject_covered(key.as_str(), &outgoing, &coverage);
        let links_k = format!("{key}{LINKS_SUFFIX}");
        if let Some(h) = head {
            if h.inputs.iter().any(|row| {
                let loc = locator(&row.key);
                loc != links_k && !base_inputs.contains(&loc)
            }) {
                reasons.push("Required context unavailable".to_string());
                reasons.push(format!("Observation unavailable: context {key}"));
                covered = false;
            }
        }

        let review = head.map(|h| h.id.clone()).unwrap_or_default();
        let review_state = match head {
            None => sel.state.to_string(),
            Some(h) => {
                if !is_fresh(h, snapshot, &obs.issues, &obs.edges, &obs.reviews)
                    || (h.outcome == "pending" && h.effects != "pending")
                {
                    "stale".to_string()
                } else if h.outcome == "complete" {
                    "current".to_string()
                } else {
                    h.outcome.clone()
                }
            }
        };
        let human_change = head.is_some_and(|h| named_link_removed(h, &obs.edges));
        let rev_reason = match review_state.as_str() {
            "unchecked" => Some("Unchecked"),
            "stale" => Some("Stale review"),
            "question" => Some("Review question"),
            "pending" => Some("Pending effects"),
            "unverified" => Some("Unverified review"),
            "conflict" => Some("Conflicting reviews"),
            _ => None,
        };
        if let Some(rr) = rev_reason {
            reasons.push(rr.to_string());
        }
        if human_change {
            reasons.push("Human dependency change".to_string());
        }
        if !snapshot.complete {
            reasons.push("Incomplete sync".to_string());
        }
        if !covered {
            reasons.push("Incomplete relevant observations".to_string());
            reasons.extend(coverage_reasons(
                key.as_str(),
                &outgoing,
                &coverage,
                snapshot,
            ));
        }
        if let (Some(h), CoverageState::ByIssue(ref map)) = (head, &coverage) {
            if review_state == "stale" {
                let (_, deficits) =
                    freshness_inputs(h, snapshot, &obs.issues, &obs.edges, &obs.reviews);
                if let Some(ic) = deficits.iter().find_map(|(cand, _)| {
                    let i = coverage_issue_key(cand)?;
                    (!map.get(&i).is_some_and(|r| r.review_impact)).then_some(i)
                }) {
                    reasons.push(format!("Impact discovery unavailable: {key}"));
                    reasons.push(format!("Observation unavailable: comments {ic}"));
                }
            }
        }

        let mut facts = own_facts[key.as_str()].clone();
        let mut visited_facts = HashSet::new();
        visited_facts.insert(key.as_str());
        let mut fact_stack: Vec<&str> = blockers.clone();
        while let Some(b) = fact_stack.pop() {
            if !visited_facts.insert(b) {
                continue;
            }
            if let Some(bf) = own_facts.get(b) {
                facts.extend(bf.iter().cloned());
            }
            if let Some(nexts) = outgoing.get(b) {
                fact_stack.extend(nexts.iter().copied());
            }
        }

        let mut dep_state = if covered { "clear" } else { "unknown" };
        for &b in blockers {
            let blocker = &obs.issues[b];
            if blocker.state == "unknown" {
                dep_state = "unknown";
                reasons.push("Unknown prerequisite".to_string());
            } else if blocker.state != "completed" || !own_facts[b].is_empty() {
                if dep_state != "unknown" {
                    dep_state = "waiting";
                }
                if blocker.state == "open" {
                    reasons.push("Open prerequisite".to_string());
                }
                if blocker.state == "not_planned" {
                    reasons.push("Prerequisite not planned".to_string());
                }
            }
        }
        if !facts.is_empty() {
            reasons.push("Required condition".to_string());
        }
        if reaches_cycle(
            key.as_str(),
            &outgoing,
            &mut HashSet::new(),
            &mut HashSet::new(),
        ) {
            dep_state = "cycle";
            reasons.push("Dependency cycle".to_string());
        }
        if issue.authority != "trusted" {
            reasons.push("Untrusted issue".to_string());
        }
        if issue.state == "completed" {
            reasons.push("Issue completed".to_string());
        }
        if issue.state == "not_planned" {
            reasons.push("Issue not planned".to_string());
        }

        let notes: Vec<String> = issue
            .holds
            .iter()
            .filter(|h| h.starts_with("Expired claim"))
            .cloned()
            .collect();
        let holds: Vec<String> = issue
            .holds
            .iter()
            .filter(|h| h.as_str() != "Open PR" && !notes.contains(*h))
            .cloned()
            .collect();
        reasons.extend(holds.iter().cloned());
        reasons.extend(notes);
        if graph_edges
            .iter()
            .any(|e| e.dependent == *key && e.reason == "GitHub dependency; no saved reason")
        {
            reasons.push("GitHub dependency; no saved reason".to_string());
        }
        let execution_state = if issue.execution == "running" {
            "running".to_string()
        } else if !holds.is_empty() {
            "held".to_string()
        } else {
            issue.execution.clone()
        };
        let assignees_known = issue
            .assignees
            .as_ref()
            .is_some_and(|list| list.iter().all(|n| !n.trim().is_empty()));
        let unassigned = assignees_known && issue.assignees.as_ref().is_some_and(Vec::is_empty);
        if !assignees_known {
            reasons.push("Assignees unknown".to_string());
        } else if !unassigned {
            reasons.push("Assigned".to_string());
        }

        let eligible = issue.state == "open"
            && review_state == "current"
            && dep_state == "clear"
            && issue.authority == "trusted"
            && execution_state == "idle"
            && holds.is_empty()
            && unassigned
            && own_facts[key.as_str()].is_empty()
            && covered;

        nodes.push(ProjectedNode {
            key: key.clone(),
            title: issue.title.clone(),
            review_state,
            dependency_state: dep_state.to_string(),
            execution_state,
            eligible,
            reasons: unique_ordered(reasons),
            blockers: blockers.iter().map(|b| (*b).to_string()).collect(),
            review,
            native_state: issue.state.clone(),
            facts,
        });
    }

    Ok(ProjectedGraph {
        repository: snapshot.repository.clone(),
        captured_at: snapshot.captured_at.clone(),
        complete: snapshot.complete,
        nodes,
        edges: graph_edges,
        groups: Vec::new(),
    })
}

pub fn dependency_links(
    snapshot: &DependencySnapshot,
    issue: &str,
    dependencies: &[String],
) -> Result<(RevisionRow, Vec<String>), String> {
    let obs = observations(snapshot)?;
    let key = issue_key(issue).ok_or_else(|| "invalid-snapshot".to_string())?;
    let linked: HashSet<&str> = obs
        .edges
        .iter()
        .filter(|e| e.dependent == key)
        .map(|e| e.blocker.as_str())
        .collect();
    let mut removed = Vec::new();
    let mut seen_rem = HashSet::new();
    for r in &obs.reviews {
        if r.issue == key && r.authority == "trusted" && r.intact && r.effects == "confirmed" {
            for d in &r.dependencies {
                if !d.key.is_empty()
                    && !linked.contains(d.key.as_str())
                    && seen_rem.insert(d.key.clone())
                {
                    removed.push(d.key.clone());
                }
            }
        }
    }
    let dep_keys: Vec<String> = dependencies.iter().filter_map(|d| issue_key(d)).collect();
    let dep_refs: Vec<&str> = dep_keys.iter().map(String::as_str).collect();
    let row = link_row(&key, &obs.edges, &obs.reviews, &dep_refs);
    Ok((row, removed))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyChangeVerdict {
    pub allowed: bool,
    pub reason: &'static str,
}

pub fn validate_dependency_change(
    snapshot: &DependencySnapshot,
    dependent: &str,
    blocker: &str,
) -> Result<DependencyChangeVerdict, String> {
    let d = issue_key(dependent);
    let b = issue_key(blocker);
    let obs = observations(snapshot)?;
    let res = |reason: &'static str| DependencyChangeVerdict {
        allowed: reason == "ok",
        reason,
    };
    if d.is_some() && d == b {
        return Ok(res("self"));
    }
    let (Some(d), Some(b)) = (d, b) else {
        return Ok(res("unknown"));
    };
    if obs.edges.iter().any(|e| e.dependent == d && e.blocker == b) {
        return Ok(res("duplicate"));
    }
    let mut outgoing: HashMap<&str, Vec<&str>> = HashMap::new();
    for key in &obs.issue_order {
        let blks: Vec<&str> = obs
            .edges
            .iter()
            .filter(|e| e.dependent == *key)
            .map(|e| e.blocker.as_str())
            .collect();
        outgoing.insert(key.as_str(), blks);
    }
    let coverage = coverage_rows(snapshot);
    let d_known = obs.issues.get(&d).is_some_and(|i| i.state != "unknown");
    let b_known = obs.issues.get(&b).is_some_and(|i| i.state != "unknown");
    if !d_known
        || !b_known
        || !subject_covered(&d, &outgoing, &coverage)
        || !subject_covered(&b, &outgoing, &coverage)
    {
        return Ok(res("unknown"));
    }

    let mut seen: HashSet<&str> = HashSet::new();
    let mut stack: Vec<&str> = vec![b.as_str()];
    let mut unknown = false;
    let mut cycle = false;
    while let Some(k) = stack.pop() {
        if k == d.as_str() {
            cycle = true;
            continue;
        }
        if !seen.insert(k) {
            continue;
        }
        if !obs.issues.get(k).is_some_and(|i| i.state != "unknown") {
            unknown = true;
        }
        for e in &obs.edges {
            if e.dependent == k {
                stack.push(e.blocker.as_str());
            }
        }
    }
    Ok(res(if unknown {
        "unknown"
    } else if cycle {
        "cycle"
    } else {
        "ok"
    }))
}

pub fn would_create_cycle(edges: &[SnapshotEdge], dependent: &str, blocker: &str) -> bool {
    if dependent.is_empty() || blocker.is_empty() {
        return false;
    }
    if dependent == blocker {
        return true;
    }
    let mut outgoing: HashMap<&str, Vec<&str>> = HashMap::new();
    for e in edges {
        outgoing
            .entry(e.dependent.as_str())
            .or_default()
            .push(e.blocker.as_str());
    }
    let mut seen = HashSet::new();
    let mut stack = vec![blocker];
    while let Some(cur) = stack.pop() {
        if cur == dependent {
            return true;
        }
        if !seen.insert(cur) {
            continue;
        }
        if let Some(nexts) = outgoing.get(cur) {
            stack.extend(nexts.iter().copied());
        }
    }
    false
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TopologicalWaves {
    pub waves: Vec<Vec<String>>,
    pub cyclic: Vec<String>,
}

pub fn topological_waves(keys: &[String], edges: &[SnapshotEdge]) -> TopologicalWaves {
    let mut list: Vec<String> = Vec::new();
    let mut seen = HashSet::new();
    for k in keys {
        if seen.insert(k.clone()) {
            list.push(k.clone());
        }
    }
    let key_set: HashSet<&str> = list.iter().map(String::as_str).collect();
    let mut prereqs: HashMap<&str, HashSet<&str>> =
        list.iter().map(|k| (k.as_str(), HashSet::new())).collect();
    for e in edges {
        if key_set.contains(e.dependent.as_str())
            && key_set.contains(e.blocker.as_str())
            && e.dependent != e.blocker
        {
            if let Some(set) = prereqs.get_mut(e.dependent.as_str()) {
                set.insert(e.blocker.as_str());
            }
        }
    }
    let mut placed: HashSet<String> = HashSet::new();
    let mut waves = Vec::new();
    while placed.len() < list.len() {
        let wave: Vec<String> = list
            .iter()
            .filter(|k| {
                !placed.contains(*k)
                    && prereqs
                        .get(k.as_str())
                        .is_none_or(|ps| ps.iter().all(|b| placed.contains(*b)))
            })
            .cloned()
            .collect();
        if wave.is_empty() {
            break;
        }
        for k in &wave {
            placed.insert(k.clone());
        }
        waves.push(wave);
    }
    let cyclic: Vec<String> = list.into_iter().filter(|k| !placed.contains(k)).collect();
    TopologicalWaves { waves, cyclic }
}
