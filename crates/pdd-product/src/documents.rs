use pdd_core::markdown::{
    clean, csv, find_section_lines, is_separator_row, table_cells, SectionBlock,
    SHARED_SURFACE_COLS,
};
use pdd_lint::plan_audit::{
    parse_plan_boundary_operations, parse_plan_prompts, PlanBoundaryOp, PlanPart, PlanPromptRef,
};
use regex::Regex;
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::OnceLock;

const THROUGH_VALUES: &[&str] = &["prompt-pr", "code"];

fn expected_columns(section: &str) -> &'static [&'static str] {
    match section {
        "Parts" => &["Part", "Folder", "What it is"],
        "Stories" => &["Id", "Part", "Story", "Tag"],
        "Journeys" => &["Id", "Journey", "Stories"],
        "Questions" => &["Id", "Question", "Recommendation", "Example", "Answer"],
        "Runs" => &["Run", "Part", "Slice", "Stories", "Needs"],
        "Boundaries" => &["From", "To", "What crosses", "Contract"],
        _ => &[],
    }
}

fn unwrap_heading_token(raw: &str) -> String {
    let mut s = raw.trim().to_string();
    for _ in 0..3 {
        let prev = s.clone();
        if let Some(inner) = s.strip_prefix("**").and_then(|v| v.strip_suffix("**")) {
            if !inner.contains('*') {
                s = inner.trim().to_string();
            }
        }
        if let Some(inner) = s.strip_prefix('`').and_then(|v| v.strip_suffix('`')) {
            if !inner.contains('`') {
                s = inner.trim().to_string();
            }
        }
        while s.ends_with(':') || s.ends_with('—') || s.ends_with('–') || s.ends_with(',') {
            s.pop();
            s = s.trim().to_string();
        }
        if s == prev {
            break;
        }
    }
    s
}

type SectionRowsResult = (
    Option<Vec<String>>,
    Vec<BTreeMap<String, String>>,
    Option<SectionBlock>,
);

fn rows_with_meta(
    text: &str,
    section: &str,
    file: &str,
    required: bool,
) -> Result<SectionRowsResult, String> {
    let (heading, rows, sec) = rows_with_lines(text, section, file, required)?;
    let rows = rows.into_iter().map(|(_, row)| row).collect();
    Ok((heading, rows, sec))
}

type SectionRowsWithLines = (
    Option<Vec<String>>,
    Vec<(usize, BTreeMap<String, String>)>,
    Option<SectionBlock>,
);

/// Like `rows_with_meta`, keeping the 1-based file line of each data row.
fn rows_with_lines(
    text: &str,
    section: &str,
    file: &str,
    required: bool,
) -> Result<SectionRowsWithLines, String> {
    let Some(sec) = find_section_lines(text, section, false) else {
        return Ok((None, Vec::new(), None));
    };
    let mut table: Vec<(usize, Vec<String>)> = sec
        .lines()
        .iter()
        .filter(|l| l.text().trim_start().starts_with('|'))
        .map(|l| (l.line_no(), table_cells(l.text())))
        .collect();
    if table.is_empty() {
        return Ok((None, Vec::new(), Some(sec)));
    }
    let (_, heading) = table.remove(0);
    if required {
        for col in expected_columns(section) {
            if !heading.iter().any(|h| h == col) {
                return Err(format!("{file}: {section} is missing column {col}."));
            }
        }
    }
    let mut out = Vec::new();
    for (line, cells) in table {
        if is_separator_row(&cells) {
            continue;
        }
        let mut map = BTreeMap::new();
        for (i, col) in heading.iter().enumerate() {
            map.insert(col.clone(), cells.get(i).cloned().unwrap_or_default());
        }
        out.push((line, map));
    }
    Ok((Some(heading), out, Some(sec)))
}

fn check_duplicates<'a>(
    keys: impl IntoIterator<Item = &'a str>,
    label: &str,
    file: &str,
) -> Result<(), String> {
    let mut seen = HashSet::new();
    for k in keys {
        if k.is_empty() || !seen.insert(k) {
            return Err(format!("{file}: duplicate or empty {label} {k}."));
        }
    }
    Ok(())
}

fn preamble_of(plan: &str) -> &str {
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    let re = H2_RE.get_or_init(|| Regex::new(r"(?m)^##\s+").expect("valid regex"));
    match re.find(plan) {
        Some(m) => &plan[..m.start()],
        None => plan,
    }
}

fn parse_plan_through(plan: &str) -> Result<Option<String>, String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"(?im)^Through:[ \t]*(.*)$").expect("valid regex"));
    let pre = preamble_of(plan);
    let matches: Vec<_> = re.captures_iter(pre).collect();
    if matches.is_empty() {
        return Ok(None);
    }
    if matches.len() > 1 {
        return Err("product/plan.md: duplicate Through declaration.".to_string());
    }
    let raw = matches[0][1].split_whitespace().next().unwrap_or("");
    let token = clean(raw).to_ascii_lowercase();
    if !THROUGH_VALUES.contains(&token.as_str()) {
        let shown = if token.is_empty() { "(empty)" } else { &token };
        return Err(format!(
            "product/plan.md: invalid Through value {shown}; use prompt-pr or code."
        ));
    }
    Ok(Some(token))
}

fn parse_plan_base(plan: &str) -> Result<Option<String>, String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"(?im)^Base:[ \t]*(.*)$").expect("valid regex"));
    let pre = preamble_of(plan);
    let matches: Vec<_> = re.captures_iter(pre).collect();
    if matches.is_empty() {
        return Ok(None);
    }
    if matches.len() > 1 {
        return Err("product/plan.md: duplicate Base declaration.".to_string());
    }
    let raw = matches[0][1].split_whitespace().next().unwrap_or("");
    let token = clean(raw);
    Ok((!token.is_empty()).then_some(token))
}

fn parse_plan_issue(plan: &str) -> Option<u64> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re =
        RE.get_or_init(|| Regex::new(r"(?im)^Issue:[ \t]*#?([1-9][0-9]*)\b").expect("valid regex"));
    let pre = preamble_of(plan);
    re.captures(pre)
        .and_then(|c| c[1].parse::<u64>().ok())
        .filter(|&n| n > 0)
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductPart {
    pub part: String,
    pub folder: String,
    pub description: String,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductStory {
    pub id: String,
    pub part: String,
    pub story: String,
    pub tag: String,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductJourney {
    pub id: String,
    pub journey: String,
    pub stories: Vec<String>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductRule {
    pub id: String,
    pub owner: String,
    pub rule: String,
    #[serde(rename = "verifiedBy")]
    pub verified_by: String,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductRun {
    pub run: String,
    pub part: String,
    pub slice: String,
    pub stories: Vec<String>,
    pub needs: Vec<String>,
    #[serde(rename = "sharedSurfaces", skip_serializing_if = "Vec::is_empty")]
    pub shared_surfaces: Vec<String>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductPromptEntry {
    pub path: String,
    pub part: String,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductBoundary {
    pub from: String,
    pub to: String,
    pub what_crosses: String,
    pub contract: String,
    /// 1-based line of the row in `product/plan.md`.
    #[serde(skip)]
    pub line: usize,
}

/// Read `product/map.md` `## Parts` in file order. A missing section gives no parts.
pub fn parse_product_parts(map_text: &str) -> Result<Vec<ProductPart>, String> {
    let (_, rows, _) = rows_with_meta(map_text, "Parts", "product/map.md", true)?;
    Ok(rows
        .into_iter()
        .map(|r| ProductPart {
            part: r.get("Part").cloned().unwrap_or_default(),
            folder: r.get("Folder").cloned().unwrap_or_default(),
            description: r.get("What it is").cloned().unwrap_or_default(),
        })
        .collect())
}

/// Read the 4-column `product/plan.md` `## Boundaries` table in file order.
pub fn parse_product_boundaries(plan_text: &str) -> Result<Vec<ProductBoundary>, String> {
    let (_, rows, _) = rows_with_lines(plan_text, "Boundaries", "product/plan.md", true)?;
    Ok(rows
        .into_iter()
        .map(|(line, r)| ProductBoundary {
            from: r.get("From").cloned().unwrap_or_default(),
            to: r.get("To").cloned().unwrap_or_default(),
            what_crosses: r.get("What crosses").cloned().unwrap_or_default(),
            contract: r.get("Contract").cloned().unwrap_or_default(),
            line,
        })
        .collect())
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ProductWave {
    pub wave: usize,
    pub runs: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cyclic: Option<bool>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProductModel {
    pub name: String,
    pub size: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub through: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub issue: Option<u64>,
    pub parts: Vec<ProductPart>,
    pub stories: Vec<ProductStory>,
    pub journeys: Vec<ProductJourney>,
    pub runs: Vec<ProductRun>,
    pub questions: Vec<String>,
    #[serde(rename = "rulesToCheck", skip_serializing_if = "Vec::is_empty")]
    pub rules_to_check: Vec<ProductRule>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub prompts: Vec<ProductPromptEntry>,
}

#[derive(Debug, Clone)]
pub struct ParsedProductDocuments {
    pub product: ProductModel,
    pub boundaries: Vec<ProductBoundary>,
    pub prompts: Vec<PlanPromptRef>,
    pub boundary_operations: Vec<PlanBoundaryOp>,
}

fn parse_rules_to_check(map_text: &str) -> Result<Vec<ProductRule>, String> {
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static SUBHEAD_RE: OnceLock<Regex> = OnceLock::new();
    let bullet_re =
        BULLET_RE.get_or_init(|| Regex::new(r"^(?:[-*+]|\d+[.)])\s+(.+)$").expect("valid regex"));
    let subhead_re = SUBHEAD_RE.get_or_init(|| Regex::new(r"^#{3,6}\s+").expect("valid regex"));

    let Some(sec) = find_section_lines(map_text, "Rules to check", true) else {
        return Ok(Vec::new());
    };

    let mut tables: Vec<Vec<Vec<String>>> = Vec::new();
    let mut current: Vec<Vec<String>> = Vec::new();
    for item in sec.lines() {
        if item.text().trim_start().starts_with('|') {
            current.push(table_cells(item.text()));
        } else if !current.is_empty() {
            tables.push(std::mem::take(&mut current));
        }
    }
    if !current.is_empty() {
        tables.push(current);
    }

    if !tables.is_empty() {
        let find_col = |heading: &[String], names: &[&str]| -> Option<usize> {
            heading
                .iter()
                .position(|c| names.contains(&c.to_ascii_lowercase().as_str()))
        };
        let parse_cols = |heading: &[String]| {
            (
                find_col(heading, &["id"]),
                find_col(heading, &["owner"]),
                find_col(heading, &["rule"]),
                find_col(heading, &["verified by", "verified_by", "verified"]),
            )
        };
        let mut rules = Vec::new();
        for block in tables {
            let (mut id_i, mut owner_i, mut rule_i, mut ver_i) = parse_cols(&block[0]);
            let Some(mut id_idx) = id_i else {
                return Err("product/map.md: Rules to check is missing column Id.".to_string());
            };
            let Some(mut owner_idx) = owner_i else {
                return Err("product/map.md: Rules to check is missing column Owner.".to_string());
            };
            let Some(mut rule_idx) = rule_i else {
                return Err("product/map.md: Rules to check is missing column Rule.".to_string());
            };
            let Some(mut ver_idx) = ver_i else {
                return Err(
                    "product/map.md: Rules to check is missing column Verified By.".to_string(),
                );
            };
            for i in 1..block.len() {
                let cells = &block[i];
                if is_separator_row(cells) {
                    continue;
                }
                if i + 1 < block.len() && is_separator_row(&block[i + 1]) {
                    (id_i, owner_i, rule_i, ver_i) = parse_cols(cells);
                    if let (Some(a), Some(b), Some(c), Some(d)) = (id_i, owner_i, rule_i, ver_i) {
                        id_idx = a;
                        owner_idx = b;
                        rule_idx = c;
                        ver_idx = d;
                        continue;
                    }
                }
                let raw_ver = cells.get(ver_idx).cloned().unwrap_or_default();
                rules.push(ProductRule {
                    id: cells.get(id_idx).cloned().unwrap_or_default(),
                    owner: cells.get(owner_idx).cloned().unwrap_or_default(),
                    rule: cells.get(rule_idx).cloned().unwrap_or_default(),
                    verified_by: if raw_ver == "-" {
                        String::new()
                    } else {
                        raw_ver
                    },
                });
            }
        }
        check_duplicates(rules.iter().map(|r| r.id.as_str()), "id", "product/map.md")?;
        for entry in &rules {
            if entry.id == "-" {
                return Err("product/map.md: Rules to check row has invalid Id -.".to_string());
            }
            let owners: Vec<String> = csv(&entry.owner).into_iter().filter(|o| o != "-").collect();
            if entry.owner.is_empty() || entry.owner == "-" || owners.is_empty() {
                return Err(format!(
                    "product/map.md: Rules to check row {} is missing Owner.",
                    entry.id
                ));
            }
            if entry.rule.is_empty() || entry.rule == "-" {
                return Err(format!(
                    "product/map.md: Rules to check row {} is missing Rule.",
                    entry.id
                ));
            }
        }
        return Ok(rules);
    }

    let mut bullet_rules = Vec::new();
    let mut prose_rules = Vec::new();
    for item in sec.lines() {
        let trimmed = item.text().trim();
        if trimmed.is_empty() || subhead_re.is_match(trimmed) {
            continue;
        }
        if let Some(caps) = bullet_re.captures(trimmed) {
            let text = clean(&caps[1]);
            if !text.is_empty()
                && text != "-"
                && !text.eq_ignore_ascii_case("none")
                && !text.eq_ignore_ascii_case("none.")
            {
                bullet_rules.push(ProductRule {
                    id: String::new(),
                    owner: "all".to_string(),
                    rule: text,
                    verified_by: String::new(),
                });
            }
        } else if trimmed != "-"
            && !trimmed.eq_ignore_ascii_case("none")
            && !trimmed.eq_ignore_ascii_case("none.")
        {
            prose_rules.push(ProductRule {
                id: String::new(),
                owner: "all".to_string(),
                rule: clean(trimmed),
                verified_by: String::new(),
            });
        }
    }
    Ok(if !bullet_rules.is_empty() {
        bullet_rules
    } else {
        prose_rules
    })
}

fn parse_shared_surface_run_lines(
    run_section: Option<&SectionBlock>,
    run_names: &HashSet<String>,
) -> Result<HashMap<String, Vec<String>>, String> {
    static SUB_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_PREFIX_RE: OnceLock<Regex> = OnceLock::new();
    static PAREN_RE: OnceLock<Regex> = OnceLock::new();
    static PREFIXED_RE: OnceLock<Regex> = OnceLock::new();
    static PLAIN_RE: OnceLock<Regex> = OnceLock::new();

    let Some(sec) = run_section else {
        return Ok(HashMap::new());
    };
    let sub_re = SUB_RE.get_or_init(|| Regex::new(r"^#{3,6}[ \t]+(.+)$").expect("valid regex"));
    let bullet_re =
        BULLET_PREFIX_RE.get_or_init(|| Regex::new(r"^(?:[-*+]|\d+[.)])[ \t]+").expect("valid"));
    let paren_re = PAREN_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:\*\*)?(?:Shared[ \t]+surfaces?|Also[ \t]+updates)[ \t]*\(([^()\r\n]+)\)(?:\*\*)?[ \t]*:[ \t]*(.*)$")
            .expect("valid regex")
    });
    let prefixed_re = PREFIXED_RE.get_or_init(|| {
        Regex::new(r"(?i)^([*`]{0,3}[A-Za-z0-9._-]+[*`]{0,3})[ \t]*:[ \t]*(?:\*\*)?(?:Shared[ \t]+surfaces?|Also[ \t]+updates)(?:\*\*)?[ \t]*:[ \t]*(.*)$")
            .expect("valid regex")
    });
    let plain_re = PLAIN_RE.get_or_init(|| {
        Regex::new(
            r"(?i)^(?:\*\*)?(?:Shared[ \t]+surfaces?|Also[ \t]+updates)(?:\*\*)?[ \t]*:[ \t]*(.*)$",
        )
        .expect("valid regex")
    });

    fn strip_leading_bold(s: &str) -> &str {
        s.trim_start_matches('*').trim_start()
    }
    let mut per_run: HashMap<String, Vec<String>> = HashMap::new();
    let mut current_run: Option<String> = None;

    for item in sec.lines() {
        let trimmed = item.text().trim();
        if trimmed.is_empty() || item.text().trim_start().starts_with('|') {
            continue;
        }
        if let Some(caps) = sub_re.captures(trimmed) {
            let first = caps[1].split_whitespace().next().unwrap_or("");
            let unwrapped = unwrap_heading_token(first);
            let head = unwrapped
                .split([':', '(', '—', '–', ','])
                .next()
                .unwrap_or("");
            let cand = unwrap_heading_token(head);
            current_run = run_names.contains(&cand).then_some(cand);
            continue;
        }
        let line = bullet_re.replace(trimmed, "");
        if let Some(caps) = paren_re.captures(&line) {
            let rn = unwrap_heading_token(&caps[1]);
            if !run_names.contains(&rn) {
                return Err(format!("product/plan.md: unknown run {rn}."));
            }
            per_run
                .entry(rn)
                .or_default()
                .extend(csv(strip_leading_bold(&caps[2])));
            continue;
        }
        if let Some(caps) = prefixed_re.captures(&line) {
            let rn = unwrap_heading_token(&caps[1]);
            if !run_names.contains(&rn) {
                return Err(format!("product/plan.md: unknown run {rn}."));
            }
            per_run
                .entry(rn)
                .or_default()
                .extend(csv(strip_leading_bold(&caps[2])));
            continue;
        }
        if let Some(caps) = plain_re.captures(&line) {
            if let Some(ref rn) = current_run {
                per_run
                    .entry(rn.clone())
                    .or_default()
                    .extend(csv(strip_leading_bold(&caps[1])));
            }
        }
    }
    Ok(per_run)
}

pub fn compute_product_waves(runs: &[ProductRun]) -> Vec<ProductWave> {
    let names: HashSet<&str> = runs.iter().map(|r| r.run.as_str()).collect();
    let mut placed: HashSet<&str> = HashSet::new();
    let mut waves = Vec::new();
    while placed.len() < runs.len() {
        let wave_runs: Vec<String> = runs
            .iter()
            .filter(|r| {
                !placed.contains(r.run.as_str())
                    && r.needs
                        .iter()
                        .filter(|n| n.as_str() != "plan PR" && names.contains(n.as_str()))
                        .all(|n| placed.contains(n.as_str()))
            })
            .map(|r| r.run.clone())
            .collect();
        if wave_runs.is_empty() {
            break;
        }
        for r in &wave_runs {
            if let Some(run_ref) = runs.iter().find(|x| &x.run == r) {
                placed.insert(run_ref.run.as_str());
            }
        }
        waves.push(ProductWave {
            wave: waves.len() + 1,
            runs: wave_runs,
            cyclic: None,
        });
    }
    let cyclic: Vec<String> = runs
        .iter()
        .filter(|r| !placed.contains(r.run.as_str()))
        .map(|r| r.run.clone())
        .collect();
    if !cyclic.is_empty() {
        waves.push(ProductWave {
            wave: waves.len() + 1,
            runs: cyclic,
            cyclic: Some(true),
        });
    }
    waves
}

pub fn parse_product_documents(
    map_text: &str,
    plan_text: &str,
) -> Result<ParsedProductDocuments, String> {
    static NAME_RE: OnceLock<Regex> = OnceLock::new();
    static SIZE_RE: OnceLock<Regex> = OnceLock::new();
    let name_re =
        NAME_RE.get_or_init(|| Regex::new(r"(?m)^#\s+(.+?)(?::\s*map)?\s*$").expect("valid regex"));
    let size_re = SIZE_RE
        .get_or_init(|| Regex::new(r"(?im)^Size:\s*(small|medium|large)\b").expect("valid regex"));

    let name = name_re
        .captures(map_text)
        .and_then(|c| c.get(1))
        .map(|m| m.as_str().trim().to_string())
        .filter(|s| !s.is_empty());
    let size = size_re
        .captures(map_text)
        .and_then(|c| c.get(1))
        .map(|m| m.as_str().to_ascii_lowercase());
    let (Some(name), Some(size)) = (name, size) else {
        return Err("product/map.md: name or Size is missing.".to_string());
    };

    let through = parse_plan_through(plan_text)?;
    let base = parse_plan_base(plan_text)?;
    let plan_issue = parse_plan_issue(plan_text);

    let parts = parse_product_parts(map_text)?;
    let (_, story_rows, _) = rows_with_meta(map_text, "Stories", "product/map.md", true)?;
    let (_, journey_rows, _) = rows_with_meta(map_text, "Journeys", "product/map.md", true)?;
    let (_, question_rows, _) = rows_with_meta(map_text, "Questions", "product/map.md", true)?;

    let stories: Vec<ProductStory> = story_rows
        .into_iter()
        .map(|r| ProductStory {
            id: r.get("Id").cloned().unwrap_or_default(),
            part: r.get("Part").cloned().unwrap_or_default(),
            story: r.get("Story").cloned().unwrap_or_default(),
            tag: r.get("Tag").cloned().unwrap_or_default(),
        })
        .collect();
    let journeys: Vec<ProductJourney> = journey_rows
        .into_iter()
        .map(|r| ProductJourney {
            id: r.get("Id").cloned().unwrap_or_default(),
            journey: r.get("Journey").cloned().unwrap_or_default(),
            stories: csv(r.get("Stories").map(String::as_str).unwrap_or("")),
        })
        .collect();
    let rules_to_check = parse_rules_to_check(map_text)?;

    check_duplicates(
        parts.iter().map(|p| p.part.as_str()),
        "part",
        "product/map.md",
    )?;
    check_duplicates(
        stories.iter().map(|s| s.id.as_str()),
        "id",
        "product/map.md",
    )?;
    check_duplicates(
        journeys.iter().map(|j| j.id.as_str()),
        "id",
        "product/map.md",
    )?;

    for story in &stories {
        if !parts.iter().any(|p| p.part == story.part) {
            return Err(format!("product/map.md: unknown part {}.", story.part));
        }
    }
    for journey in &journeys {
        for id in &journey.stories {
            if !stories.iter().any(|s| &s.id == id) {
                return Err(format!("product/map.md: unknown Story {id}."));
            }
        }
    }

    let (runs_heading, run_rows, run_section) =
        rows_with_meta(plan_text, "Runs", "product/plan.md", true)?;
    let shared_col = runs_heading.as_ref().and_then(|h| {
        h.iter()
            .find(|c| SHARED_SURFACE_COLS.contains(&c.to_ascii_lowercase().as_str()))
            .cloned()
    });

    struct RawRun {
        run: String,
        part: String,
        slice: String,
        stories: Vec<String>,
        needs: Vec<String>,
        raw_shared: Vec<String>,
    }
    let mut raw_runs: Vec<RawRun> = run_rows
        .into_iter()
        .map(|row| {
            let part_tokens = csv(row.get("Part").map(String::as_str).unwrap_or(""));
            let mut raw_shared: Vec<String> = part_tokens.iter().skip(1).cloned().collect();
            if let Some(ref sc) = shared_col {
                raw_shared.extend(csv(row.get(sc).map(String::as_str).unwrap_or("")));
            }
            RawRun {
                run: row.get("Run").cloned().unwrap_or_default(),
                part: part_tokens.first().cloned().unwrap_or_default(),
                slice: row.get("Slice").cloned().unwrap_or_default(),
                stories: csv(row.get("Stories").map(String::as_str).unwrap_or("")),
                needs: csv(row.get("Needs").map(String::as_str).unwrap_or("")),
                raw_shared,
            }
        })
        .collect();

    if plan_text.trim().is_empty() && size == "small" && parts.len() == 1 {
        raw_runs.push(RawRun {
            run: parts[0].part.clone(),
            part: parts[0].part.clone(),
            slice: "1".to_string(),
            stories: stories
                .iter()
                .filter(|s| s.tag == "CORE")
                .map(|s| s.id.clone())
                .collect(),
            needs: Vec::new(),
            raw_shared: Vec::new(),
        });
    }
    if raw_runs.is_empty() {
        return Err("product/plan.md: no planned runs.".to_string());
    }
    check_duplicates(
        raw_runs.iter().map(|r| r.run.as_str()),
        "run",
        "product/plan.md",
    )?;

    let run_name_set: HashSet<String> = raw_runs.iter().map(|r| r.run.clone()).collect();
    let per_run_shared = parse_shared_surface_run_lines(run_section.as_ref(), &run_name_set)?;

    let mut runs = Vec::with_capacity(raw_runs.len());
    for entry in raw_runs {
        let mut shared_surfaces = Vec::new();
        let extra = per_run_shared.get(&entry.run).cloned().unwrap_or_default();
        for surface in entry.raw_shared.into_iter().chain(extra) {
            if surface == entry.part {
                continue;
            }
            if surface == "all" || !parts.iter().any(|p| p.part == surface) {
                return Err(format!(
                    "product/plan.md: unknown shared surface {surface}."
                ));
            }
            if !shared_surfaces.contains(&surface) {
                shared_surfaces.push(surface);
            }
        }
        runs.push(ProductRun {
            run: entry.run,
            part: entry.part,
            slice: entry.slice,
            stories: entry.stories,
            needs: entry.needs,
            shared_surfaces,
        });
    }

    for run in &runs {
        if run.part != "all" && !parts.iter().any(|p| p.part == run.part) {
            return Err(format!("product/plan.md: unknown part {}.", run.part));
        }
        let mut allowed_parts: HashSet<&str> = HashSet::new();
        allowed_parts.insert(run.part.as_str());
        for s in &run.shared_surfaces {
            allowed_parts.insert(s.as_str());
        }
        for id in &run.stories {
            let ok = if run.part == "all" {
                journeys.iter().any(|j| &j.id == id)
                    || stories
                        .iter()
                        .any(|s| &s.id == id && run.shared_surfaces.iter().any(|ss| ss == &s.part))
            } else {
                stories
                    .iter()
                    .any(|s| &s.id == id && allowed_parts.contains(s.part.as_str()))
            };
            if !ok {
                return Err(format!("product/plan.md: unknown Story {id}."));
            }
        }
        for need in &run.needs {
            if need != "plan PR" && !runs.iter().any(|other| &other.run == need) {
                return Err(format!("product/plan.md: unknown need {need}."));
            }
        }
    }

    let plan_parts: Vec<PlanPart> = parts
        .iter()
        .map(|p| PlanPart::new(p.part.clone(), p.folder.clone()))
        .collect();
    let prompts_info = parse_plan_prompts(plan_text, &plan_parts);
    let boundaries_info = parse_plan_boundary_operations(plan_text, &plan_parts);

    let boundaries = parse_product_boundaries(plan_text)?;

    let questions: Vec<String> = question_rows
        .into_iter()
        .filter(|r| {
            let ans = r.get("Answer").map(String::as_str).unwrap_or("");
            ans.is_empty() || ans == "-"
        })
        .map(|r| r.get("Id").cloned().unwrap_or_default())
        .collect();

    let prompt_entries: Vec<ProductPromptEntry> = prompts_info
        .prompts()
        .iter()
        .map(|p| ProductPromptEntry {
            path: p.path().to_string(),
            part: p.part().to_string(),
        })
        .collect();

    let product = ProductModel {
        name,
        size,
        through,
        base,
        issue: plan_issue,
        parts,
        stories,
        journeys,
        runs,
        questions,
        rules_to_check,
        prompts: prompt_entries,
    };

    Ok(ParsedProductDocuments {
        product,
        boundaries,
        prompts: prompts_info.prompts().to_vec(),
        boundary_operations: boundaries_info.operations().to_vec(),
    })
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WorldWriter {
    pub key: String,
    pub writer: String,
    /// The `What it holds` cell, empty when the table has no such column.
    #[serde(skip)]
    pub holds: String,
    /// 1-based line of the row in `contracts/world.md`.
    #[serde(skip)]
    pub line: usize,
}

pub fn parse_product_world_writers(world_text: &str) -> Result<Vec<WorldWriter>, String> {
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re =
        FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})").expect("valid regex"));

    let mut tables: Vec<Vec<(usize, Vec<String>)>> = Vec::new();
    let mut fence: Option<(char, usize)> = None;
    let mut table: Vec<(usize, Vec<String>)> = Vec::new();
    for (idx, raw_line) in world_text.lines().enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(caps) = fence_re.captures(line) {
            if !table.is_empty() {
                tables.push(std::mem::take(&mut table));
            }
            let m = &caps[1];
            let ch = m.chars().next().unwrap_or('`');
            match fence {
                None => fence = Some((ch, m.len())),
                Some((fc, fl)) if ch == fc && m.len() >= fl => fence = None,
                _ => {}
            }
            continue;
        }
        if fence.is_some() {
            continue;
        }
        if line.trim_start().starts_with('|') {
            table.push((idx + 1, table_cells(line)));
        } else if !table.is_empty() {
            tables.push(std::mem::take(&mut table));
        }
    }
    if !table.is_empty() {
        tables.push(table);
    }

    let matches: Vec<Vec<(usize, Vec<String>)>> = tables
        .into_iter()
        .filter(|rows| {
            rows.first().is_some_and(|(_, h)| {
                h.iter().any(|c| c == "Key") && h.iter().any(|c| c == "Writer")
            })
        })
        .collect();
    if matches.len() > 1 {
        return Err("contracts/world.md: ambiguous writer tables.".to_string());
    }
    let Some(first) = matches.into_iter().next() else {
        return Ok(Vec::new());
    };
    let heading = &first[0].1;
    let key_idx = heading.iter().position(|c| c == "Key").unwrap_or(0);
    let writer_idx = heading.iter().position(|c| c == "Writer").unwrap_or(1);
    let holds_idx = heading.iter().position(|c| c == "What it holds");

    let mut writers: HashMap<String, String> = HashMap::new();
    let mut result = Vec::new();
    for (line, row) in first.iter().skip(1) {
        if is_separator_row(row) {
            continue;
        }
        let key = row.get(key_idx).cloned().unwrap_or_default();
        let writer = row.get(writer_idx).cloned().unwrap_or_default();
        if key.is_empty() || writer.is_empty() {
            return Err("contracts/world.md: declaration has an empty Key or Writer.".to_string());
        }
        if let Some(prev) = writers.get(&key) {
            if prev != &writer {
                return Err(format!("{key} has two writers."));
            }
        }
        writers.insert(key.clone(), writer.clone());
        let holds = holds_idx
            .and_then(|i| row.get(i).cloned())
            .unwrap_or_default();
        result.push(WorldWriter {
            key,
            writer,
            holds,
            line: *line,
        });
    }
    Ok(result)
}
