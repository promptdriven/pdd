use crate::dag::{ProjectedFact, ProjectedGraph, ProjectedNode};
use percent_encoding::percent_decode_str;
use regex::Regex;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;
use url::Url;

const FILTERS: &[&str] = &["all", "waiting", "ready", "running", "unknown"];

const GRAPH_STYLE: &str = r#"<style>
*{box-sizing:border-box}body{margin:0;background:#f5f7fb;color:#182536;font:15px/1.5 system-ui,sans-serif}main{padding:16px;max-width:1480px;margin:auto}#graph-header{width:max-content;max-width:100%}h1{font-size:22px;line-height:1.3;margin:0 0 4px}h2{font-size:17px;margin:0 0 12px}h3{font-size:15px;margin:16px 0 4px}p{margin:4px 0 12px}a{color:#245ba8;overflow-wrap:anywhere}button,input{font:inherit}button{color:inherit;cursor:pointer;border:1px solid #8192a8;border-radius:6px;background:white;padding:6px 10px}button[aria-pressed=true]{background:#e9eff9;border-color:#245ba8;font-weight:650}button:focus-visible,input:focus-visible,summary:focus-visible,#graph-canvas:focus-visible{outline:3px solid #245ba8;outline-offset:3px}#search{margin:12px 0 10px;display:flex;gap:8px}#search input{min-width:0;flex:1;padding:7px 12px;background:white;border:1px solid #8192a8;border-radius:6px}#filters{width:max-content;max-width:100%;display:flex;flex-wrap:wrap;gap:6px}#filters button{border-color:transparent;background:transparent;padding:3px 9px}#filters button[aria-pressed=true]{background:#e9eff9;border-color:#8192a8}.sync-row{display:flex;align-items:center;justify-content:space-between;gap:12px;margin:9px 0 16px}.sync-row p{margin:0;max-width:75%;width:max-content}#refresh-graph{flex-shrink:0}.layout{display:grid;grid-template-columns:minmax(0,1.85fr) minmax(292px,1fr);gap:32px;align-items:start}.graph-panel{min-width:0}.canvas-shell{position:relative;border:1px solid #c5cfdd;border-radius:8px;background:white;overflow:hidden}.viewport-controls{position:absolute;bottom:14px;left:14px;right:14px;z-index:2;display:flex;flex-wrap:wrap;gap:6px;background:#ffffffed;padding:4px;border-radius:6px}.viewport-controls button{font-size:14px;padding:4px 8px}#graph-canvas{height:420px;overflow:hidden;position:relative;touch-action:none;cursor:grab}#graph-canvas:active{cursor:grabbing}.graph-scene{position:relative;transform-origin:0 0;width:100%}.graph-scene svg{position:absolute;inset:0;overflow:visible;pointer-events:none}.graph-nodes{list-style:none;margin:0;padding:0}.graph-nodes li{position:absolute;left:35px;width:calc(100% - 70px)}.node{display:block;width:100%;min-height:64px;text-align:left;padding:9px 13px;border-color:#7088a4;background:#e9eff9}.node.waiting{background:#fff1d6;border-color:#ad7718}.node.context{opacity:.58}.node[aria-pressed=true]{box-shadow:0 0 0 2px #245ba8}.node-title{display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-weight:600}.node-state{display:block;font-size:13px}.node small{display:block;font-size:12px}.counts,.hint{font-size:13px;color:#465b71}.counts{margin:8px 0}.hint{margin-top:8px}#issue-details{height:250px;overflow:auto;padding:16px;background:white;border:1px solid #c5cfdd;border-radius:8px;min-width:0;overflow-wrap:anywhere}#issue-details ul{padding-left:20px}#issue-details li{margin-bottom:8px}.states{font-size:14px}.fact{border-left:3px solid #8192a8;padding-left:10px;white-space:normal}.fact-text{white-space:pre-wrap}.input-list{font-size:12px}.empty{padding:36px 20px}.issue-list{margin-top:12px}#issue-details p{margin:2px 0 5px}#issue-details h3{margin:8px 0 3px}.issue-list ul{padding-left:22px}.issue-list li{margin:8px 0}.issue-list button{max-width:100%;text-align:left;overflow-wrap:anywhere}.sr-only{position:absolute;width:1px;height:1px;overflow:hidden;white-space:nowrap}@media(max-width:760px){.layout{grid-template-columns:minmax(0,1fr);gap:28px}.graph-panel{display:contents}.canvas-shell{grid-row:1}#issue-details{grid-row:2}#graph-canvas{height:390px}#filters{gap:2px}#filters button{padding:3px 7px}.sync-row{align-items:flex-start}.sync-row p{max-width:75%}main{padding:16px}.viewport-controls{left:10px;right:10px}#issue-details{width:100%}}@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto}}
</style>"#;

pub const CLIENT_VIEW_JS: &str = r#"function mount(){
const initial=document.getElementById('graph-state');if(!initial)return;
const state=JSON.parse(initial.textContent),base=new URL('.',location.href);
let viewport={x:0,y:0,scale:1},polling=false,closed=false;
const applyViewport=()=>{const s=document.querySelector('.graph-scene');if(s)s.style.transform=`translate(${viewport.x}px,${viewport.y}px) scale(${viewport.scale})`;};
function zoom(f){viewport.scale=Math.min(3,Math.max(.3,viewport.scale*f));applyViewport();}
function fit(){const c=document.getElementById('graph-canvas'),s=document.querySelector('.graph-scene');viewport={x:0,y:0,scale:s?Math.max(.3,Math.min(1,c.clientWidth/s.offsetWidth)):1};applyViewport();}
function bind(){
document.getElementById('prepare-dependencies')?.addEventListener('click',()=>{document.getElementById('prepare-instruction').hidden=false;});
document.getElementById('zoom-in')?.addEventListener('click',()=>zoom(1.2));
document.getElementById('zoom-out')?.addEventListener('click',()=>zoom(1/1.2));
document.getElementById('fit-graph')?.addEventListener('click',fit);
document.getElementById('refresh-graph')?.addEventListener('click',()=>{if(!polling)void update(true);});
}
async function update(refresh=false){
if(polling||closed)return;polling=true;
try{const r=await fetch(new URL(refresh?'refresh':'data',base),{cache:'no-store',credentials:'omit'});if(r.ok&&refresh)location.reload();}finally{polling=false;}
}
window.addEventListener('pagehide',()=>{closed=true;});bind();
}
if(typeof window!=='undefined')mount();"#;

fn escape_html(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for ch in value.chars() {
        let code = ch as u32;
        if (code <= 0x08)
            || code == 0x0b
            || code == 0x0c
            || (0x0e..=0x1f).contains(&code)
            || (0x7f..=0x9f).contains(&code)
        {
            out.push('\u{fffd}');
            continue;
        }
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
    out
}

fn issue_parts(key: &str) -> Option<(String, String)> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"^https://github\.com/([A-Za-z0-9][A-Za-z0-9_.-]*/[A-Za-z0-9][A-Za-z0-9_.-]*)/issues/([1-9][0-9]*)$")
            .expect("valid regex")
    });
    let caps = re.captures(key)?;
    Some((caps[1].to_string(), caps[2].to_string()))
}

fn github_link(value: &str, owner: Option<&str>) -> String {
    static ISSUE_RE: OnceLock<Regex> = OnceLock::new();
    static BLOB_RE: OnceLock<Regex> = OnceLock::new();
    static LINE_RE: OnceLock<Regex> = OnceLock::new();

    let Ok(url) = Url::parse(value) else {
        return String::new();
    };
    if url.scheme() != "https"
        || url.host_str() != Some("github.com")
        || !url.username().is_empty()
        || url.password().is_some()
        || url.query().is_some()
    {
        return String::new();
    }
    let issue_re = ISSUE_RE.get_or_init(|| {
        Regex::new(r"^(https://github\.com/[A-Za-z0-9][A-Za-z0-9_.-]*/[A-Za-z0-9][A-Za-z0-9_.-]*/(?:issues|pull)/[1-9][0-9]*)(#issuecomment-[1-9][0-9]*)?$")
            .expect("valid regex")
    });
    if let Some(caps) = issue_re.captures(value) {
        if caps.get(2).is_some() && owner.is_some_and(|o| &caps[1] != o) {
            return String::new();
        }
        return value.to_string();
    }
    let blob_re = BLOB_RE.get_or_init(|| {
        Regex::new(r"^/[A-Za-z0-9][A-Za-z0-9_.-]*/[A-Za-z0-9][A-Za-z0-9_.-]*/blob/.+")
            .expect("valid regex")
    });
    let line_re =
        LINE_RE.get_or_init(|| Regex::new(r"^L[1-9][0-9]*(?:-L[1-9][0-9]*)?$").expect("valid"));
    if !blob_re.is_match(url.path()) {
        return String::new();
    }
    if let Some(frag) = url.fragment() {
        if !line_re.is_match(frag) {
            return String::new();
        }
    }
    let decoded = percent_decode_str(url.path()).decode_utf8_lossy();
    let bad = decoded.chars().any(|c| {
        let code = c as u32;
        c.is_whitespace()
            || code <= 0x1f
            || code == 0x7f
            || matches!(c, '\\' | '<' | '>' | '"' | '\'')
    });
    if bad || decoded.split('/').any(|p| p == "." || p == "..") {
        return String::new();
    }
    value.to_string()
}

fn render_link(url: &str, label: Option<&str>, owner: Option<&str>) -> String {
    let shown = label.unwrap_or(url);
    let safe = github_link(url, owner);
    if !safe.is_empty() {
        format!(
            r#"<a href="{}" target="_blank" rel="noopener noreferrer">{}</a>"#,
            escape_html(&safe),
            escape_html(shown)
        )
    } else {
        format!("<span>{}</span>", escape_html(shown))
    }
}

fn node_label(key: &str, title: &str) -> String {
    match issue_parts(key) {
        Some((_, num)) => format!("#{num} {title}"),
        None => format!("{key} {title}"),
    }
}

fn capitalize(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(c) => format!("{}{}", c.to_ascii_uppercase(), chars.as_str()),
        None => String::new(),
    }
}

fn matches_filter(node: &ProjectedNode, filter: &str) -> bool {
    match filter {
        "all" => true,
        "ready" => node.eligible,
        "running" => node.execution_state == "running",
        "waiting" => {
            matches!(node.dependency_state.as_str(), "waiting" | "cycle")
                || matches!(node.review_state.as_str(), "question" | "pending")
        }
        "unknown" => {
            node.dependency_state == "unknown"
                || matches!(
                    node.review_state.as_str(),
                    "unchecked" | "stale" | "unverified" | "conflict"
                )
        }
        _ => false,
    }
}

fn node_status(node: &ProjectedNode) -> String {
    format!(
        "{} · review {} · {}",
        node.dependency_state, node.review_state, node.execution_state
    )
}

pub struct RenderGraphInput<'a> {
    pub graph: Option<&'a ProjectedGraph>,
    pub repository: &'a str,
    pub query: &'a str,
    pub filter: &'a str,
    pub selected: &'a str,
    pub sync: &'a str,
    pub last_sync: &'a str,
    pub warnings: &'a [String],
}

#[derive(Debug, Clone)]
pub struct RenderedGraphView {
    pub html: String,
    pub visible: Vec<String>,
    pub context: Vec<String>,
    pub selected: String,
    pub reasons: Vec<String>,
    pub sync: String,
    pub facts: Vec<ProjectedFact>,
    pub empty_message: String,
}

pub fn render_issue_graph(input: &RenderGraphInput<'_>) -> RenderedGraphView {
    let nodes: &[ProjectedNode] = input.graph.map(|g| g.nodes.as_slice()).unwrap_or(&[]);
    let edges = input.graph.map(|g| g.edges.as_slice()).unwrap_or(&[]);
    let chosen = nodes.iter().find(|n| n.key == input.selected);
    let needle = input.query.to_lowercase();

    let visible: Vec<String> = nodes
        .iter()
        .filter(|n| {
            matches_filter(n, input.filter)
                && format!("{} {}", n.key, n.title)
                    .to_lowercase()
                    .contains(&needle)
        })
        .map(|n| n.key.clone())
        .collect();
    let visible_set: HashSet<&str> = visible.iter().map(String::as_str).collect();

    let mut retained: HashSet<String> = visible.iter().cloned().collect();
    let mut pending: Vec<String> = visible.clone();
    while let Some(key) = pending.pop() {
        let mut blockers: Vec<&str> = Vec::new();
        if let Some(n) = nodes.iter().find(|x| x.key == key) {
            blockers.extend(n.blockers.iter().map(String::as_str));
        }
        for e in edges {
            if e.dependent == key {
                blockers.push(e.blocker.as_str());
            }
        }
        for blk in blockers {
            if retained.insert(blk.to_string()) {
                pending.push(blk.to_string());
            }
        }
    }

    let context: Vec<String> = nodes
        .iter()
        .filter(|n| retained.contains(&n.key) && !visible_set.contains(n.key.as_str()))
        .map(|n| n.key.clone())
        .collect();
    let context_set: HashSet<&str> = context.iter().map(String::as_str).collect();
    let shown: Vec<&ProjectedNode> = nodes.iter().filter(|n| retained.contains(&n.key)).collect();

    let selected_edges: Vec<_> = chosen
        .map(|c| edges.iter().filter(|e| e.dependent == c.key).collect())
        .unwrap_or_default();
    let mut reasons = Vec::new();
    let mut seen_r = HashSet::new();
    if let Some(c) = chosen {
        for r in &c.reasons {
            if seen_r.insert(r.clone()) {
                reasons.push(r.clone());
            }
        }
        for e in &selected_edges {
            if seen_r.insert(e.reason.clone()) {
                reasons.push(e.reason.clone());
            }
        }
    }
    let facts = chosen.map(|c| c.facts.clone()).unwrap_or_default();
    let empty_message = if input.graph.is_none() {
        "No saved graph".to_string()
    } else {
        String::new()
    };

    let node_index: HashMap<&str, usize> = shown
        .iter()
        .enumerate()
        .map(|(idx, n)| (n.key.as_str(), idx))
        .collect();
    let scene_height = 340usize.max(shown.len() * 135 + 40);
    let partial = input.graph.is_some_and(|g| !g.complete) && input.last_sync.is_empty();
    let status = if partial {
        "Partial observations; no successful sync".to_string()
    } else if input.graph.is_none() && input.last_sync.is_empty() {
        "No saved sync".to_string()
    } else {
        let ls = if input.last_sync.is_empty() {
            "not available"
        } else {
            input.last_sync
        };
        format!("{} · Last sync {ls}", capitalize(input.sync))
    };

    let edge_markup: String = edges
        .iter()
        .filter_map(|e| {
            let &from = node_index.get(e.dependent.as_str())?;
            let &to = node_index.get(e.blocker.as_str())?;
            let downward = to > from;
            let start = 38 + from * 135 + if downward { 64 } else { 0 };
            let end = 38 + to * 135 + if downward { 0 } else { 64 };
            let y = start.min(end);
            let h = start.abs_diff(end);
            let pts = if downward {
                format!("174,{} 178,{end} 182,{}", end.saturating_sub(8), end.saturating_sub(8))
            } else {
                format!("174,{} 178,{end} 182,{}", end + 8, end + 8)
            };
            let title = escape_html(&format!("{} waits for {}: {}", e.dependent, e.blocker, e.reason));
            Some(format!(
                r##"<g data-from="{from}" data-to="{to}"><rect x="176.5" y="{y}" width="3" height="{h}" fill="#59728e"/><polyline points="{pts}" fill="none" stroke="#59728e" stroke-width="3"/><title>{title}</title></g>"##
            ))
        })
        .collect();

    let chosen_key = chosen.map(|c| c.key.as_str()).unwrap_or("");
    let node_markup: String = shown
        .iter()
        .enumerate()
        .map(|(idx, node)| {
            let id = match issue_parts(&node.key) {
                Some((repo, num)) => {
                    format!("issue-{}-{num}", repo.replace('-', "--").replace('/', "-"))
                }
                None => format!("issue-{idx}"),
            };
            let mut classes = vec!["node"];
            if node.dependency_state == "waiting" || node.dependency_state == "cycle" {
                classes.push("waiting");
            }
            if context_set.contains(node.key.as_str()) {
                classes.push("context");
            }
            let lbl = node_label(&node.key, &node.title);
            let is_chosen = node.key == chosen_key;
            let state_text = if node.native_state == "open"
                && edges.iter().any(|e| e.blocker == node.key)
                && !is_chosen
            {
                "Open prerequisite".to_string()
            } else {
                escape_html(&format!(
                    "{}{}",
                    capitalize(&node.dependency_state),
                    if is_chosen { " · selected" } else { "" }
                ))
            };
            let ctx_tag = if context_set.contains(node.key.as_str()) {
                "<small>Prerequisite context</small>"
            } else {
                ""
            };
            format!(
                r#"<li id="{}" style="top:{}px"><button class="{}" type="button" value="{}" data-select="{}" title="{}" aria-label="{}" aria-pressed="{}"><span class="node-title">{}</span><span class="node-state">{state_text}</span>{ctx_tag}</button></li>"#,
                escape_html(&id),
                38 + idx * 135,
                classes.join(" "),
                escape_html(&node.key),
                escape_html(&node.key),
                escape_html(&lbl),
                escape_html(&format!("{} {}; {}", node.key, node.title, node_status(node))),
                is_chosen,
                escape_html(&lbl),
            )
        })
        .collect();

    let group_markup: String = input
        .graph
        .map(|g| {
            g.groups
                .iter()
                .map(|gr| {
                    let umb = match gr.umbrella.as_deref() {
                        Some(u) if !u.is_empty() => render_link(u, None, None),
                        _ => "pending".to_string(),
                    };
                    format!(
                        r#"<li data-group="{}">{} issues · {} · Umbrella: {umb}</li>"#,
                        escape_html(&gr.root_cause),
                        gr.members.len(),
                        escape_html(&gr.root_cause)
                    )
                })
                .collect()
        })
        .unwrap_or_default();

    let details = match chosen {
        None => "<p>No issue selected</p>".to_string(),
        Some(c) => {
            let repo_str = input.graph.map(|g| g.repository.as_str()).unwrap_or("");
            let cap_str = input.graph.map(|g| g.captured_at.as_str()).unwrap_or("");
            let wait_summary: String = selected_edges
                .iter()
                .map(|e| {
                    let target_title = nodes
                        .iter()
                        .find(|n| n.key == e.blocker)
                        .map(|n| n.title.as_str())
                        .unwrap_or("");
                    let lbl = node_label(&e.blocker, target_title);
                    let r_text = if e.reason.is_empty() {
                        "GitHub dependency; no saved reason"
                    } else {
                        &e.reason
                    };
                    let ev = e
                        .evidence
                        .first()
                        .map(|u| {
                            format!(
                                "<p>{}</p>",
                                render_link(u, Some("Issue and review evidence"), None)
                            )
                        })
                        .unwrap_or_default();
                    format!(
                        "<p>Waits for {}</p><p>{}</p>{ev}",
                        render_link(&e.blocker, Some(&lbl), None),
                        escape_html(r_text)
                    )
                })
                .collect();
            let reasons_html = if reasons.is_empty() {
                "<p>No recorded open blocker. Review and execution states still apply.</p>"
                    .to_string()
            } else {
                let lis: String = reasons
                    .iter()
                    .map(|r| format!("<li>{}</li>", escape_html(r)))
                    .collect();
                format!("<ul>{lis}</ul>")
            };
            let prereq_sections: String = selected_edges
                .iter()
                .map(|e| {
                    let target_title = nodes
                        .iter()
                        .find(|n| n.key == e.blocker)
                        .map(|n| n.title.as_str())
                        .unwrap_or("");
                    let lbl = node_label(&e.blocker, target_title);
                    let r_text = if e.reason.is_empty() {
                        "GitHub dependency; no saved reason"
                    } else {
                        &e.reason
                    };
                    let ev_html = if e.evidence.is_empty() {
                        "<p>No saved evidence.</p>".to_string()
                    } else {
                        let lis: String = e
                            .evidence
                            .iter()
                            .map(|u| format!("<li>{}</li>", render_link(u, None, None)))
                            .collect();
                        format!("<ul>{lis}</ul>")
                    };
                    format!(
                        "<section><h3>Prerequisite</h3><p>{}</p><p>{}</p>{ev_html}</section>",
                        render_link(&e.blocker, Some(&lbl), None),
                        escape_html(r_text)
                    )
                })
                .collect();
            let facts_html: String = facts
                .iter()
                .map(|f| {
                    let native_st = nodes
                        .iter()
                        .find(|n| n.key == f.issue)
                        .map(|n| n.native_state.as_str())
                        .unwrap_or("unknown");
                    let inputs_html = if f.inputs.is_empty() {
                        String::new()
                    } else {
                        let lis: String = f
                            .inputs
                            .iter()
                            .map(|inp| {
                                format!(
                                    "<li>{} · {}</li>",
                                    render_link(&inp.key, None, None),
                                    escape_html(&inp.revision)
                                )
                            })
                            .collect();
                        format!(r#"<details class="input-list"><summary>Examined inputs</summary><ul>{lis}</ul></details>"#)
                    };
                    format!(
                        r#"<section class="fact"><h3>{}</h3><p class="fact-text">{}</p><p>Owning issue: {}<br>Native state: {}<br>Source: {}</p>{inputs_html}</section>"#,
                        escape_html(&capitalize(&f.kind)),
                        escape_html(&f.text),
                        render_link(&f.issue, None, None),
                        escape_html(native_st),
                        render_link(&f.source, Some(&f.source), Some(&f.issue))
                    )
                })
                .collect();
            let elig_text = if c.eligible {
                "Eligible by observed dependency facts."
            } else {
                "Not eligible by observed dependency facts."
            };
            format!(
                r#"<h2>{}</h2><p class="states">Review: {} · Execution: {}</p>{wait_summary}<p>Source: {}<br>Captured: {}</p><p>{}</p><p>Dependencies: {} · Native issue: {}</p><p>{elig_text} Room and automatic start are not proved.</p>
    <h3>Reasons</h3>{reasons_html}
    {prereq_sections}
    {facts_html}"#,
                escape_html(&node_label(&c.key, &c.title)),
                escape_html(&c.review_state),
                escape_html(&c.execution_state),
                escape_html(repo_str),
                escape_html(cap_str),
                render_link(&c.key, None, None),
                escape_html(&c.dependency_state),
                escape_html(&c.native_state),
            )
        }
    };

    let header_repo = input
        .graph
        .map(|g| g.repository.as_str())
        .filter(|s| !s.is_empty())
        .or_else(|| (!input.repository.is_empty()).then_some(input.repository))
        .unwrap_or("Repository graph");
    let filter_buttons: String = FILTERS
        .iter()
        .map(|val| {
            format!(
                r#"<button type="button" id="filter-{val}" value="filter-{val}" data-filter="{val}" aria-pressed="{}">{}</button>"#,
                input.filter == *val,
                capitalize(val)
            )
        })
        .collect();
    let offline_note = if input.sync == "offline" {
        if partial {
            " · Offline; current facts are unknown."
        } else {
            " · Offline; saved facts kept. Current facts are unknown."
        }
    } else {
        ""
    };
    let warnings_note = if input.warnings.is_empty() {
        String::new()
    } else {
        format!(
            " · {}",
            input
                .warnings
                .iter()
                .map(|w| escape_html(w))
                .collect::<Vec<_>>()
                .join(" · ")
        )
    };
    let canvas_inner = if input.graph.is_none() {
        r#"<div class="empty"><h2><span id="empty-message">No saved graph</span></h2><p>Dependency analysis runs through Autopilot cluster.</p><button type="button" id="prepare-dependencies">Prepare dependencies</button><p id="prepare-instruction" hidden>Run <code>pdd autopilot cluster</code> in your repository.</p></div>"#.to_string()
    } else if !shown.is_empty() {
        format!(
            r#"<div class="graph-scene" style="height:{scene_height}px"><svg width="100%" height="{scene_height}" viewBox="0 0 360 {scene_height}" preserveAspectRatio="none" aria-hidden="true">{edge_markup}</svg><ol class="graph-nodes">{node_markup}</ol></div>"#
        )
    } else {
        r#"<p class="empty">No matching issues.</p>"#.to_string()
    };
    let list_items: String = shown
        .iter()
        .map(|node| {
            let lbl = node_label(&node.key, &node.title);
            let waits: String = edges
                .iter()
                .filter(|e| e.dependent == node.key)
                .map(|e| {
                    let r = if e.reason.is_empty() {
                        "GitHub dependency; no saved reason"
                    } else {
                        &e.reason
                    };
                    format!("<p>Waits for {}: {}</p>", render_link(&e.blocker, None, None), escape_html(r))
                })
                .collect();
            format!(
                r#"<li><button type="button" data-select="{}" value="{}">{} · {}</button>{waits}</li>"#,
                escape_html(&node.key),
                escape_html(&node.key),
                escape_html(&lbl),
                escape_html(&node_status(node))
            )
        })
        .collect();
    let group_list = if group_markup.is_empty() {
        String::new()
    } else {
        format!(r#"<ul aria-label="Issue groups">{group_markup}</ul>"#)
    };
    let footer_repo = input
        .graph
        .map(|g| g.repository.as_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("not saved");
    let footer_cap = input
        .graph
        .map(|g| g.captured_at.as_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("not saved");
    let sel_status = match chosen {
        Some(c) => escape_html(&format!("Selected {}", node_label(&c.key, &c.title))),
        None => "No issue selected".to_string(),
    };

    let html = format!(
        r#"{GRAPH_STYLE}<main id="dependency-app"><header id="graph-header"><h1>Dependency graph</h1><p>{} · GitHub native links</p></header>
    <form id="search" role="search"><label for="issue-query" class="sr-only">Search issues</label><input id="issue-query" name="query" type="search" placeholder="Search issues" aria-label="Search issues" value="{}"><button type="submit">Search</button></form>
    <nav id="filters" aria-label="Issue status">{filter_buttons}</nav>
    <div class="sync-row"><p role="status" aria-live="polite"><span id="sync-status">{}</span>{offline_note}{warnings_note}</p><button type="button" id="refresh-graph" value="refresh-graph">Refresh</button></div>
    <div class="layout"><section class="graph-panel" aria-label="Graph and issue list"><div class="canvas-shell"><div class="viewport-controls" aria-label="Graph viewport"><button id="zoom-in" type="button">Zoom in</button><button id="zoom-out" type="button">Zoom out</button><button id="fit-graph" type="button">Fit graph</button></div>
      <div id="graph-canvas" role="region" tabindex="0" aria-label="Dependency graph. Arrow keys pan; plus and minus zoom; Escape clears selection.">{canvas_inner}</div></div>
      <p class="counts">{} matches · {} prerequisite context</p><p class="hint">Arrows point from dependent to prerequisite. Drag or use arrow keys to pan.</p>
      <details class="issue-list"><summary>Issue list and dependency links</summary>{group_list}<ul>{list_items}</ul></details></section>
      <aside id="issue-details" tabindex="0" aria-label="Selected issue details">{details}</aside></div>
    <p class="hint">Source: {} · Captured {}. VM-only work, account room and deployment are not proved by this view.</p><div id="selection-status" class="sr-only" role="status" aria-live="polite">{sel_status}</div></main>"#,
        escape_html(header_repo),
        escape_html(input.query),
        escape_html(&status),
        visible.len(),
        context.len(),
        escape_html(footer_repo),
        escape_html(footer_cap),
    );

    RenderedGraphView {
        html,
        visible,
        context,
        selected: chosen_key.to_string(),
        reasons,
        sync: input.sync.to_string(),
        facts,
        empty_message,
    }
}
