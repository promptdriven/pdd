//! Process-table parsing, descendant discovery, and PID-reuse-safe group/process termination
//! matching `src/process-lifecycle.mjs`.

use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;
use std::thread;
use std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProcessRow {
    pid: u32,
    ppid: u32,
    pgid: u32,
    rss: u64,
    start: String,
    args: String,
    group_ended: bool,
}

impl ProcessRow {
    fn has_valid_identity(&self) -> bool {
        self.pid > 0 && !self.start.is_empty()
    }

    pub fn new(
        pid: u32,
        ppid: u32,
        pgid: u32,
        rss: u64,
        start: impl Into<String>,
        args: impl Into<String>,
    ) -> Self {
        Self {
            pid,
            ppid,
            pgid,
            rss,
            start: start.into(),
            args: args.into(),
            group_ended: false,
        }
    }

    pub fn with_group_ended(mut self, group_ended: bool) -> Self {
        self.group_ended = group_ended;
        self
    }

    pub fn with_start(mut self, start: impl Into<String>) -> Self {
        self.start = start.into();
        self
    }

    pub fn with_args(mut self, args: impl Into<String>) -> Self {
        self.args = args.into();
        self
    }

    pub fn pid(&self) -> u32 {
        self.pid
    }

    pub fn ppid(&self) -> u32 {
        self.ppid
    }

    pub fn pgid(&self) -> u32 {
        self.pgid
    }

    pub fn rss(&self) -> u64 {
        self.rss
    }

    pub fn start(&self) -> &str {
        &self.start
    }

    pub fn args(&self) -> &str {
        &self.args
    }

    pub fn group_ended(&self) -> bool {
        self.group_ended
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProcessList {
    rows: Vec<ProcessRow>,
    incomplete: bool,
}

impl ProcessList {
    pub fn new(rows: Vec<ProcessRow>, incomplete: bool) -> Self {
        Self { rows, incomplete }
    }

    pub fn rows(&self) -> &[ProcessRow] {
        &self.rows
    }

    pub fn incomplete(&self) -> bool {
        self.incomplete
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminateResult {
    confirmed: bool,
    stopped: usize,
    killed: usize,
    remaining: usize,
}

impl TerminateResult {
    pub fn confirmed(&self) -> bool {
        self.confirmed
    }

    pub fn stopped(&self) -> usize {
        self.stopped
    }

    pub fn killed(&self) -> usize {
        self.killed
    }

    pub fn remaining(&self) -> usize {
        self.remaining
    }
}

pub fn parse_process_table(text: &str) -> Option<Vec<ProcessRow>> {
    static ROW_RE: OnceLock<Regex> = OnceLock::new();
    let re = ROW_RE.get_or_init(|| {
        Regex::new(
            r"^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+((?:(?:Mon|Tue|Wed|Thu|Fri|Sat|Sun) .{20})|@\S+)\s+(.*)$",
        )
        .expect("valid regex")
    });

    let mut rows = Vec::new();
    for line in text.split('\n').filter(|l| !l.trim().is_empty()) {
        let caps = re.captures(line)?;
        let pid: u32 = caps.get(1)?.as_str().parse().ok()?;
        let ppid: u32 = caps.get(2)?.as_str().parse().ok()?;
        let pgid: u32 = caps.get(3)?.as_str().parse().ok()?;
        let rss: u64 = caps.get(4)?.as_str().parse().ok()?;
        let start = caps.get(5)?.as_str().trim().to_string();
        let args = caps.get(6)?.as_str().to_string();
        if pid == 0 || start.is_empty() {
            return None;
        }
        rows.push(ProcessRow::new(pid, ppid, pgid, rss, start, args));
    }
    Some(rows)
}

impl ProcessRow {
    pub fn matches(&self, other: &ProcessRow) -> bool {
        !self.start.is_empty()
            && self.pid == other.pid
            && self.start == other.start
            && self.args == other.args
    }
}

pub fn same_process(saved: &ProcessRow, current: &ProcessRow) -> bool {
    saved.matches(current)
}

pub fn descendants(rows: &[ProcessRow], roots: &[ProcessRow]) -> ProcessList {
    let mut children: BTreeMap<u32, Vec<&ProcessRow>> = BTreeMap::new();
    for row in rows {
        children.entry(row.ppid).or_default().push(row);
    }
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    let mut queue = Vec::new();
    for root in roots {
        if root.pid > 0 && seen.insert(root.pid) {
            found.push(root.clone());
            queue.push(root.pid);
        }
    }
    let mut incomplete = false;
    let mut i = 0;
    while i < queue.len() {
        if i >= 4000 {
            incomplete = true;
            break;
        }
        let pid = queue[i];
        i += 1;
        if let Some(kids) = children.get(&pid) {
            for kid in kids {
                if seen.insert(kid.pid) {
                    found.push((*kid).clone());
                    queue.push(kid.pid);
                }
            }
        }
    }
    ProcessList::new(found, incomplete)
}

pub trait ProcessLifecyclePorts {
    fn list(&mut self) -> Option<ProcessList>;
    fn signal(&mut self, target: i32, sig: &str) -> Result<(), String>;
    fn sleep(&mut self, ms: u64) {
        thread::sleep(Duration::from_millis(ms));
    }
    fn grace_ms(&self) -> u64 {
        2000
    }
    fn poll_ms(&self) -> u64 {
        100
    }
    fn self_pid(&self) -> u32 {
        std::process::id()
    }
}

struct GroupState {
    active: bool,
    reused: bool,
    uncertain: bool,
    members: Vec<ProcessRow>,
}

fn eval_group_state(rows: &[ProcessRow], leader: &ProcessRow, self_pid: u32) -> GroupState {
    if let Some(current) = rows.iter().find(|r| r.pid == leader.pid) {
        if current.start != leader.start {
            return GroupState {
                active: false,
                reused: true,
                uncertain: false,
                members: Vec::new(),
            };
        }
        if !same_process(leader, current) {
            return GroupState {
                active: false,
                reused: false,
                uncertain: true,
                members: vec![current.clone()],
            };
        }
    }
    let members: Vec<ProcessRow> = rows
        .iter()
        .filter(|r| r.pgid == leader.pgid && r.pid != self_pid)
        .cloned()
        .collect();
    let active = members.iter().any(|r| r.pid != leader.pid);
    GroupState {
        active,
        reused: false,
        uncertain: false,
        members,
    }
}

fn match_targets(
    rows: &[ProcessRow],
    targets: &[ProcessRow],
) -> (Vec<ProcessRow>, Vec<ProcessRow>) {
    let by_pid: BTreeMap<u32, &ProcessRow> = rows.iter().map(|r| (r.pid, r)).collect();
    let mut live = Vec::new();
    let mut uncertain = Vec::new();
    for row in targets {
        let Some(current) = by_pid.get(&row.pid) else {
            continue;
        };
        if current.start != row.start {
            continue;
        }
        if same_process(row, current) {
            live.push(row.clone());
        } else {
            uncertain.push(row.clone());
        }
    }
    (live, uncertain)
}

fn read_valid_rows(ports: &mut dyn ProcessLifecyclePorts) -> Option<Vec<ProcessRow>> {
    let list = ports.list()?;
    if list.incomplete {
        return None;
    }
    if list.rows.iter().all(ProcessRow::has_valid_identity) {
        Some(list.rows)
    } else {
        None
    }
}

fn remaining_count(
    live_rows: &[ProcessRow],
    rows: &[ProcessRow],
    group_rows: &[ProcessRow],
    self_pid: u32,
) -> usize {
    let mut pids: BTreeSet<u32> = live_rows.iter().map(|r| r.pid).collect();
    for leader in group_rows {
        for member in eval_group_state(rows, leader, self_pid).members {
            pids.insert(member.pid);
        }
    }
    pids.len()
}

/// Safely terminate a captured process tree (SIGTERM -> grace -> SIGKILL), re-verifying process
/// start identity before every signal and returning `confirmed: false` whenever uncertain.
pub fn terminate_captured(
    captured: &ProcessList,
    ports: &mut dyn ProcessLifecyclePorts,
) -> TerminateResult {
    if captured.incomplete {
        return TerminateResult {
            confirmed: false,
            stopped: 0,
            killed: 0,
            remaining: captured.rows.len(),
        };
    }
    let self_pid = ports.self_pid();
    let grace = ports.grace_ms();
    let poll = ports.poll_ms().max(1);

    let mut leaders = Vec::new();
    let mut seen_groups = BTreeSet::new();
    for row in &captured.rows {
        if !row.group_ended
            && row.pgid > 1
            && row.pid == row.pgid
            && row.pgid != self_pid
            && seen_groups.insert(row.pgid)
        {
            leaders.push(row.clone());
        }
    }

    let Some(mut rows) = read_valid_rows(ports) else {
        return TerminateResult {
            confirmed: false,
            stopped: 0,
            killed: 0,
            remaining: captured.rows.len(),
        };
    };

    let (mut live, mut uncertain) = match_targets(&rows, &captured.rows);
    let mut stopped = 0usize;
    let mut killed = 0usize;

    if !uncertain.is_empty()
        || leaders
            .iter()
            .any(|l| eval_group_state(&rows, l, self_pid).uncertain)
    {
        return TerminateResult {
            confirmed: false,
            stopped,
            killed,
            remaining: (live.len() + uncertain.len()).max(1),
        };
    }

    let mut active_groups: Vec<ProcessRow> = leaders
        .into_iter()
        .filter(|l| {
            let st = eval_group_state(&rows, l, self_pid);
            !st.reused && st.active
        })
        .collect();

    let mut term_rows = Vec::new();
    let mut term_pids = BTreeSet::new();
    for row in &live {
        let Some(fresh) = read_valid_rows(ports) else {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: live.len().max(1),
            };
        };
        rows = fresh;
        let (cur_live, cur_unc) = match_targets(&rows, std::slice::from_ref(row));
        if !cur_unc.is_empty() {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (cur_unc.len() + term_rows.len()).max(1),
            };
        }
        if cur_live.is_empty() {
            continue;
        }
        if ports.signal(row.pid as i32, "SIGTERM").is_ok() {
            stopped += 1;
        }
        term_rows.push(row.clone());
        term_pids.insert(row.pid);
    }

    let mut term_groups = Vec::new();
    for leader in &active_groups {
        let before = eval_group_state(&rows, leader, self_pid);
        if before.reused || before.members.is_empty() {
            continue;
        }
        if !before.members.iter().any(|m| !term_pids.contains(&m.pid)) {
            term_groups.push(leader.clone());
            continue;
        }
        let Some(fresh) = read_valid_rows(ports) else {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (term_rows.len() + active_groups.len()).max(1),
            };
        };
        rows = fresh;
        let st = eval_group_state(&rows, leader, self_pid);
        if st.uncertain {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (st.members.len() + term_groups.len()).max(1),
            };
        }
        if st.reused || st.members.is_empty() {
            continue;
        }
        term_groups.push(leader.clone());
        if ports.signal(-(leader.pgid as i32), "SIGTERM").is_ok()
            && !term_pids.contains(&leader.pid)
        {
            stopped += 1;
        }
    }

    live = term_rows;
    active_groups = term_groups;

    let mut waited = 0u64;
    while (!live.is_empty() || !active_groups.is_empty()) && waited < grace {
        ports.sleep(poll.min(grace - waited));
        waited += poll;
        let Some(fresh) = read_valid_rows(ports) else {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (live.len() + active_groups.len()).max(1),
            };
        };
        rows = fresh;
        let pair = match_targets(&rows, &live);
        live = pair.0;
        uncertain = pair.1;
        if !uncertain.is_empty()
            || active_groups
                .iter()
                .any(|l| eval_group_state(&rows, l, self_pid).uncertain)
        {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (live.len() + uncertain.len()).max(1),
            };
        }
        active_groups.retain(|l| {
            let st = eval_group_state(&rows, l, self_pid);
            !st.reused && !st.members.is_empty()
        });
    }

    let mut kill_rows = Vec::new();
    let mut kill_pids = BTreeSet::new();
    for row in &live {
        let Some(fresh) = read_valid_rows(ports) else {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: live.len().max(1),
            };
        };
        rows = fresh;
        let (cur_live, cur_unc) = match_targets(&rows, std::slice::from_ref(row));
        if !cur_unc.is_empty() {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (cur_unc.len() + kill_rows.len()).max(1),
            };
        }
        if cur_live.is_empty() {
            continue;
        }
        if ports.signal(row.pid as i32, "SIGKILL").is_ok() {
            killed += 1;
        }
        kill_rows.push(row.clone());
        kill_pids.insert(row.pid);
    }

    let mut surviving_groups = Vec::new();
    let mut kill_groups = Vec::new();
    for leader in &active_groups {
        let before = eval_group_state(&rows, leader, self_pid);
        if before.reused || before.members.is_empty() {
            continue;
        }
        if !before.members.iter().any(|m| !kill_pids.contains(&m.pid)) {
            surviving_groups.push(leader.clone());
            continue;
        }
        let Some(fresh) = read_valid_rows(ports) else {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (kill_rows.len() + active_groups.len()).max(1),
            };
        };
        rows = fresh;
        let st = eval_group_state(&rows, leader, self_pid);
        if st.uncertain {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (st.members.len() + surviving_groups.len()).max(1),
            };
        }
        if st.reused || st.members.is_empty() {
            continue;
        }
        surviving_groups.push(leader.clone());
        if ports.signal(-(leader.pgid as i32), "SIGKILL").is_ok()
            && !kill_pids.contains(&leader.pid)
        {
            killed += 1;
        }
        kill_groups.push(leader.clone());
    }

    live = kill_rows;
    if !live.is_empty() || !kill_groups.is_empty() {
        ports.sleep(poll);
        let Some(fresh) = read_valid_rows(ports) else {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (live.len() + surviving_groups.len()).max(1),
            };
        };
        rows = fresh;
        let pair = match_targets(&rows, &live);
        live = pair.0;
        uncertain = pair.1;
        if !uncertain.is_empty()
            || surviving_groups
                .iter()
                .any(|l| eval_group_state(&rows, l, self_pid).uncertain)
        {
            return TerminateResult {
                confirmed: false,
                stopped,
                killed,
                remaining: (live.len() + uncertain.len()).max(1),
            };
        }
    }

    let un_reused: Vec<ProcessRow> = surviving_groups
        .into_iter()
        .filter(|l| !eval_group_state(&rows, l, self_pid).reused)
        .collect();
    let remaining = remaining_count(&live, &rows, &un_reused, self_pid);
    TerminateResult {
        confirmed: remaining == 0,
        stopped,
        killed,
        remaining,
    }
}
