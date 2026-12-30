// Prompt: prompts/cli/key-helper.prompt.md

//! Path A offline local boundary: `PDD_TELEMETRY=0` enforcement, local quota table,
//! local optimizer seat selection, user-controlled auto-switching with manual pin/override
//! (never silently switching payers), and awake-machine reset visibility.
//!
//! Direct local work makes ZERO HTTP calls to PDD servers and works identically when all
//! PDD domains are blocked or unreachable.

use crate::store::assert_not_symlink;
use pdd_infra::fs_safe::{assert_safe_private_dir, write_atomic_private};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Provider {
    Codex,
    Claude,
    Agy,
}

impl Provider {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "codex" => Some(Self::Codex),
            "claude" => Some(Self::Claude),
            "agy" => Some(Self::Agy),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Codex => "codex",
            Self::Claude => "claude",
            Self::Agy => "agy",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PayerKind {
    PersonalSubscription,
    PaidApi,
    OrgSeat,
}

impl PayerKind {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "personal_subscription" | "personal" => Some(Self::PersonalSubscription),
            "paid_api" | "api" => Some(Self::PaidApi),
            "org_seat" | "org" => Some(Self::OrgSeat),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::PersonalSubscription => "personal_subscription",
            Self::PaidApi => "paid_api",
            Self::OrgSeat => "org_seat",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SeatStatus {
    Ready,
    Cooling,
    Paused,
    ReauthRequired,
}

/// Non-secret local metadata for one Path A provider login.
/// Raw credentials NEVER appear in this struct.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LocalSeatQuota {
    pub account_id: String,
    pub provider: Provider,
    pub label: String,
    pub payer_kind: PayerKind,
    pub status: SeatStatus,
    pub five_hour_used_percent: f64,
    pub weekly_used_percent: f64,
    pub five_hour_reset_at: Option<String>,
    pub weekly_reset_at: Option<String>,
    pub awake_reset_pending: bool,
    pub pinned: bool,
    pub auto_switch_enabled: bool,
    pub stored_locally_only: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct QuotaTableRow {
    pub account_id: String,
    pub provider: Provider,
    pub label: String,
    pub payer_kind: PayerKind,
    pub status: SeatStatus,
    pub five_hour_used_percent: f64,
    pub weekly_used_percent: f64,
    pub five_hour_reset_at: Option<String>,
    pub weekly_reset_at: Option<String>,
    pub awake_reset_pending: bool,
    pub awake_reset_visible: bool,
    pub next_reset_at: Option<String>,
    pub pinned: bool,
    pub stored_locally_only: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct QuotaTableReport {
    pub offline_only: bool,
    pub telemetry_disabled: bool,
    pub telemetry_calls: usize,
    pub as_of: String,
    pub seats: Vec<QuotaTableRow>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SelectionMode {
    Pinned,
    Override,
    Retained,
    AutoSwitched,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectSeatRequest {
    pub provider: Provider,
    pub current_account_id: Option<String>,
    pub pin_label: Option<String>,
    pub override_label: Option<String>,
    pub allow_payer_switch: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeatSelectionResult {
    pub selected_account_id: String,
    pub label: String,
    pub provider: Provider,
    pub payer_kind: PayerKind,
    pub mode: SelectionMode,
    pub pinned: bool,
    pub awake_reset_at: Option<String>,
    pub offline_only: bool,
    pub telemetry_calls: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OfflineError {
    SeatNotFound(String),
    SeatUnavailable(String),
    PayerSwitchRefused {
        from: PayerKind,
        to: PayerKind,
        suggested_label: String,
    },
    AllCooling(String),
    SymlinkRefused(String),
    Io(String),
}

impl OfflineError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::SeatNotFound(_) => "seat_not_found",
            Self::SeatUnavailable(_) => "seat_unavailable",
            Self::PayerSwitchRefused { .. } => "payer_switch_refused",
            Self::AllCooling(_) => "all_cooling",
            Self::SymlinkRefused(_) => "symlink_refused",
            Self::Io(_) => "seat_store_io_error",
        }
    }
}

impl std::fmt::Display for OfflineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::SeatNotFound(m)
            | Self::SeatUnavailable(m)
            | Self::AllCooling(m)
            | Self::SymlinkRefused(m)
            | Self::Io(m) => write!(f, "{}: {}", self.code(), m),
            Self::PayerSwitchRefused {
                from,
                to,
                suggested_label,
            } => write!(
                f,
                "payer_switch_refused: Refused silent payer switch from {} to {}; pass --override {} or --allow-payer-switch.",
                from.as_str(),
                to.as_str(),
                suggested_label
            ),
        }
    }
}

impl std::error::Error for OfflineError {}

/// Returns `true` when telemetry is disabled for Path A (`PDD_TELEMETRY=0` or unset).
/// Path A defaults timing telemetry OFF so direct local work executes with zero PDD network calls.
pub fn is_telemetry_disabled(env: &BTreeMap<String, String>) -> bool {
    match env.get("PDD_TELEMETRY").map(|v| v.trim().to_ascii_lowercase()) {
        None => true,
        Some(v) if v.is_empty() || v == "0" || v == "false" || v == "off" => true,
        Some(_) => false,
    }
}

/// Deterministic guard proving `telemetry_calls == 0` whenever `PDD_TELEMETRY=0` (or Path A default).
#[derive(Debug, Default)]
pub struct OfflineTelemetryGuard {
    emitted_calls: AtomicUsize,
}

impl OfflineTelemetryGuard {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn maybe_emit(&self, env: &BTreeMap<String, String>, _event: &str) -> bool {
        if is_telemetry_disabled(env) {
            return false;
        }
        // Path A direct local operations never emit telemetry regardless.
        false
    }

    pub fn calls(&self) -> usize {
        self.emitted_calls.load(Ordering::SeqCst)
    }
}

/// Atomic `0600` non-secret local seat store under Key Helper home.
pub struct LocalSeatStore {
    path: PathBuf,
}

impl LocalSeatStore {
    pub fn in_home(home: &Path) -> Self {
        Self {
            path: home.join("seats.json"),
        }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn load(&self) -> Result<Vec<LocalSeatQuota>, OfflineError> {
        if let Some(parent) = self.path.parent() {
            assert_not_symlink(parent).map_err(|e| OfflineError::SymlinkRefused(e.to_string()))?;
        }
        assert_not_symlink(&self.path).map_err(|e| OfflineError::SymlinkRefused(e.to_string()))?;
        if !self.path.exists() {
            return Ok(Vec::new());
        }
        let raw = fs::read_to_string(&self.path)
            .map_err(|e| OfflineError::Io(format!("read local seats failed: {e}")))?;
        serde_json::from_str(&raw)
            .map_err(|e| OfflineError::Io(format!("parse local seats failed: {e}")))
    }

    pub fn save(&self, seats: &[LocalSeatQuota]) -> Result<(), OfflineError> {
        if let Some(parent) = self.path.parent() {
            assert_not_symlink(parent).map_err(|e| OfflineError::SymlinkRefused(e.to_string()))?;
            assert_safe_private_dir(parent, false, None, "key-helper local seats")
                .map_err(|e| OfflineError::Io(format!("unsafe private dir: {e}")))?;
        }
        assert_not_symlink(&self.path).map_err(|e| OfflineError::SymlinkRefused(e.to_string()))?;
        let data = serde_json::to_vec_pretty(seats)
            .map_err(|e| OfflineError::Io(format!("serialize local seats failed: {e}")))?;
        write_atomic_private(&self.path, &data, 0o700, 0o600)
            .map_err(|e| OfflineError::Io(format!("write local seats failed: {e}")))
    }
}

pub fn earliest_reset_at(seat: &LocalSeatQuota) -> Option<String> {
    match (&seat.five_hour_reset_at, &seat.weekly_reset_at) {
        (Some(a), Some(b)) => Some(if a <= b { a.clone() } else { b.clone() }),
        (Some(a), None) => Some(a.clone()),
        (None, Some(b)) => Some(b.clone()),
        (None, None) => None,
    }
}

/// Builds the Path A local quota table with awake-machine reset visibility completely offline.
pub fn build_quota_table(
    seats: &[LocalSeatQuota],
    provider_filter: Option<Provider>,
    as_of: String,
    env: &BTreeMap<String, String>,
    telemetry_guard: &OfflineTelemetryGuard,
) -> QuotaTableReport {
    let _ = telemetry_guard.maybe_emit(env, "quota");
    let rows = seats
        .iter()
        .filter(|s| provider_filter.map(|p| s.provider == p).unwrap_or(true))
        .map(|s| {
            let next_reset = earliest_reset_at(s);
            let awake_reset_visible = s.awake_reset_pending || next_reset.is_some();
            QuotaTableRow {
                account_id: s.account_id.clone(),
                provider: s.provider,
                label: s.label.clone(),
                payer_kind: s.payer_kind,
                status: s.status,
                five_hour_used_percent: s.five_hour_used_percent,
                weekly_used_percent: s.weekly_used_percent,
                five_hour_reset_at: s.five_hour_reset_at.clone(),
                weekly_reset_at: s.weekly_reset_at.clone(),
                awake_reset_pending: s.awake_reset_pending,
                awake_reset_visible,
                next_reset_at: next_reset,
                pinned: s.pinned,
                stored_locally_only: true,
            }
        })
        .collect();

    QuotaTableReport {
        offline_only: true,
        telemetry_disabled: is_telemetry_disabled(env),
        telemetry_calls: telemetry_guard.calls(),
        as_of,
        seats: rows,
    }
}

/// Runs the local optimizer and user-controlled auto-switcher completely offline.
///
/// Rules:
/// 1. Explicit `--pin` or `--override` always wins (refusing missing, paused, or reauth seats).
/// 2. An existing pinned seat stays selected without auto-switching away.
/// 3. A healthy current seat is retained.
/// 4. Auto-switching strictly preserves `payer_kind` unless `allow_payer_switch` is true;
///    never silently switches from e.g. `personal_subscription` to `paid_api`.
/// 5. Among eligible ready same-payer candidates with `auto_switch_enabled == true`, selects the
///    lowest `weekly_used_percent`, then lowest `five_hour_used_percent`, then earliest
///    `weekly_reset_at` (nulls last), then lexical `label`.
pub fn select_local_seat(
    seats: &mut [LocalSeatQuota],
    req: &SelectSeatRequest,
    env: &BTreeMap<String, String>,
    telemetry_guard: &OfflineTelemetryGuard,
) -> Result<SeatSelectionResult, OfflineError> {
    let _ = telemetry_guard.maybe_emit(env, "select");

    // 1. Explicit --pin or --override
    if let Some(target_label) = req.pin_label.as_deref().or(req.override_label.as_deref()) {
        let is_pin = req.pin_label.is_some();
        let target_idx = seats
            .iter()
            .position(|s| s.provider == req.provider && s.label == target_label)
            .ok_or_else(|| {
                OfflineError::SeatNotFound(format!(
                    "no local {} seat matching label '{target_label}'",
                    req.provider.as_str()
                ))
            })?;
        match seats[target_idx].status {
            SeatStatus::Paused | SeatStatus::ReauthRequired => {
                return Err(OfflineError::SeatUnavailable(format!(
                    "seat '{target_label}' is paused or requires reauth"
                )));
            }
            SeatStatus::Ready | SeatStatus::Cooling => {}
        }
        if is_pin {
            for seat in seats.iter_mut() {
                if seat.provider == req.provider {
                    seat.pinned = false;
                }
            }
            seats[target_idx].pinned = true;
        }
        let chosen = &seats[target_idx];
        return Ok(SeatSelectionResult {
            selected_account_id: chosen.account_id.clone(),
            label: chosen.label.clone(),
            provider: chosen.provider,
            payer_kind: chosen.payer_kind,
            mode: if is_pin {
                SelectionMode::Pinned
            } else {
                SelectionMode::Override
            },
            pinned: chosen.pinned,
            awake_reset_at: earliest_reset_at(chosen),
            offline_only: true,
            telemetry_calls: telemetry_guard.calls(),
        });
    }

    // 2. Existing pinned seat
    if let Some(pinned_seat) = seats.iter().find(|s| {
        s.provider == req.provider
            && s.pinned
            && matches!(s.status, SeatStatus::Ready | SeatStatus::Cooling)
    }) {
        return Ok(SeatSelectionResult {
            selected_account_id: pinned_seat.account_id.clone(),
            label: pinned_seat.label.clone(),
            provider: pinned_seat.provider,
            payer_kind: pinned_seat.payer_kind,
            mode: SelectionMode::Pinned,
            pinned: true,
            awake_reset_at: earliest_reset_at(pinned_seat),
            offline_only: true,
            telemetry_calls: telemetry_guard.calls(),
        });
    }

    // 3. Healthy current seat retained
    if let Some(current_id) = req.current_account_id.as_deref() {
        if let Some(current) = seats.iter().find(|s| {
            s.provider == req.provider
                && s.account_id == current_id
                && s.status == SeatStatus::Ready
        }) {
            return Ok(SeatSelectionResult {
                selected_account_id: current.account_id.clone(),
                label: current.label.clone(),
                provider: current.provider,
                payer_kind: current.payer_kind,
                mode: SelectionMode::Retained,
                pinned: false,
                awake_reset_at: earliest_reset_at(current),
                offline_only: true,
                telemetry_calls: telemetry_guard.calls(),
            });
        }
    }

    // 4. Determine origin payer boundary
    let origin_payer = req
        .current_account_id
        .as_deref()
        .and_then(|cid| {
            seats
                .iter()
                .find(|s| s.provider == req.provider && s.account_id == cid)
                .map(|s| s.payer_kind)
        })
        .or_else(|| {
            let cooling: Vec<PayerKind> = seats
                .iter()
                .filter(|s| s.provider == req.provider && s.status == SeatStatus::Cooling)
                .map(|s| s.payer_kind)
                .collect();
            if cooling.len() == 1 {
                Some(cooling[0])
            } else {
                None
            }
        });

    let ready_auto: Vec<&LocalSeatQuota> = seats
        .iter()
        .filter(|s| {
            s.provider == req.provider && s.status == SeatStatus::Ready && s.auto_switch_enabled
        })
        .collect();

    let mut eligible: Vec<&LocalSeatQuota> = ready_auto
        .iter()
        .copied()
        .filter(|s| {
            req.allow_payer_switch
                || origin_payer.map(|op| s.payer_kind == op).unwrap_or(true)
        })
        .collect();

    if eligible.is_empty() {
        if let (Some(from_payer), Some(other)) = (origin_payer, ready_auto.first()) {
            return Err(OfflineError::PayerSwitchRefused {
                from: from_payer,
                to: other.payer_kind,
                suggested_label: other.label.clone(),
            });
        }
        return Err(OfflineError::AllCooling(format!(
            "no ready local {} seat available",
            req.provider.as_str()
        )));
    }

    eligible.sort_by(|a, b| {
        a.weekly_used_percent
            .total_cmp(&b.weekly_used_percent)
            .then_with(|| a.five_hour_used_percent.total_cmp(&b.five_hour_used_percent))
            .then_with(|| match (&a.weekly_reset_at, &b.weekly_reset_at) {
                (Some(ra), Some(rb)) => ra.cmp(rb),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => std::cmp::Ordering::Equal,
            })
            .then_with(|| a.label.cmp(&b.label))
    });

    let chosen = eligible[0];
    Ok(SeatSelectionResult {
        selected_account_id: chosen.account_id.clone(),
        label: chosen.label.clone(),
        provider: chosen.provider,
        payer_kind: chosen.payer_kind,
        mode: SelectionMode::AutoSwitched,
        pinned: false,
        awake_reset_at: earliest_reset_at(chosen),
        offline_only: true,
        telemetry_calls: telemetry_guard.calls(),
    })
}
