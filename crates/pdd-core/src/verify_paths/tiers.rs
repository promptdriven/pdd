// Prompt: prompts/cli/prove.prompt.md

//! Proof-tier classification and summary helpers for `verify.paths` / `verify.checks`.

use serde::Serialize;

pub fn classify_verify_path_tier(tier: Option<&str>, scope: Option<&str>) -> &'static str {
    if let Some(raw) = tier {
        match raw.trim().to_ascii_lowercase().as_str() {
            "simulated" => return "simulated",
            "real-host" => return "real-host",
            "local-live" => return "local-live",
            "adversarial" => return "adversarial",
            _ => {}
        }
    }
    if let Some(sc) = scope {
        match sc.trim().to_ascii_lowercase().as_str() {
            "adversarial" | "break-it" => return "adversarial",
            "real-host" | "integration" | "cross-part" | "cross_part" | "journey" | "e2e"
            | "end-to-end" | "end_to_end" => return "real-host",
            "simulated" | "unit" => return "simulated",
            _ => {}
        }
    }
    "simulated"
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ProofTierGroup {
    label: String,
    status: String,
    runs: Vec<String>,
}

impl ProofTierGroup {
    pub fn label(&self) -> &str {
        &self.label
    }

    pub fn status(&self) -> &str {
        &self.status
    }

    pub fn runs(&self) -> &[String] {
        &self.runs
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ProofTiersSummary {
    simulated: ProofTierGroup,
    #[serde(rename = "localLive", skip_serializing_if = "Option::is_none")]
    local_live: Option<ProofTierGroup>,
    #[serde(rename = "realHost")]
    real_host: ProofTierGroup,
    adversarial: ProofTierGroup,
}

impl ProofTiersSummary {
    pub fn simulated(&self) -> &ProofTierGroup {
        &self.simulated
    }

    pub fn local_live(&self) -> Option<&ProofTierGroup> {
        self.local_live.as_ref()
    }

    pub fn real_host(&self) -> &ProofTierGroup {
        &self.real_host
    }

    pub fn adversarial(&self) -> &ProofTierGroup {
        &self.adversarial
    }

    /// Promotes the `adversarial` tier to `adversarial (blind-consumer)=Proved` when a verified
    /// non-dry-run `pdd audit --blind` receipt matches the current HEAD and surface manifest SHA-256.
    pub fn with_blind_consumer_adversarial(mut self, manifest_sha256: &str) -> Self {
        let short = &manifest_sha256[..manifest_sha256.len().min(12)];
        self.adversarial.label = "adversarial (blind-consumer)".to_string();
        self.adversarial
            .runs
            .push(format!("pdd audit --blind (sha256:{short})"));
        if self.adversarial.status != "Failed" {
            self.adversarial.status = "Proved".to_string();
        }
        self
    }

    pub fn status_for(&self, tier: &str) -> &str {
        match tier {
            "simulated" => self.simulated.status(),
            "local-live" => self
                .local_live
                .as_ref()
                .map_or("Not proved", ProofTierGroup::status),
            "real-host" => self.real_host.status(),
            "adversarial" => self.adversarial.status(),
            _ => "Not proved",
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ProofTierTestInput<'a> {
    pub command: &'a str,
    pub ok: bool,
    pub timed_out: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ProofTierPathInput<'a> {
    pub id: &'a str,
    pub tier: Option<&'a str>,
    pub scope: Option<&'a str>,
    pub status: &'a str,
}

fn summarize_tier_group(
    label: &str,
    test_result: Option<&ProofTierTestInput<'_>>,
    paths: &[&ProofTierPathInput<'_>],
) -> ProofTierGroup {
    let mut runs = Vec::new();
    let mut has_failed = false;
    let mut has_proved = false;
    let mut has_not_proved = false;

    if let Some(tr) = test_result {
        runs.push(tr.command.to_string());
        if tr.timed_out {
            has_not_proved = true;
        } else if tr.ok {
            has_proved = true;
        } else {
            has_failed = true;
        }
    }
    for entry in paths {
        runs.push(entry.id.to_string());
        if entry.status == "failed" {
            has_failed = true;
        } else if entry.status == "proved" {
            has_proved = true;
        } else {
            has_not_proved = true;
        }
    }

    let status = if has_failed {
        "Failed"
    } else if has_proved && !has_not_proved {
        "Proved"
    } else {
        "Not proved"
    };
    ProofTierGroup {
        label: label.to_string(),
        status: status.to_string(),
        runs,
    }
}

pub fn summarize_proof_tiers(
    test_result: Option<&ProofTierTestInput<'_>>,
    path_results: &[ProofTierPathInput<'_>],
) -> ProofTiersSummary {
    let mut simulated_paths = Vec::new();
    let mut local_live_paths = Vec::new();
    let mut real_host_paths = Vec::new();
    let mut adversarial_paths = Vec::new();
    for entry in path_results {
        match classify_verify_path_tier(entry.tier, entry.scope) {
            "adversarial" => adversarial_paths.push(entry),
            "simulated" => simulated_paths.push(entry),
            "local-live" => local_live_paths.push(entry),
            _ => real_host_paths.push(entry),
        }
    }
    ProofTiersSummary {
        simulated: summarize_tier_group("simulated", test_result, &simulated_paths),
        local_live: (!local_live_paths.is_empty())
            .then(|| summarize_tier_group("local-live", None, &local_live_paths)),
        real_host: summarize_tier_group("real-host run", None, &real_host_paths),
        adversarial: summarize_tier_group("adversarial run", None, &adversarial_paths),
    }
}

pub fn format_proof_tiers_line(tiers: &ProofTiersSummary) -> String {
    if let Some(ref local_live) = tiers.local_live {
        format!(
            "Proof tiers: {}={}, {}={}, {}={}, {}={}",
            tiers.simulated.label,
            tiers.simulated.status,
            local_live.label,
            local_live.status,
            tiers.real_host.label,
            tiers.real_host.status,
            tiers.adversarial.label,
            tiers.adversarial.status
        )
    } else {
        format!(
            "Proof tiers: {}={}, {}={}, {}={}",
            tiers.simulated.label,
            tiers.simulated.status,
            tiers.real_host.label,
            tiers.real_host.status,
            tiers.adversarial.label,
            tiers.adversarial.status
        )
    }
}
