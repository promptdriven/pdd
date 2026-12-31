// Prompt: prompts/cli/billing.prompt.md

//! CA SB 122 first-use billing location validation and non-sensitive `~/.pdd/billing-location.json` store.

use pdd_infra::fs_safe::write_atomic_private;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::fs;
use std::path::{Path, PathBuf};

const US_STATE_CODES: &[&str] = &[
    "AL", "AK", "AZ", "AR", "CA", "CO", "CT", "DE", "DC", "FL", "GA", "HI", "ID", "IL", "IN", "IA",
    "KS", "KY", "LA", "ME", "MD", "MA", "MI", "MN", "MS", "MO", "MT", "NE", "NV", "NH", "NJ", "NM",
    "NY", "NC", "ND", "OH", "OK", "OR", "PA", "RI", "SC", "SD", "TN", "TX", "UT", "VT", "VA", "WA",
    "WV", "WI", "WY",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BillingLocation {
    pub country: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub postal_code: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub city: Option<String>,
    #[serde(default = "default_use")]
    pub r#use: String,
}

fn default_use() -> String {
    "personal".to_string()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedSourcing {
    pub location: BillingLocation,
    pub sourcing_payload: Value,
    pub jurisdiction: String,
    pub is_california: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourcingError {
    pub missing_fields: Vec<String>,
    pub detail: String,
}

fn is_valid_iso2_country(code: &str) -> bool {
    code.len() == 2 && code.bytes().all(|b| b.is_ascii_uppercase())
}

fn is_valid_us_zip(zip: &str) -> bool {
    let bytes = zip.as_bytes();
    if bytes.len() == 5 {
        return bytes.iter().all(u8::is_ascii_digit);
    }
    if bytes.len() == 10 && bytes[5] == b'-' {
        return bytes[..5].iter().all(u8::is_ascii_digit)
            && bytes[6..].iter().all(u8::is_ascii_digit);
    }
    false
}

/// Validates and normalizes CA SB 122 first-use location fields into the exact
/// `sourcing.first_use_address` payload expected by `pdd_cloud` `tax_engine.py`.
pub fn validate_billing_sourcing(
    country: Option<&str>,
    state: Option<&str>,
    postal_code: Option<&str>,
    city: Option<&str>,
    use_kind: Option<&str>,
) -> Result<ValidatedSourcing, SourcingError> {
    let norm_country = country.unwrap_or("").trim().to_ascii_uppercase();
    if !is_valid_iso2_country(&norm_country) {
        return Err(SourcingError {
            missing_fields: vec!["country".to_string()],
            detail: "Enter a valid 2-letter country code (e.g. US, GB, CA).".to_string(),
        });
    }

    let norm_use = match use_kind.map(str::trim).filter(|s| !s.is_empty()) {
        None => "personal".to_string(),
        Some(v) if v.eq_ignore_ascii_case("personal") => "personal".to_string(),
        Some(v) if v.eq_ignore_ascii_case("business") => "business".to_string(),
        Some(_) => {
            return Err(SourcingError {
                missing_fields: vec!["use".to_string()],
                detail: "Choose personal or business for --use.".to_string(),
            });
        }
    };

    let clean_city: Option<String> = city
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.chars().take(100).collect());

    if norm_country == "US" {
        let norm_state = state.unwrap_or("").trim().to_ascii_uppercase();
        let norm_zip = postal_code.unwrap_or("").trim().to_string();
        let mut missing = Vec::new();
        if !US_STATE_CODES.contains(&norm_state.as_str()) {
            missing.push("state".to_string());
        }
        if !is_valid_us_zip(&norm_zip) {
            missing.push("postal_code".to_string());
        }
        if !missing.is_empty() {
            let detail = if missing.len() == 2 {
                "US purchases require a valid 2-letter US state and 5-digit ZIP code (e.g. --state CA --zip 94105)."
                    .to_string()
            } else if missing[0] == "state" {
                "Enter a valid 2-letter US state code (e.g. CA, NY).".to_string()
            } else {
                "Enter a valid 5-digit US ZIP code (e.g. 94105).".to_string()
            };
            return Err(SourcingError {
                missing_fields: missing,
                detail,
            });
        }
        let mut addr = Map::new();
        addr.insert("country".to_string(), Value::String("US".to_string()));
        addr.insert("state".to_string(), Value::String(norm_state.clone()));
        addr.insert("postal_code".to_string(), Value::String(norm_zip.clone()));
        if let Some(ref c) = clean_city {
            addr.insert("city".to_string(), Value::String(c.clone()));
        }
        let is_california = norm_state == "CA";
        let jurisdiction = format!("US-{norm_state}");
        return Ok(ValidatedSourcing {
            location: BillingLocation {
                country: "US".to_string(),
                state: Some(norm_state),
                postal_code: Some(norm_zip),
                city: clean_city,
                r#use: norm_use,
            },
            sourcing_payload: json!({ "first_use_address": Value::Object(addr) }),
            jurisdiction,
            is_california,
        });
    }

    let clean_postal: Option<String> = postal_code
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.chars().take(32).collect());
    let mut addr = Map::new();
    addr.insert("country".to_string(), Value::String(norm_country.clone()));
    if let Some(ref c) = clean_city {
        addr.insert("city".to_string(), Value::String(c.clone()));
    }
    if let Some(ref p) = clean_postal {
        addr.insert("postal_code".to_string(), Value::String(p.clone()));
    }
    Ok(ValidatedSourcing {
        location: BillingLocation {
            country: norm_country.clone(),
            state: None,
            postal_code: clean_postal,
            city: clean_city,
            r#use: norm_use,
        },
        sourcing_payload: json!({ "first_use_address": Value::Object(addr) }),
        jurisdiction: norm_country,
        is_california: false,
    })
}

pub fn billing_location_path(home: &Path) -> PathBuf {
    home.join(".pdd").join("billing-location.json")
}

/// Reads `<home>/.pdd/billing-location.json` while ignoring missing files and symlinks.
pub fn read_saved_billing_location(home: &Path) -> Option<BillingLocation> {
    let dir = home.join(".pdd");
    let dir_meta = fs::symlink_metadata(&dir).ok()?;
    if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
        return None;
    }
    let path = billing_location_path(home);
    let file_meta = fs::symlink_metadata(&path).ok()?;
    if file_meta.file_type().is_symlink() || !file_meta.file_type().is_file() {
        return None;
    }
    let text = fs::read_to_string(&path).ok()?;
    let loc: BillingLocation = serde_json::from_str(&text).ok()?;
    let validated = validate_billing_sourcing(
        Some(&loc.country),
        loc.state.as_deref(),
        loc.postal_code.as_deref(),
        loc.city.as_deref(),
        Some(&loc.r#use),
    )
    .ok()?;
    Some(validated.location)
}

/// Writes `<home>/.pdd/billing-location.json` atomically with mode `0600`, refusing symlinks.
pub fn write_saved_billing_location(home: &Path, loc: &BillingLocation) -> Result<(), String> {
    let dir = home.join(".pdd");
    if let Ok(meta) = fs::symlink_metadata(&dir) {
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            return Err(
                "Refused to write billing location: ~/.pdd is not a regular directory.".to_string(),
            );
        }
    }
    let path = billing_location_path(home);
    if let Ok(meta) = fs::symlink_metadata(&path) {
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return Err(
                "Refused to write billing location: ~/.pdd/billing-location.json is a symlink or non-regular file."
                    .to_string(),
            );
        }
    }
    let serialized = serde_json::to_string_pretty(loc)
        .map_err(|e| format!("Could not serialize billing location: {e}"))?;
    let content = format!("{serialized}\n");
    write_atomic_private(&path, content.as_bytes(), 0o700, 0o600)
        .map_err(|e| format!("Could not save ~/.pdd/billing-location.json: {e}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn validates_us_and_non_us_locations_and_rejects_missing_fields() {
        let ca = validate_billing_sourcing(Some("us"), Some("ca"), Some("94105"), None, None)
            .expect("valid CA");
        assert!(ca.is_california);
        assert_eq!(ca.jurisdiction, "US-CA");
        assert_eq!(
            ca.sourcing_payload["first_use_address"]["postal_code"],
            "94105"
        );

        let gb = validate_billing_sourcing(
            Some("gb"),
            None,
            Some("SW1A 1AA"),
            Some("London"),
            Some("business"),
        )
        .expect("valid GB");
        assert!(!gb.is_california);
        assert_eq!(gb.jurisdiction, "GB");
        assert_eq!(gb.location.r#use, "business");

        let err = validate_billing_sourcing(Some("US"), None, None, None, None).unwrap_err();
        assert_eq!(err.missing_fields, vec!["state", "postal_code"]);

        let err2 = validate_billing_sourcing(None, None, None, None, None).unwrap_err();
        assert_eq!(err2.missing_fields, vec!["country"]);
    }

    #[test]
    fn saved_location_roundtrip_and_symlink_refusal() {
        let tmp = tempdir().unwrap();
        let valid = validate_billing_sourcing(Some("US"), Some("NY"), Some("10001"), None, None)
            .unwrap()
            .location;
        write_saved_billing_location(tmp.path(), &valid).unwrap();
        let loaded = read_saved_billing_location(tmp.path()).expect("read back");
        assert_eq!(loaded, valid);

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(billing_location_path(tmp.path()))
                .unwrap()
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(mode, 0o600);

            let sym_home = tempdir().unwrap();
            let pdd_dir = sym_home.path().join(".pdd");
            fs::create_dir_all(&pdd_dir).unwrap();
            let target = sym_home.path().join("outside.json");
            fs::write(&target, "{}").unwrap();
            std::os::unix::fs::symlink(&target, pdd_dir.join("billing-location.json")).unwrap();
            assert!(read_saved_billing_location(sym_home.path()).is_none());
            assert!(write_saved_billing_location(sym_home.path(), &valid).is_err());
        }
    }
}
