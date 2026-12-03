//! Autopilot incident pipelines: report drafts & cross-version dedup,
//! post-merge regression scanning & flake ledger, and 4-bucket Ladder-of-Fixes investigator.

pub mod investigator;
pub mod regressions;
pub mod reports;
