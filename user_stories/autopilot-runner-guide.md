# Check Autopilot's runner and run settings

As a maintainer setting up Autopilot, I want to see the active runner and profile settings so I know where my run will save its records.

## Acceptance criteria

1. **herdr-selected** When Herdr is installed and the caller is attached to a live session, `pdd autopilot --json` exits `0` and reports `herdr_detected: true` and `active_runner: "herdr"`.
2. **subagents-selected** When Herdr is unavailable, `pdd autopilot --json` exits `0` and reports `herdr_detected: false` and `active_runner: "subagents"`.
3. **headless-fallback** When Herdr is installed and there is no live attachment, the guide reports `herdr_detected: true`, `herdr_session_active: false`, and `active_runner: "subagents"` with empty stderr.
4. **explicit-profile** A profile choosing `runner: exec`, `mode: observe`, `reviewer_cli: claude` and `state_root: /var/local/autopilot-runs` shows those values even on an attached Herdr host.
5. **invalid-profile** An invalid explicit profile exits `1` with `invalid_profile` and selects no runner.
