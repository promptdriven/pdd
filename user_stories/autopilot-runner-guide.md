# Check which runner Autopilot selects

As a maintainer setting up Autopilot, I want to check which runner my machine will use so I can confirm it detects Herdr.

## Acceptance criteria

1. **herdr-selected** When Herdr is installed, `pdd autopilot --json` exits `0` and reports `herdr_detected: true` and `active_runner: "herdr"`.
2. **subagents-selected** When Herdr is unavailable, `pdd autopilot --json` exits `0` and reports `herdr_detected: false` and `active_runner: "subagents"`.
