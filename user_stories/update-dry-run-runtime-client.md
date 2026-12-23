# Preview managed runtime-client updates during dry-run

As a developer running PDD in a terminal, I want `pdd update --dry-run` to preview available `@promptdriven/runtime-client` updates separately from the CLI version, so that an up-to-date CLI never hides a newer compatible runtime client.

## Acceptance criteria

1. **managed-update-available** With `pdd update --dry-run` on active managed `@promptdriven/runtime-client` "2.5.0" and registry versions `["2.5.0", "2.6.0", "2.7.0-beta.1", "3.0.0"]`, PDD reports `status: "update_available"`, `active_version: "2.5.0"`, `latest_compatible: "2.6.0"`, `apply_command: "pdd update"`, `writes_marker: false`, `writes_files: false`, and a line naming "2.5.0", "2.6.0", and "pdd update". With no client installed it reports `active_version: null`, `active_source: "none"`, and the same available "2.6.0". With `PDD_RUNTIME_CLIENT_HINT_VERSION=2.6.0` and an additional published "2.8.0", the preview reports "2.6.0" and `pdd update` installs "2.6.0". With `--json`, the preview puts this result under `runtime_client` alongside the `cli` release check.
2. **already-up-to-date** With active managed "2.6.0" and registry versions `["2.5.0", "2.6.0", "3.0.0"]`, PDD reports `status: "up_to_date"`, `latest_compatible: "2.6.0"`, `apply_command: null`, `writes_marker: false`, and `writes_files: false`.
3. **explicit-override-preserved** With `active_source: "override"`, `active_version: "2.5.0"`, `override_path: "/opt/dev/runtime-client"`, and registry `["2.6.0"]`, PDD reports `status: "override"`, `latest_compatible: null`, `apply_command: null`, `writes_marker: false`, `writes_files: false`, and a line naming "PDD_RUNTIME_CLIENT_PATH", "/opt/dev/runtime-client", and "The override stays in effect".
4. **offline-registry-reports-unavailable** With active managed "2.5.0" and `registry_available: false`, PDD reports `status: "check_unavailable"`, `active_version: "2.5.0"`, `latest_compatible: null`, `apply_command: null`, `writes_marker: false`, `writes_files: false`, and a line containing "could not be completed".
5. **prerelease-and-major-ignored** With active managed "2.6.0" and registry `["2.6.0", "2.7.0-rc.1", "3.0.0", "not-a-semver"]`, PDD reports `status: "up_to_date"`, `latest_compatible: "2.6.0"`, `apply_command: null`, `writes_marker: false`, and `writes_files: false`.
6. **no-install-flag-respected** With active bundled "2.5.0", `no_install: true`, and registry `["2.6.0"]`, PDD reports `status: "install_disabled"`, `latest_compatible: null`, `apply_command: null`, `writes_marker: false`, and `writes_files: false`.

## What must not change

- Dry-run preview never modifies `~/.pdd/runtime-client/current`, bundled or installed skills, `release-check.json`, or the `last-npm-check` background timestamp.
- Normal interactive commands keep their existing 24-hour background refresh schedule.
