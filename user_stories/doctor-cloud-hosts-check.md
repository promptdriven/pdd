# Doctor reports hosts-file overrides and Cloud Accounts TLS reachability

As a developer diagnosing why PDD Cloud commands cannot reach `accounts.promptdriven.ai`, I want `pdd doctor` to check the OS hosts file and Cloud Accounts TLS reachability read-only, so that stale `/etc/hosts` or Windows `hosts` overrides and wrong certificates are flagged immediately while PDD still refuses to connect on a bad certificate.

## Acceptance criteria

1. **doctor-reports-hosts-and-cert-problem** When `/etc/hosts` maps `accounts.promptdriven.ai` to another HTTPS server and TLS verification fails, `pdd doctor` exits with code 1, reports both the wrong TLS certificate and the `/etc/hosts` line and IP address, ignores commented-out lines and partial hostnames, and writes zero files.
2. **doctor-detects-windows-hosts-override** On Windows (`Windows_NT`), `pdd doctor` inspects `%SystemRoot%\System32\drivers\etc\hosts` read-only, flags an active `accounts.promptdriven.ai` entry alongside any TLS error as actionable warnings, and writes zero files.
3. **doctor-clean-and-dns-advisory** With no active hosts-file override for the Cloud Accounts host, `pdd doctor` reports no hosts override (ignoring commented-out lines), passes cleanly when Cloud Accounts is reachable, and formats the exact plain-English DNS reason and next step as an advisory when name lookup fails, writing zero files.

## Rules to check

- `pdd doctor` stays strictly read-only. Forbidden: creating, modifying, or deleting any file during `pdd doctor`.
- `pdd doctor` never bypasses TLS verification on certificate mismatches. Forbidden: marking Cloud Accounts reachable when TLS verification fails.

```pdd-boundary
prompts/cli/doctor.prompt.md
prompts/cli/login-pool.prompt.md
```
