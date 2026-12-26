# Gate real hardware and live accounts with human approval

As a developer testing against an Android XR headset or live external account, I want PDD to keep unrun real needs honestly marked Not proved and require fresh biometric or passkey approval per run, so that an agent typing y can never trigger real hardware or paid actions.

## Acceptance criteria

1. **unrun-real-honest** Without `--real android-xr`, `pdd prove --json` does not execute the `real` need, labels the clause "Not proved" with exact reason "real need android-xr requires --real android-xr and human approval.", and exits 3.
2. **real-requires-human-auth** `pdd test my-app --live-local --real android-xr --json` displays target `android-xr:adb-01` and limit `2/run, 10/24h`, verifies fresh Touch ID, Windows Hello, or passkey approval, and exits 0 with "Proved" when verified.
3. **stdin-yes-never-approves-real** Piped `yes` on stdin never approves a `real` need when human verification fails: PDD starts zero sandbox runs, keeps the clause "Not proved" with an exact reason, and exits 3.
4. **unknown-need-fails-closed** An unrecognized dependency kind fails closed until explicitly approved per run by a human (never auto-approved by typing `y`), keeping the clause "Not proved" with an exact reason and exit 3.
5. **doctor-shows-real-need** `pdd doctor --json` lists "Run real need android-xr manually with --real android-xr." under optional without running the device or failing doctor when safe needs are ready.
