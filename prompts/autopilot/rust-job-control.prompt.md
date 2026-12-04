---
kind: native-only
reason: Job registration, activity publication and cancellation are local filesystem effects.
---

# Native Autopilot job control

Create a private, unique job identity under the Autopilot state root for each active issue worker. The worker registry associates the identity with the issue and repository. A job file stores an ISO-8601 last activity timestamp. Update it at stage start and when provider stdout or stderr produces bytes, coalescing repeated writes. Keep no provider text in the job files.

Status shows each live issue worker and its last activity. Use the worker start timestamp for records without an activity file. A stop request for one active issue writes a marker for that exact job identity. Repeat requests are harmless. If the issue has no matching active job, report a nonzero exit. A request leaves other issues and the repository runner setting alone.

The job owner reads its marker while waiting for the provider and between stages. Terminate and reap only the active provider group and reach the existing worktree cleanup without publishing the stopped job. Provider exits and cleanup discard the activity state on job completion. A later job for the same issue receives a fresh identity and ignores stale markers. Never signal the shared tick process or a PID read from persistent state.

Verify with real child processes that output advances the visible timestamp and that stopping one worker leaves another worker running.
