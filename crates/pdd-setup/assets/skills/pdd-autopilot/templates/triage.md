# Triage rules for this repository

Autopilot loads this file from `origin/<base>` and applies it on top of the general classifier. Keep each rule one line. Write rules for classes of issues, never for one issue number.

## What belongs here (`ready` or `needs-beef`)

- `<directories or components this repository owns>`

## Somewhere else (`cross-repo`)

- `<component or service that lives in another repository>` — name the repository only if it is public.

## No pull request can do it (`out-of-scope`)

- Account, billing, or access requests.
- Operations on hosted services, meetings, and planning notes.

## A person decides (`needs-person`)

- Changes to a public command, flag, file format, or API contract that would break existing users.
- Anything that spends money or changes a security boundary.

## Rule log

| Date | Rule added | Flag that caused it |
|---|---|---|
