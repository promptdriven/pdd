# Parcel Locker: map

Sentence: "Couriers drop off parcels at a lobby kiosk and tenants pick them up with a one-time code."
Size: small (3 CORE Stories, 2 parts)

## Parts

| Part | Folder | What it is |
|---|---|---|
| kiosk | `prompts/kiosk/` | User-facing lobby screen for drop-off and pickup |
| server | `prompts/server/` | Headless service storing bays and pickup codes |

## Screens

| Screen | Part | Purpose | States | Drawing |
|---|---|---|---|---|
| Pickup | kiosk | Enter pickup code and unlock bay | ready, unlocked, invalid-code | - |

## Stories

| Id | Part | Story | Tag |
|---|---|---|---|
| S1 | server | As a courier, I want to reserve a bay and issue a code, so that a parcel is stored safely. | CORE |
| S2 | kiosk | As a tenant, I want to enter my code to unlock my bay, so that I can collect my parcel. | CORE |
| S3 | server | As a tenant, I want an expired or wrong code refused, so that nobody else opens my bay. | CORE |
| S4 | server | As a manager, I want daily overdue summaries, so that unclaimed bays are cleared. | LATER |

## Journeys

| Id | Journey | Stories |
|---|---|---|
| J1 | Drop off a parcel and pick it up with the issued code | S1, S2 |

## Questions

| Id | Question | Recommendation | Example | Answer |
|---|---|---|---|---|
| Q1 | How long is a pickup code valid? | 72 hours from drop-off | Mon 09:00 -> Thu 09:00 | |
