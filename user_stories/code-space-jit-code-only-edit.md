# Keep the approved price while editing cart code

As a checkout developer, I want to try my saved cart changes immediately while PDD checks them against the approved prices, so that a bug cannot redefine a discount.

## Acceptance criteria

1. **save-first** When I save cart revision "c2" in an active PDD workspace, PDD withdraws proof for cart and its caller checkout, cancels obsolete builds and queues reverse sync before another call or usage hint. Profile stays untouched. A permitted, explicitly bound development call shows "unverified" and supplies no prompt proof.
2. **review-refactor** PDD captures fresh observations and independent challenges before refreshing the owner, Story links and cases privately. A matching 1000-cent result keeps the prompt unchanged and refreshes provenance for review without publishing.
3. **price-control** A 900-cent regular cart blocks promotion and further use. PDD keeps the failing cart and proposed 900 separate from the approved 1000. An approved 900-cent premium price still leaves regular carts at 1000.
4. **protect-edits** During capture, another code save, an independent prompt edit or a tracked edit under newer private code shows "conflict". Restart preserves work. Late replies and PDD's own writes cannot overwrite edits, trigger another generation or charge twice.
5. **limit-scope** Opening, resuming or dispatching catches missed edits even with automatic generation off. Removing the owner or implementation and changing only a dependency never trigger first builds or adoption.
6. **keep-pending** Incomplete saves wait for a complete revision. Missing grants, resources or budget and offline or code-only policy show a reason and keep pending work without spending.
