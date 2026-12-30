# Add parking time

As a driver, I want to add minutes or clear the meter, so that I pay the exact fee.

## Acceptance criteria

1. **open-meter** Opening shows "0 min", "$0.00", "Ready", and "+15 min" and "Clear" buttons.
2. **add-time** Tapping "+15 min" shows "15 min" and "$0.50".
3. **max-limit** Tapping "+15 min" at 120 min keeps "120 min" and "$4.00" and shows "Max time reached".
4. **clear-meter** Tapping "Clear" resets to "0 min", "$0.00", and "Ready".
