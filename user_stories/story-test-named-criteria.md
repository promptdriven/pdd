# Split Story tests with named criteria

As a developer maintaining Story tests, I want to split the examples across files so I can run one group quickly and see what it covers.

## Acceptance criteria

1. **split-coverage** `pdd lint tests/echo.json` accepts the two promises "return-red" and "return-blue" when each has an exact check across `tests/echo.json` and `tests/echo.blue.json`.
2. **keep-names** Moving "return-blue" before "return-red" keeps each check connected to the same promise.
3. **missing-companion** Removing `tests/echo.blue.json` leaves "return-blue" uncovered.
4. **legacy-warning** The same valid tests using older numbered criteria still pass lint with one "Switch Story criteria and tests to named criteria" warning.
