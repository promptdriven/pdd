# Return a borrowed book

As a librarian, I want to mark a book returned by loan number, so that the borrower avoids a late fee.

## Acceptance criteria

1. **return-loan** `loan return 4` prints "Returned #4: Dune", exits 0, and marks loan #4 returned.
2. **other-loan** Loan #1 stays checked out.
3. **missing-loan** `loan return 9` prints "loan: no loan #9" to stderr, exits 1, and writes nothing.
