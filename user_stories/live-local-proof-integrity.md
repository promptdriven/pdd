# Guard proofs with offline hashes and mutation checks

As a developer relying on local proof receipts, I want stale prompt, Story, fixture, engine, or OS hashes to invalidate proof offline and a mutation check to catch weak Stories, so that stale or tautological proofs never look green.

## Acceptance criteria

1. **fresh-proof-hashes** Offline proof hash verification returns "current" with exit 0 when prompt, Story, fixtures, engine, and OS hashes all match, and stage-one `pdd test` omits the live-local hint.
2. **stale-hash-invalidates** Changing any of prompt, Story, fixtures, engine, or OS hashes marks the proof "stale" offline with affected clauses "Not proved" and exit 3, and causes stage-one `pdd test` to print "Run pdd test --live-local.".
3. **strong-story-kills-mutants** The weak-Story mutation check returns "strong", "Proved", and exit 0 when removing every rule from a prompt makes its owning Story fail.
4. **weak-story-flagged** The weak-Story mutation check returns "weak", "Failed", and exit 1 naming every surviving rule when removing a rule from a prompt still allows its owning Story to pass.
5. **incomplete-mutation-check** If a rule mutant could not be evaluated, the mutation check returns "not_proved", "Not proved", and exit 3 rather than passing.
