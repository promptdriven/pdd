# Set a warning limit for lint

As a developer who runs `pdd lint` in CI, I want to set how many offline warnings a check allows, so that I can fail a build when warnings exceed that limit.

## Acceptance criteria

1. On a repository with two lint warnings and zero errors, `pdd lint` exits with code 0.
2. On the same repository, `pdd lint --fail-on-warning` exits with code 1.
3. On the same repository, `pdd lint --max-warnings 2` exits with code 0.
4. On the same repository, `pdd lint --max-warnings 1` exits with code 1.
5. On a repository with zero lint warnings and zero errors, `pdd lint --fail-on-warning` exits with code 0.
6. On a repository with two lint warnings and zero errors, `pdd lint --max-warnings 2 --fail-on-warning` exits with code 1.
