# Set a warning limit for lint

As a developer who runs `pdd lint` in CI, I want to set how many offline warnings a check allows, so that I can fail a build when warnings exceed that limit.

## Acceptance criteria

1. **allow-warnings-by-default** On a repository with two lint warnings and zero errors, `pdd lint` exits with code 0.
2. **fail-on-warnings** On the same repository, `pdd lint --fail-on-warning` exits with code 1.
3. **allow-warnings-at-limit** On the same repository, `pdd lint --max-warnings 2` exits with code 0.
4. **reject-warnings-over-limit** On the same repository, `pdd lint --max-warnings 1` exits with code 1.
5. **allow-advisory-reminder** With only the reminder to migrate numbered Story criteria and zero errors, `pdd lint --fail-on-warning` exits with code 0.
6. **apply-stricter-warning-limit** On a repository with two lint warnings and zero errors, `pdd lint --max-warnings 2 --fail-on-warning` exits with code 1.
