# Scope hosted uploads in pdd.json

As a maintainer of a private repository, I want to declare `runtime.root` and `runtime.upload_allowlist` in `pdd.json`, so that hosted Prompt Interpreter runs only upload allowlisted regular files and never leak application source code or follow symlinks.

## Acceptance criteria

1. **parse-runtime-scope** Parsing `{"runtime":{"root":"runtime","upload_allowlist":["runtime/prompts/**","runtime/tests/*.json"]}}` returns `configured: true`, `root: "runtime/"`, and the two allowlist patterns.
2. **reject-unknown-or-traversal-config** Parsing `{"runtime":{"allowlist":["runtime/**"]}}` or `{"runtime":{"root":"../outside"}}` fails closed with `runtime-config-invalid`.
3. **allow-matching-paths-only** With `root: "runtime/"` and `upload_allowlist: ["runtime/prompts/**","runtime/tests/*.json"]`, `runtime/prompts/billing.prompt.md` is allowed while `src/billing.py` and `runtime/notes/draft.md` are denied.
4. **block-protected-paths-under-glob** Even when `upload_allowlist` includes `runtime/**`, `runtime/.env` and `.pdd/cache/test/run.json` are denied with `protected-path`.
5. **reject-symlinks-fail-closed** Validating an upload set containing `runtime/prompts/leak.prompt.md` with `is_symlink: true` returns `ok: false`, empty `allowed_paths`, and `runtime-upload-symlink`.
6. **intersect-with-workspace-policy** When both `runtime.upload_allowlist` (`["runtime/**"]`) and `workspace_allowed_paths` (`["runtime/prompts/"]`) are configured, `runtime/prompts/billing.prompt.md` is allowed while `runtime/tests/billing.json` is denied with `outside-workspace`.

## Rules to check

- Malformed `runtime` keys or traversal segments fail closed. Forbidden: silently treating invalid `runtime` config as unconfigured.
- Symlinks and unallowlisted paths fail the entire upload set. Forbidden: returning partial `allowed_paths` when any entry is rejected.
