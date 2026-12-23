# Consolidate extra upload sources into pdd.json

As a maintainer of a PDD repository, I want to declare extra included upload files under `runtime.include` in `pdd.json` while keeping existing `pdd-source.json` files working with a soft deprecation warning, so that repository configuration stays in one optional file.

## Acceptance criteria

1. **parse-runtime-include** Parsing `{"runtime":{"include":["docs/shared-policy.md","data/menu.json"]}}` returns `configured: false`, `root: null`, `upload_allowlist: null`, and `include: ["docs/shared-policy.md","data/menu.json"]`, and resolving without `pdd-source.json` returns `source: "pdd.json"` with `warning: null`.
2. **reject-unsafe-runtime-include** Parsing `{"runtime":{"include":["../secret.txt"]}}`, `{"runtime":{"include":["docs/*.md"]}}`, or `{"runtime":{"include":[".env"]}}` fails closed with `runtime-config-invalid`.
3. **fallback-legacy-pdd-source** When `pdd.json` omits `runtime.include` and `pdd-source.json` contains `{"include":["docs/shared-policy.md"]}`, resolving returns `include: ["docs/shared-policy.md"]`, `source: "pdd-source.json"`, and the soft deprecation warning pointing to `runtime.include` in `pdd.json`.
4. **prefer-pdd-json-over-legacy** When `pdd.json` sets `runtime.include` to `["data/menu.json"]` and `pdd-source.json` contains `{"include":["docs/old.md"]}`, resolving returns `include: ["data/menu.json"]`, `source: "pdd.json"`, and a deprecation warning noting `pdd-source.json` is ignored.
5. **keep-pdd-json-optional** When neither `pdd.json` `runtime.include` nor `pdd-source.json` is present, resolving returns `include: null`, `source: "none"`, and `warning: null`.

## Rules to check

- Traversal segments, globs, and protected paths in `runtime.include` or `pdd-source.json` fail closed. Forbidden: silently admitting unsafe paths or falling back to unscoped defaults.
- Repositories with neither `pdd.json` nor `pdd-source.json` emit zero deprecation warnings. Forbidden: requiring `pdd.json` in standard repositories.
