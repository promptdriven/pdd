// Test only: npm test runs the JavaScript pdd-codex in src/ through bin/pdd-codex.mjs until src/ is deleted.
// The JS CLI reads its own entry path from argv[1], as when it ran inside bin/pdd-codex.mjs.
if (process.env.PDD_PACKAGE_ROOT) process.argv[1] = require('node:path').join(process.env.PDD_PACKAGE_ROOT, 'bin', 'pdd-codex.mjs');
// The in-process JS CLI never saw the launcher variables; keep them from its children too.
for (const key of ['PDD_LAUNCHER', 'PDD_PACKAGE_ROOT', 'PDD_NODE_EXEC_PATH']) delete process.env[key];
import('../../../src/pdd-codex.mjs').then(async ({ runPddCodexCli }) => {
  const io = { cwd: process.cwd(), env: process.env, stdin: process.stdin, stdout: process.stdout, stderr: process.stderr };
  process.exitCode = (await runPddCodexCli(process.argv.slice(2), io)).exitCode;
});
