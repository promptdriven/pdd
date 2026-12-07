// Test only: npm test runs the JavaScript pdd-claude in src/ through bin/pdd-claude.mjs until src/ is deleted.
// The JS CLI reads its own entry path from argv[1], as when it ran inside bin/pdd-claude.mjs.
if (process.env.PDD_PACKAGE_ROOT) process.argv[1] = require('node:path').join(process.env.PDD_PACKAGE_ROOT, 'bin', 'pdd-claude.mjs');
// The in-process JS CLI never saw the launcher variables; keep them from its children too.
for (const key of ['PDD_LAUNCHER', 'PDD_PACKAGE_ROOT', 'PDD_NODE_EXEC_PATH']) delete process.env[key];
import('../../../src/pdd-claude.mjs').then(async ({ runPddClaudeCli }) => {
  const io = { cwd: process.cwd(), env: process.env, stdout: process.stdout, stderr: process.stderr };
  process.exitCode = (await runPddClaudeCli(process.argv.slice(2), io)).exitCode;
});
