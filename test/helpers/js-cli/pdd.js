// Test only: npm test runs the JavaScript CLI in src/ through bin/pdd.mjs until src/ is deleted.
// The JS CLI reads its own entry path from argv[1], as when it ran inside bin/pdd.mjs.
if (process.env.PDD_PACKAGE_ROOT) process.argv[1] = require('node:path').join(process.env.PDD_PACKAGE_ROOT, 'bin', 'pdd.mjs');
// The in-process JS CLI never saw the launcher variables; keep them from its children too.
for (const key of ['PDD_LAUNCHER', 'PDD_PACKAGE_ROOT', 'PDD_NODE_EXEC_PATH']) delete process.env[key];
process.stdout.on('error', err => { if (err && err.code === 'EPIPE') process.exit(0); });
import('../../../src/pdd-cli.mjs').then(async ({ runPdd }) => {
  process.exitCode = await runPdd(process.argv.slice(2));
});
