// Test only: npm test runs the JavaScript CLI in src/ through bin/pdd-claude.mjs until src/ is deleted.
const { existsSync } = require('node:fs');
const { join } = require('node:path');
const { pathToFileURL } = require('node:url');
// Run the src/ of the package that started the launcher (tests copy packages), else this checkout's.
const pkg = process.env.PDD_PACKAGE_ROOT;
const root = pkg && existsSync(join(pkg, 'src/pdd-claude.mjs')) ? pkg : join(__dirname, '..', '..', '..');
// The JS CLI reads its own entry path from argv[1], as when it ran inside bin/pdd-claude.mjs.
if (pkg) process.argv[1] = join(pkg, 'bin', 'pdd-claude.mjs');
// A package without src/ runs this checkout's JS, so its PATH check would compare the wrong copy.
if (pkg && root !== pkg) process.env.PDD_PATH_DIAG_DONE = '1';
// The in-process JS CLI never saw the launcher variables; keep them from its children too.
for (const key of ['PDD_LAUNCHER', 'PDD_PACKAGE_ROOT', 'PDD_NODE_EXEC_PATH']) delete process.env[key];
import(pathToFileURL(join(root, 'src/pdd-claude.mjs')).href).then(async ({ runPddClaudeCli }) => {
  const io = { cwd: process.cwd(), env: process.env, stdout: process.stdout, stderr: process.stderr };
  process.exitCode = (await runPddClaudeCli(process.argv.slice(2), io)).exitCode;
});
