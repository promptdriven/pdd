// Test only: npm test runs the JavaScript pdd-claude in src/ through bin/pdd-claude.mjs until src/ is deleted.
import('../../../src/pdd-claude.mjs').then(async ({ runPddClaudeCli }) => {
  const io = { cwd: process.cwd(), env: process.env, stdout: process.stdout, stderr: process.stderr };
  process.exitCode = (await runPddClaudeCli(process.argv.slice(2), io)).exitCode;
});
