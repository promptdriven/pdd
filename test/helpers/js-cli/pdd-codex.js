// Test only: npm test runs the JavaScript pdd-codex in src/ through bin/pdd-codex.mjs until src/ is deleted.
import('../../../src/pdd-codex.mjs').then(async ({ runPddCodexCli }) => {
  const io = { cwd: process.cwd(), env: process.env, stdin: process.stdin, stdout: process.stdout, stderr: process.stderr };
  process.exitCode = (await runPddCodexCli(process.argv.slice(2), io)).exitCode;
});
