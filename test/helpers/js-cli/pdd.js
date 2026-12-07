// Test only: npm test runs the JavaScript CLI in src/ through bin/pdd.mjs until src/ is deleted.
process.stdout.on('error', err => { if (err && err.code === 'EPIPE') process.exit(0); });
import('../../../src/pdd-cli.mjs').then(async ({ runPdd }) => {
  process.exitCode = await runPdd(process.argv.slice(2));
});
