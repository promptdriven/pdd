#!/usr/bin/env node
// Thin CLI wrapper around the shared core evidence engine (`src/core/evidence-run.mjs`).
import { writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { formatEvidenceTable, runEvidenceSuite } from '../src/core/evidence-run.mjs';

const parseArgs = argv => {
  const a = {};
  for (let i = 0; i < argv.length; i++) {
    if (argv[i].startsWith('--')) a[argv[i].slice(2)] = argv[i + 1] && !argv[i + 1].startsWith('--') ? argv[++i] : true;
  }
  return a;
};

async function main() {
  const args = parseArgs(process.argv.slice(2));
  if (!args.suite || !args.cand) {
    console.error('Usage: evidence-run.mjs --suite <path> [--base <art|cmd>] --cand <art|cmd> [--repro <script>] [--out <rows.json>] [--must-red <N>]');
    process.exit(2);
  }
  const suitePath = resolve(args.suite);
  const suiteDir = dirname(suitePath);
  const suite = (await import(pathToFileURL(suitePath).href)).default;
  const report = runEvidenceSuite(suite, {
    baseDir: resolve(suiteDir, '..'),
    suiteDir,
    root: resolve(suiteDir, '..'),
    suiteLabel: args.suite,
    base: args.base ?? null,
    cand: args.cand,
    repro: args.repro ?? null,
    mustRed: args['must-red'] !== undefined ? Number(args['must-red']) : null,
    strictControls: true,
  });
  if (args.out) writeFileSync(resolve(args.out), `${JSON.stringify(report, null, 2)}\n`);
  console.log(formatEvidenceTable(report));
  process.exitCode = report.exitCode;
}

main().catch(e => {
  console.error(e.stack || e.message);
  process.exit(1);
});
