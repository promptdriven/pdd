#!/usr/bin/env node
// Prompt: prompts/cli/pdd-agy.prompt.md

import { formatAgyNativeRequired, runNativeOrJs } from '../src/shared/native-launcher.mjs';

process.exitCode = await runNativeOrJs('pdd-agy', process.argv.slice(2), { ...process.env, PDD_AGY_LAUNCHER_PID: String(process.pid) }, () => {
  process.stderr.write(`${formatAgyNativeRequired('pdd-agy', { nativeCommand: 'pdd-agy' })}\n`);
  return 1;
});
