#!/usr/bin/env node
// Prompt: prompts/cli/pdd-agy.prompt.md

import { runNativeOrJs } from '../src/shared/native-launcher.mjs';

process.exitCode = await runNativeOrJs('pdd-agy', process.argv.slice(2), { ...process.env, PDD_AGY_LAUNCHER_PID: String(process.pid) }, () => {
  process.stderr.write('pdd-agy needs the native pdd binary\n');
  return 1;
});
