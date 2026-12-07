#!/usr/bin/env node
// Prompt: prompts/cli/bin-entry.prompt.md
import { run } from './launcher.mjs';

const args = process.argv.slice(2);
// `pdd agy` watches this process and cleans up its session if the launcher dies.
run('pdd', args, args[0] === 'agy' ? { PDD_AGY_LAUNCHER_PID: String(process.pid) } : {});
