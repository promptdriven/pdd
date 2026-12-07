#!/usr/bin/env node
// Prompt: prompts/cli/bin-entry.prompt.md
import { run } from './launcher.mjs';

run('pdd-agy', process.argv.slice(2), { PDD_AGY_LAUNCHER_PID: String(process.pid) });
