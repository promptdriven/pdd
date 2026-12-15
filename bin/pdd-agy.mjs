#!/usr/bin/env node
import { run } from './launcher.mjs';

run('pdd-agy', process.argv.slice(2), { PDD_AGY_LAUNCHER_PID: String(process.pid) });
