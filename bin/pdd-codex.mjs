#!/usr/bin/env node
// Prompt: prompts/cli/bin-entry.prompt.md
import { run } from './launcher.mjs';

run('pdd-codex', process.argv.slice(2));
