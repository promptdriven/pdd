// Prompt: prompts/cli/runtime-seam.prompt.md

import { pathToFileURL } from 'node:url';
import { join } from 'node:path';
import { buildHostPorts, resolveRuntimeClientLocation } from './runtime-runner.mjs';

export async function runShim(descriptorPath, argv = process.argv.slice(2), ports = {}) {
  const located = resolveRuntimeClientLocation(ports.env ?? process.env);
  if (!located) {
    throw new Error('The @promptdriven/runtime-client package is not installed.');
  }
  const mod = await import(pathToFileURL(join(located.dir, 'src', 'runtime', 'index.mjs')).href);
  const hostPorts = buildHostPorts({ env: ports.env ?? process.env, activeVersion: located.version, runtimeMod: mod });
  return mod.runShim(descriptorPath, argv, { ...hostPorts, ...ports });
}
