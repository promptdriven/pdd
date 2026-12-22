// Runs one project function in a sandbox, with the project's files unchanged.
// Modules listed in `swap` are replaced as they are imported. Each stub asks the worker over a
// private pipe and waits, because callers such as checkout.js use quote() without await.
const fs = require('node:fs');
const { registerHooks } = require('node:module');
const { pathToFileURL } = require('node:url');

const { root, file, op, args, swap } = JSON.parse(process.env.CALL);
const url = path => pathToFileURL(`${root}/${path}`).href;
const say = message => fs.writeSync(3, JSON.stringify(message) + '\n');

let pending = '';
globalThis.__ask = (path, name, params) => {
  say({ ask: { path, name, params } });
  const chunk = Buffer.alloc(65536);
  while (!pending.includes('\n')) {
    try {
      const size = fs.readSync(4, chunk);
      if (!size) throw new Error('worker closed');
      pending += chunk.toString('utf8', 0, size);
    } catch (error) {
      if (error.code !== 'EAGAIN') throw error;
    }
  }
  const end = pending.indexOf('\n');
  const reply = JSON.parse(pending.slice(0, end));
  pending = pending.slice(end + 1);
  if (reply.error) throw Object.assign(new Error(reply.error), { code: reply.error });
  return reply.value;
};

const swapped = new Map(Object.entries(swap).map(([path, names]) => [url(path), { path, names }]));
registerHooks({
  resolve(specifier, context, next) {
    const found = next(specifier, context);
    return swapped.has(found.url) ? { url: 'swap:' + encodeURIComponent(found.url), shortCircuit: true } : found;
  },
  load(target, context, next) {
    if (!target.startsWith('swap:')) return next(target, context);
    const { path, names } = swapped.get(decodeURIComponent(target.slice(5)));
    const source = names.map(name =>
      `export const ${name} = (...args) => globalThis.__ask(${JSON.stringify(path)}, ${JSON.stringify(name)}, args);`).join('\n');
    return { format: 'module', source, shortCircuit: true };
  },
});

import(url(file)).then(module => module[op](...args)).then(
  value => say({ result: value ?? null }),
  error => say({ error: error.code || error.message }));
