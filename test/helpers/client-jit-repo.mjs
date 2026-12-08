import { mkdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';

export const PROMPT = 'prompts/increment.prompt.md';
export const RULE = 'contracts/increment.md';
export const SCENARIO = 'test/runtime/increment.json';
export const VECTORS = 'test/client-jit/increment.json';
export const STORY = 'user_stories/increment.md';

export const SOURCE = 'def increment(inp):\n    return inp["value"] + 1\n';

export function promptText(source = SOURCE) {
  return '# Increment\n\nThe increment operation returns the supplied value plus one.\n\n' +
    '```sim-ast increment\n' + source + '```\n\n' +
    '## Dependencies\n\n- [Increment rule](../contracts/increment.md).\n';
}

export function scenario(value, expected) {
  return {
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: STORY,
    criteria: [{ id: 'AC1', text: 'The result is the input plus one.' }],
    initial_world: {}, context: [],
    steps: [{
      step_id: 'add', entry_path: PROMPT, operation: 'increment', input: { value },
      checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: expected }],
    }],
  };
}

export function write(root, path, text) {
  mkdirSync(dirname(join(root, path)), { recursive: true });
  writeFileSync(join(root, path), typeof text === 'string' ? text : JSON.stringify(text, null, 2) + '\n');
}

export function makeRepo(root, { source = SOURCE, value = 1, expected = 2 } = {}) {
  write(root, PROMPT, promptText(source));
  write(root, RULE, '# Increment rule\n\nAdd one to the whole number.\n');
  write(root, STORY, '# Increment\n\nAs a cashier, I want to add one, so that counts stay right.\n\n## Acceptance criteria\n\n1. The result is the input plus one.\n');
  write(root, SCENARIO, scenario(value, expected));
  write(root, VECTORS, { entry_path: PROMPT, operation: 'increment', profile: ['value'],
    vectors: [{ input: { value: 1 }, expected: 2 }, { input: { value: 41 }, expected: 42 }] });
  return root;
}
