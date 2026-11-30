// Prompt: prompts/cli/uncited-clauses.prompt.md
// Prompt clauses that no step cited in one saved pdd test batch (#3738).
// Pure: the caller reads batch.json and each sent row's latest answer.
// A citation is the interpreter's own account, so the result is a hint for missing Story steps, not a gate.

const isObject = value => value !== null && typeof value === 'object' && !Array.isArray(value);

function isClause(clause) {
  return isObject(clause) && typeof clause.id === 'string' && typeof clause.path === 'string'
    && Number.isSafeInteger(clause.line) && typeof clause.text === 'string';
}

// Every step of every sample, falling back to a flat report.steps list only when samples carry no steps.
function answerSteps(answer) {
  const report = answer?.result?.report;
  const samples = Array.isArray(report?.samples) ? report.samples : [];
  const sampleSteps = samples.flatMap(sample => (Array.isArray(sample?.steps) ? sample.steps : [])).filter(isObject);
  if (sampleSteps.length) return sampleSteps;
  return (Array.isArray(report?.steps) ? report.steps : []).filter(isObject);
}

// Clause ids a step cited, or null when the step lacks complete citation data.
function stepCitations(step) {
  if (Array.isArray(step.clauses)) return step.clauses;
  const checks = Array.isArray(step.checks) ? step.checks.filter(isObject) : [];
  if (checks.length && checks.every(check => Array.isArray(check.clauses))) {
    return checks.flatMap(check => check.clauses);
  }
  return null;
}

function isPassingStep(step, answerState) {
  if (step.error != null) return false;
  if (typeof step.verdict === 'string') return step.verdict === 'passed';
  const checks = Array.isArray(step.checks) ? step.checks.filter(isObject) : [];
  if (checks.length) return checks.every(check => check.passed === true);
  return answerState !== 'failed' && answerState !== 'refused' && answerState !== 'unknown';
}

function rowClosure(row) {
  const steps = Array.isArray(row?.binding_plan?.steps) ? row.binding_plan.steps : [];
  const paths = steps.flatMap(step => (Array.isArray(step?.closure) ? step.closure : [])).filter(path => typeof path === 'string');
  return paths.length ? paths : null;
}

/**
 * @param {object} batch parsed batch.json ({clauses, rows})
 * @param {(requestId: string) => object|null} answerFor the saved answer for a request id, or null
 * @returns {null | {total: number, cited: number, uncited: object[], not_counted: {test: string, reason: string}[]}}
 *   null when the batch has no clause table, no row has complete citations, no passing step carries citations
 *   (older or fail-only #3665 servers), or the scoped clause list is empty: output stays unchanged.
 */
export function uncitedClauses(batch, answerFor) {
  const table = (Array.isArray(batch?.clauses) ? batch.clauses : []).filter(isClause);
  if (!table.length) return null;
  const known = new Set(table.map(clause => clause.id));
  const cited = new Set();
  const scope = new Set();
  let wholeTable = false;
  let counted = 0;
  let sawPassingStepCitation = false;
  const notCounted = [];
  for (const row of Array.isArray(batch?.rows) ? batch.rows : []) {
    if (!isObject(row)) continue;
    const test = typeof row.test === 'string' ? row.test : '';
    const id = Array.isArray(row.request_ids) ? row.request_ids.at(-1) : undefined;
    if (typeof id !== 'string' || !id) {
      notCounted.push({ test, reason: 'not sent in this batch' });
      continue;
    }
    const answer = answerFor(id);
    if (!answer) {
      notCounted.push({ test, reason: 'answer unavailable' });
      continue;
    }
    const steps = answerSteps(answer);
    const perStep = steps.map(stepCitations);
    if (!steps.length || perStep.some(list => list === null)) {
      const reason = perStep.some(list => list !== null) ? 'incomplete step citations' : 'no step citations';
      notCounted.push({ test, reason });
      continue;
    }
    counted += 1;
    if (steps.some(step => isPassingStep(step, answer.state))) sawPassingStepCitation = true;
    for (const clauseId of perStep.flat()) if (known.has(clauseId)) cited.add(clauseId);
    const closure = rowClosure(row);
    if (closure) for (const path of closure) scope.add(path);
    else wholeTable = true;
  }
  if (!counted || !sawPassingStepCitation) return null;
  const inScope = wholeTable ? table : table.filter(clause => scope.has(clause.path));
  if (!inScope.length) return null;
  const uncited = inScope.filter(clause => !cited.has(clause.id))
    .map(({ id, path, line, text }) => ({ id, path, line, text }));
  return { total: inScope.length, cited: inScope.length - uncited.length, uncited, not_counted: notCounted };
}

export function uncitedClauseLines(result, { details = false } = {}) {
  if (!result) return [];
  const { total, uncited, not_counted: notCounted } = result;
  let head;
  if (!uncited.length) head = `All ${total} prompt clauses are covered by at least one step (per the interpreter).`;
  else if (details) head = `${uncited.length} of ${total} prompt clauses are not covered by any step (per the interpreter):`;
  else head = `${uncited.length} of ${total} prompt clauses are not covered by any step (per the interpreter). Run with --details to list them.`;
  const lines = [head];
  if (details) for (const clause of uncited) lines.push(`  ${clause.path}:${clause.line}  ${clause.text}`);
  if (notCounted.length) {
    const tests = notCounted.map(item => `${item.test} (${item.reason})`).join(', ');
    const hasUnsent = notCounted.some(item => item.reason === 'not sent in this batch');
    const hint = hasUnsent ? ` Run with --fresh to count ${notCounted.length === 1 ? 'it' : 'them'}.` : '';
    lines.push(`Not counted: ${tests}.${hint}`);
  }
  return lines;
}
