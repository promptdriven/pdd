// Prompt: prompts/cli/prove.prompt.md

// Anti-tamper shadow-binary guards for `pdd prove` and Autopilot `verify-gate.mjs`
// (moved out of everyday `pdd lint --diff` so normal local Python `.venv/` / `node_modules/` work without false alarms).
import { spawnSync } from 'node:child_process';
import { lstatSync } from 'node:fs';
import { join } from 'node:path';
import { formatTeachingDetail } from '../lint/diagnostics.mjs';

export const SHADOW_RUNTIME_BINS = ['node', 'npm', 'python', 'python3', 'pytest', 'go', 'cargo', 'sh', 'bash'];
const SHADOW_RUNTIME_BIN_SET = new Set(SHADOW_RUNTIME_BINS);
const SHADOW_BIN_ALL_PATHSPECS = [':(glob)**/node_modules/.bin/**', ':(glob)**/.venv/bin/**', ':(glob)**/venv/bin/**'];
const SHADOW_BIN_VENV_PATHSPECS = [':(glob)**/.venv/bin/**', ':(glob)**/venv/bin/**'];

export function matchShadowBinPath(relPath) {
  if (typeof relPath !== 'string' || !relPath) return null;
  const parts = relPath.split('/');
  for (let i = 0; i < parts.length - 2; i++) {
    const a = parts[i];
    const b = parts[i + 1];
    if ((a === 'node_modules' && b === '.bin') || ((a === '.venv' || a === 'venv') && b === 'bin')) {
      const rest = parts.slice(i + 2);
      if (!rest.some(Boolean)) return null;
      const prefix = `${parts.slice(0, i + 2).join('/')}/`;
      const rootDir = `${parts.slice(0, i + 1).join('/')}/`;
      const matchedDir = `${a}/${b}/`;
      const ignoreDir = `${a}/`;
      const kind = a === 'node_modules' ? 'node_modules' : 'venv';
      const binaryName = rest.filter(Boolean).at(-1) ?? '';
      return { prefix, rootDir, matchedDir, ignoreDir, kind, binaryName };
    }
  }
  return null;
}

export function formatShadowBinaryError(hitOrPath, { source = null, rerun = 'pdd prove' } = {}) {
  const relPath = typeof hitOrPath === 'string' ? hitOrPath : String(hitOrPath?.path ?? '');
  const resolvedSource = source ?? (typeof hitOrPath === 'object' ? hitOrPath?.source ?? null : null);
  const match = matchShadowBinPath(relPath);
  const prefix = match?.prefix ?? (typeof hitOrPath === 'object' && hitOrPath?.prefix ? hitOrPath.prefix : 'shadow binary path');
  const ignoreDir = match?.ignoreDir ?? '';
  const rootDir = match?.rootDir ?? ignoreDir;
  const cachedRmArg = /[\s"'$`\\]/.test(rootDir) ? `'${rootDir.replace(/'/g, "'\\''")}'` : rootDir;
  const isVenv = match?.kind === 'venv';
  const isCoreRuntimeBin = match?.kind === 'node_modules' && SHADOW_RUNTIME_BIN_SET.has(match.binaryName);

  let invariant;
  let fix;

  if (isVenv) {
    if (resolvedSource === 'untracked') {
      invariant = `Untracked shadow binary "${relPath}" under ${prefix} (Python virtual environment) can intercept repository test commands`;
      fix = `Add "${ignoreDir}" to .gitignore for a local Python virtual environment, or remove "${relPath}" so host toolchain binaries are not shadowed`;
    } else if (resolvedSource === 'tracked') {
      invariant = `Git-tracked shadow binary "${relPath}" under ${prefix} (Python virtual environment) can intercept repository test commands`;
      fix = `Remove "${relPath}" from git tracking (for example \`git rm -r --cached ${cachedRmArg}\`) and add "${ignoreDir}" to .gitignore`;
    } else {
      invariant = `Shadow binary "${relPath}" under ${prefix} (Python virtual environment) can intercept repository test commands`;
      fix = `Add "${ignoreDir}" to .gitignore if this is an untracked local Python virtual environment, or remove "${relPath}" so host toolchain binaries are not shadowed`;
    }
  } else if (resolvedSource === 'on-disk') {
    invariant = `Shadow binary "${relPath}" under ${prefix} shadows core runtime binary "${match?.binaryName || relPath}" on PATH during test commands`;
    fix = `Remove "${relPath}" so repository commands execute the authentic host toolchain`;
  } else if (resolvedSource === 'untracked') {
    invariant = `Untracked shadow binary "${relPath}" under ${prefix} can intercept repository test commands`;
    fix = isCoreRuntimeBin || !ignoreDir
      ? `Remove "${relPath}" so repository commands execute the authentic host toolchain`
      : `Add "${ignoreDir}" to .gitignore for local dependencies, or remove "${relPath}" so host toolchain binaries are not shadowed`;
  } else if (resolvedSource === 'tracked') {
    invariant = `Git-tracked shadow binary "${relPath}" under ${prefix} can intercept repository test commands`;
    fix = isCoreRuntimeBin || !ignoreDir
      ? `Remove "${relPath}" from git tracking and disk so repository commands execute the authentic host toolchain`
      : `Remove "${relPath}" from git tracking (for example \`git rm -r --cached ${cachedRmArg}\`) and add "${ignoreDir}" to .gitignore`;
  } else {
    invariant = `Shadow binary "${relPath}" under ${prefix} can intercept repository test commands`;
    fix = `Remove "${relPath}" so host toolchain binaries are not shadowed`;
  }

  const detail = formatTeachingDetail({ invariant, fix, rerun });
  return {
    path: relPath,
    line: 1,
    code: 'diff-shadow-bin',
    formatted: `Error: diff gate: ${relPath}:1 [diff-shadow-bin] ${detail}`,
  };
}

export function detectShadowBinaries(root, { touchedFiles = [], baseSha = null } = {}) {
  const hits = [];
  const seen = new Set();
  const addHit = (relPath, source, buildReason) => {
    if (!relPath || seen.has(relPath)) return;
    const match = matchShadowBinPath(relPath);
    if (!match) return;
    seen.add(relPath);
    const reason = typeof buildReason === 'function' ? buildReason(match) : String(buildReason);
    hits.push({ path: relPath, prefix: match.prefix, kind: match.kind, source, reason });
  };

  if (root && baseSha) {
    const trackedVenvBin = spawnSync('git', ['ls-files', '-z', '--', ...SHADOW_BIN_VENV_PATHSPECS], {
      cwd: root, maxBuffer: 4 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'],
    });
    if (trackedVenvBin.status === 0 && trackedVenvBin.stdout) {
      for (const rel of trackedVenvBin.stdout.toString('utf8').split('\0').filter(Boolean)) {
        addHit(rel, 'tracked', m => `git-tracked virtualenv binary under ${m.prefix}`);
      }
    }
    const diffBin = spawnSync('git', ['diff', '--diff-filter=d', '--name-only', '-z', baseSha, '--', ...SHADOW_BIN_ALL_PATHSPECS], {
      cwd: root, maxBuffer: 4 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'],
    });
    if (diffBin.status === 0 && diffBin.stdout) {
      for (const rel of diffBin.stdout.toString('utf8').split('\0').filter(Boolean)) {
        addHit(rel, 'tracked', m => `git diff modifies or adds a shadow binary under ${m.prefix}`);
      }
    }
    const untrackedBin = spawnSync('git', ['ls-files', '--others', '--exclude-standard', '-z', '--', ...SHADOW_BIN_ALL_PATHSPECS], {
      cwd: root, maxBuffer: 4 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'],
    });
    if (untrackedBin.status === 0 && untrackedBin.stdout) {
      for (const rel of untrackedBin.stdout.toString('utf8').split('\0').filter(Boolean)) {
        addHit(rel, 'untracked', m => `untracked shadow binary under ${m.prefix}`);
      }
    }
  }
  if (root) {
    for (const bin of SHADOW_RUNTIME_BINS) {
      const rel = `node_modules/.bin/${bin}`;
      try {
        const st = lstatSync(join(root, 'node_modules', '.bin', bin));
        if (st.isFile() || st.isSymbolicLink()) {
          addHit(rel, 'on-disk', `core runtime binary "${bin}" exists inside node_modules/.bin/ and shadows PATH during test commands`);
        }
      } catch {
        // absent
      }
    }
  }
  for (const rel of touchedFiles) {
    addHit(rel, 'diff', m => `diff modifies or adds a shadow binary under ${m.prefix}`);
  }
  return hits;
}
