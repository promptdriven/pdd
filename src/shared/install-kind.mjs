// Prompt: prompts/cli/install-kind.prompt.md
import * as nativeFs from 'node:fs';
import { isAbsolute, join, relative, resolve, win32 as win32Path } from 'node:path';

export const quoteShellArg = text => `'${String(text).replace(/'/g, "'\\''")}'`;

const defaultUid = () => (typeof process.getuid === 'function' ? process.getuid() : null);

function readJson(file, fs) {
  try {
    const parsed = JSON.parse(fs.readFileSync(file, 'utf8'));
    return parsed && typeof parsed === 'object' && !Array.isArray(parsed) ? parsed : null;
  } catch { return null; }
}

const canonicalDir = (folder, fs) => {
  try { return fs.realpathSync(folder); } catch { return folder; }
};

const normPath = value => String(value).replace(/\\/g, '/').replace(/\/+$/, '');

export function resolveVoltaNpmBin(voltaHome, ports = {}) {
  const fs = ports.fs ?? nativeFs;
  const platform = ports.platform ?? process.platform;
  if (platform === 'win32') {
    const npmCmd = win32Path.join(voltaHome, 'bin', 'npm.cmd');
    const npmExe = win32Path.join(voltaHome, 'bin', 'npm.exe');
    if (typeof fs.existsSync === 'function') {
      if (fs.existsSync(npmCmd)) return npmCmd;
      if (fs.existsSync(npmExe)) return npmExe;
    }
    return npmCmd;
  }
  return join(voltaHome, 'bin', 'npm');
}

export function scrubVoltaEnv(env = process.env, voltaHome) {
  const cleaned = {};
  if (env && typeof env === 'object') {
    for (const [key, value] of Object.entries(env)) {
      if (key === '_VOLTA_TOOL_RECURSION' || key === 'VOLTA_UNSAFE_GLOBAL') continue;
      if (key.toLowerCase() === 'npm_config_prefix') continue;
      cleaned[key] = value;
    }
  }
  if (typeof voltaHome === 'string' && voltaHome) cleaned.VOLTA_HOME = voltaHome;
  return cleaned;
}

export function classifyInstallKind(packageRoot, ports = {}) {
  const fs = ports.fs ?? nativeFs;
  const uid = ports.uid !== undefined ? ports.uid : defaultUid();
  const env = ports.env ?? process.env;
  const platform = ports.platform ?? process.platform;
  if (typeof packageRoot !== 'string' || !packageRoot) return { kind: 'invalid' };
  let real, info;
  try {
    real = fs.realpathSync(packageRoot);
    info = fs.statSync(real);
    if (!info.isDirectory()) return { kind: 'invalid' };
  } catch { return { kind: 'invalid' }; }

  const norm = normPath(real);
  const pathJoin = platform === 'win32' ? win32Path.join : join;
  if (fs.existsSync(pathJoin(real, '.git'))) {
    return { kind: 'git-checkout', realPackageRoot: real, hint: 'git pull && npm install' };
  }
  if (/(?:^|\/)(?:site-packages|dist-packages)\/(?:pdd|pdd_cli|pdd-cli)(?:\/|$)/.test(norm)) {
    const venv = /^(.*?)\/(?:lib\/[^/]+|Lib)\/site-packages\//.exec(norm)?.[1];
    const hint = venv && fs.existsSync(`${venv}/uv-receipt.toml`) ? 'uv tool upgrade pdd-cli'
      : /\/pipx\/venvs\/pdd-cli\//.test(norm) ? 'pipx upgrade pdd-cli' : 'pip install -U pdd-cli';
    return { kind: 'pypi', realPackageRoot: real, hint };
  }
  if (/(?:^|\/)\.pnpm(?:\/|$)|\/pnpm\/global(?:\/|$)/.test(norm)) {
    return { kind: 'pnpm', realPackageRoot: real, hint: 'pnpm add -g @promptdriven/pdd@latest' };
  }
  if (/(?:^|\/)_npx(?:\/|$)/.test(norm)) {
    return { kind: 'npx', realPackageRoot: real, hint: 'npm install -g @promptdriven/pdd && pdd setup' };
  }

  // Detect Volta-managed installs BEFORE generic node_modules matching so we never run `npm --prefix <volta-image-dir>`.
  const voltaMatch = /^(.*?)\/tools\/image\/packages\/(@promptdriven\/pdd|pdd)(?:\/.*)?$/.exec(norm);
  if (voltaMatch?.[1]) {
    const derivedVoltaHome = real.slice(0, voltaMatch[1].length);
    const envVoltaHome = typeof env?.VOLTA_HOME === 'string' && env.VOLTA_HOME.trim()
      ? env.VOLTA_HOME.trim().replace(/[\\/]+$/, '')
      : null;
    const voltaHome = envVoltaHome && normPath(canonicalDir(envVoltaHome, fs)) === normPath(canonicalDir(derivedVoltaHome, fs))
      ? envVoltaHome
      : derivedVoltaHome;
    try {
      const homeInfo = fs.statSync(voltaHome);
      if (uid !== null && ((Number.isInteger(info.uid) && info.uid !== uid) || (Number.isInteger(homeInfo.uid) && homeInfo.uid !== uid))) {
        return { kind: 'unowned-prefix', prefix: voltaHome, realPackageRoot: real, hint: 'npm install -g @promptdriven/pdd && pdd setup' };
      }
    } catch { return { kind: 'invalid', realPackageRoot: real }; }
    const packageName = voltaMatch[2];
    return {
      kind: 'volta',
      prefix: voltaHome,
      voltaHome,
      npmBin: resolveVoltaNpmBin(voltaHome, { fs, platform }),
      packageName,
      isLegacyUnscoped: packageName === 'pdd',
      realPackageRoot: real,
    };
  }

  const match = /^(.*?)\/(?:lib\/)?node_modules\/(?:@promptdriven\/pdd|pdd)$/.exec(norm);
  if (!match?.[1]) return { kind: 'unknown', realPackageRoot: real, hint: 'npm install -g @promptdriven/pdd && pdd setup' };
  const prefix = real.slice(0, match[1].length);
  // Only classify as local-project when parent holds package.json; never check prefix/.git (Apple Silicon /opt/homebrew/.git is global!).
  if (fs.existsSync(pathJoin(prefix, 'package.json'))) {
    return { kind: 'local-project', prefix, realPackageRoot: real, hint: 'npm install @promptdriven/pdd@latest' };
  }
  try {
    const prefixInfo = fs.statSync(prefix);
    if (uid !== null && ((Number.isInteger(info.uid) && info.uid !== uid) || (Number.isInteger(prefixInfo.uid) && prefixInfo.uid !== uid))) {
      return { kind: 'unowned-prefix', prefix, realPackageRoot: real, hint: 'npm install -g @promptdriven/pdd && pdd setup' };
    }
  } catch { return { kind: 'invalid', realPackageRoot: real }; }
  return { kind: 'npm-global', prefix, realPackageRoot: real };
}

export function detectGlobalInstallPrefix(packageRoot, ports = {}) {
  const c = classifyInstallKind(packageRoot, ports);
  if (c.kind === 'npm-global') return { prefix: c.prefix, realPackageRoot: c.realPackageRoot };
  if (c.kind === 'volta') {
    return {
      kind: 'volta',
      prefix: c.voltaHome,
      voltaHome: c.voltaHome,
      npmBin: c.npmBin,
      packageName: c.packageName,
      isLegacyUnscoped: c.isLegacyUnscoped,
      realPackageRoot: c.realPackageRoot,
    };
  }
  return null;
}

export function isLegacyUnscopedPddDir(pkgDir, fs = nativeFs, uid = defaultUid()) {
  const lstat = fs.lstatSync ?? fs.statSync;
  try {
    const info = lstat(pkgDir);
    if (info.isSymbolicLink?.() || !info.isDirectory()) return false;
    if (uid !== null && Number.isInteger(info.uid) && info.uid !== uid) return false;
    if (fs.existsSync(join(pkgDir, '.git'))) return false;
    const pkg = readJson(join(pkgDir, 'package.json'), fs);
    if (pkg?.name !== 'pdd') return false;
    const binRel = typeof pkg.bin === 'string' ? pkg.bin : pkg.bin?.pdd;
    if (typeof binRel !== 'string' || binRel.replace(/^\.\//, '') !== 'bin/pdd.mjs') return false;
    const binInfo = lstat(join(pkgDir, 'bin/pdd.mjs'));
    return !binInfo.isSymbolicLink?.() && binInfo.isFile();
  } catch {
    return false;
  }
}

const CLASSIC_LEGACY_RELS = ['lib/node_modules/pdd', 'node_modules/pdd'];
const VOLTA_LEGACY_RELS = [
  'tools/image/packages/pdd/lib/node_modules/pdd',
  'tools/image/packages/pdd/node_modules/pdd',
  'tools/image/packages/pdd',
];

export function hasLegacyUnscopedPdd(prefixOrInstall, ports = {}) {
  const fs = ports.fs ?? nativeFs;
  const uid = ports.uid !== undefined ? ports.uid : defaultUid();
  if (prefixOrInstall && typeof prefixOrInstall === 'object') {
    if (prefixOrInstall.kind === 'volta') {
      const base = prefixOrInstall.voltaHome ?? prefixOrInstall.prefix;
      if (typeof base !== 'string' || !base) return false;
      return VOLTA_LEGACY_RELS.some(rel => isLegacyUnscopedPddDir(join(base, rel), fs, uid));
    }
    const prefix = prefixOrInstall.prefix;
    if (typeof prefix !== 'string' || !prefix) return false;
    return CLASSIC_LEGACY_RELS.some(rel => isLegacyUnscopedPddDir(join(prefix, rel), fs, uid));
  }
  if (typeof prefixOrInstall !== 'string' || !prefixOrInstall) return false;
  return [...CLASSIC_LEGACY_RELS, ...VOLTA_LEGACY_RELS].some(rel => isLegacyUnscopedPddDir(join(prefixOrInstall, rel), fs, uid));
}

const CLASSIC_ROOT_RELS = [
  'lib/node_modules/@promptdriven/pdd',
  'node_modules/@promptdriven/pdd',
  'lib/node_modules/pdd',
  'node_modules/pdd',
];

const VOLTA_ROOT_RELS = [
  'tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd',
  'tools/image/packages/@promptdriven/pdd/node_modules/@promptdriven/pdd',
  'tools/image/packages/@promptdriven/pdd',
  'tools/image/packages/pdd/lib/node_modules/pdd',
  'tools/image/packages/pdd/node_modules/pdd',
  'tools/image/packages/pdd',
];

export function resolveInstalledRoot(installOrPrefix, fallbackRoot, fs = nativeFs) {
  const isObj = installOrPrefix && typeof installOrPrefix === 'object';
  const base = isObj ? (installOrPrefix.voltaHome ?? installOrPrefix.prefix) : installOrPrefix;
  if (typeof base !== 'string' || !base) return fallbackRoot;
  const rels = isObj
    ? (installOrPrefix.kind === 'volta' ? VOLTA_ROOT_RELS : CLASSIC_ROOT_RELS)
    : [...CLASSIC_ROOT_RELS, ...VOLTA_ROOT_RELS];
  for (const rel of rels) {
    const candidate = join(base, rel);
    try { if (fs.statSync(join(candidate, 'package.json')).isFile()) return candidate; } catch { /* Try next layout. */ }
  }
  return fallbackRoot;
}

export function resolveInstalledBinEntry(pkgRoot, fs = nativeFs) {
  if (typeof pkgRoot !== 'string' || !pkgRoot) return null;
  const pkg = readJson(join(pkgRoot, 'package.json'), fs);
  const rawBin = typeof pkg?.bin === 'string' ? pkg.bin : pkg?.bin?.pdd;
  const rel = typeof rawBin === 'string' && rawBin.trim() ? rawBin.trim().replace(/^\.\//, '') : join('bin', 'pdd.mjs');
  if (isAbsolute(rel)) return null;
  const realRoot = canonicalDir(pkgRoot, fs);
  const candidate = resolve(pkgRoot, rel);
  const lexicalRel = relative(resolve(pkgRoot), candidate);
  if (!lexicalRel || lexicalRel.startsWith('..') || isAbsolute(lexicalRel)) return null;
  try {
    const lstat = fs.lstatSync ?? fs.statSync;
    const linfo = lstat(candidate);
    if (linfo.isSymbolicLink?.()) {
      const realCand = canonicalDir(candidate, fs);
      const realRel = relative(realRoot, realCand);
      if (!realRel || realRel.startsWith('..') || isAbsolute(realRel)) return null;
    }
    if (fs.statSync(candidate).isFile()) {
      const realCand = canonicalDir(candidate, fs);
      const realRel = relative(realRoot, realCand);
      if (!realRel || realRel.startsWith('..') || isAbsolute(realRel)) return null;
      return candidate;
    }
  } catch { /* Missing or unreadable bin entry. */ }
  return null;
}

const ARCHIVE_EXT_RE = /\.(?:tgz|tar\.gz|tar|zip|tbz2|tar\.bz2|txz|tar\.xz)$/i;
const SAFE_UNQUOTED_SPEC_RE = /^[A-Za-z0-9@._:/+][A-Za-z0-9@._:/+#=-]*$/;
const NON_GIT_PREFIXES = ['file:', 'npm:', 'workspace:', 'link:', 'portal:', 'patch:'];
const HOSTED_SHORTCUTS = new Set(['github', 'gitlab', 'bitbucket', 'gist', 'sourcehut']);
const GIT_TRANSPORT_PREFIXES = [
  'git+https://',
  'git+http://',
  'git+ssh://',
  'git+file://',
  'git+ftp://',
  'git+rsync://',
  'git://',
  'ssh://',
];
const ASCII_HOSTNAME_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?)*$/;
const ASCII_DIGITS_RE = /^[0-9]+$/;
const IPV4_OCTET_RE = /^(?:0|[1-9][0-9]{0,2})$/;
const IPV6_CHARS_RE = /^[0-9A-Fa-f:.]+$/;
const NPM_PKG_NAME_RE = /^(?:@[a-z0-9][a-z0-9._-]*\/)?[a-z0-9][a-z0-9._-]*$/;

function hasForbiddenSpecChar(text) {
  for (let i = 0; i < text.length; i += 1) {
    const code = text.charCodeAt(i);
    if (code <= 0x20 || (code >= 0x7f && code <= 0x9f) || code === 0xfeff) return true;
    if (';|&`$\'"\\()'.includes(text[i])) return true;
  }
  return /\s/.test(text);
}

function hasCleanSegments(segments) {
  return segments.length > 0 && segments.every(seg => seg.length > 0 && seg !== '.' && seg !== '..');
}

function isValidDomainOrIpv4(host) {
  if (!host || !ASCII_HOSTNAME_RE.test(host)) return false;
  const labels = host.split('.');
  if (ASCII_DIGITS_RE.test(labels[labels.length - 1])) {
    return labels.length === 4 && labels.every(part => IPV4_OCTET_RE.test(part) && Number(part) <= 255);
  }
  return true;
}

function isValidIpv6(ipv6) {
  if (!ipv6 || !IPV6_CHARS_RE.test(ipv6)) return false;
  try {
    new URL(`http://[${ipv6}]/`);
    return true;
  } catch {
    return false;
  }
}

function isValidPortStr(portStr) {
  if (!portStr) return true;
  if (!ASCII_DIGITS_RE.test(portStr)) return false;
  const trimmed = portStr.replace(/^0+/, '') || '0';
  return trimmed.length <= 5 && Number(trimmed) <= 65535;
}

function parseUrlHost(authority) {
  if (!authority) return null;
  const atIdx = authority.indexOf('@');
  let hostport = authority;
  if (atIdx !== -1) {
    if (authority.indexOf('@', atIdx + 1) !== -1) return null;
    const userinfo = authority.slice(0, atIdx);
    if (userinfo.includes('[') || userinfo.includes(']')) return null;
    hostport = authority.slice(atIdx + 1);
  }
  if (!hostport) return null;
  if (hostport.startsWith('[')) {
    const closeIdx = hostport.indexOf(']');
    if (closeIdx === -1) return null;
    const ipv6 = hostport.slice(1, closeIdx);
    if (!isValidIpv6(ipv6)) return null;
    const portPart = hostport.slice(closeIdx + 1);
    if (portPart && (!portPart.startsWith(':') || !isValidPortStr(portPart.slice(1)))) return null;
    return `[${ipv6}]`;
  }
  if (hostport.includes('[') || hostport.includes(']')) return null;
  const colonIdx = hostport.indexOf(':');
  let host = hostport;
  if (colonIdx !== -1) {
    if (hostport.indexOf(':', colonIdx + 1) !== -1) return null;
    host = hostport.slice(0, colonIdx);
    if (!isValidPortStr(hostport.slice(colonIdx + 1))) return null;
  }
  return isValidDomainOrIpv4(host) ? host : null;
}

function isDirectGitInstallSpec(spec) {
  if (!spec || spec.startsWith('-')) return false;
  const lower = spec.toLowerCase();
  if (NON_GIT_PREFIXES.some(prefix => lower.startsWith(prefix))) return false;
  if (
    spec === '.'
    || spec === '..'
    || spec === '~'
    || spec.startsWith('/')
    || spec.startsWith('./')
    || spec.startsWith('../')
    || spec.startsWith('~/')
  ) {
    return false;
  }
  if (/^[A-Za-z]:(?:\/|$)/.test(spec)) return false;

  const hashIdx = spec.indexOf('#');
  if (hashIdx !== -1 && spec.slice(hashIdx + 1).length === 0) return false;
  const base = hashIdx === -1 ? spec : spec.slice(0, hashIdx);
  if (!base) return false;
  const baseLower = base.toLowerCase();

  // 1. Hosted Git shortcuts: github:, gitlab:, bitbucket:, gist:, sourcehut:
  const colonIdx = base.indexOf(':');
  if (colonIdx > 0 && !base.includes('://')) {
    const scheme = baseLower.slice(0, colonIdx);
    if (HOSTED_SHORTCUTS.has(scheme)) {
      const rest = base.slice(colonIdx + 1);
      if (!rest || rest.startsWith('/') || rest.endsWith('/') || rest.includes(':') || rest.includes('@') || rest.includes('?')) {
        return false;
      }
      if (ARCHIVE_EXT_RE.test(rest)) return false;
      const segments = rest.split('/');
      if (!hasCleanSegments(segments)) return false;
      if (scheme === 'gist') return segments.length === 1 || segments.length === 2;
      if (scheme === 'gitlab') return segments.length >= 2 && !segments.includes('-');
      return segments.length === 2;
    }
  }

  // 2. Explicit Git transport URLs: git+https://, git+http://, git+ssh://, git+file://, git+ftp://, git+rsync://, git://, ssh://
  for (const prefix of GIT_TRANSPORT_PREFIXES) {
    if (!baseLower.startsWith(prefix)) continue;
    const rest = base.slice(prefix.length);
    if (!rest || rest.includes('?')) return false;
    if (prefix === 'git+file://') {
      if (ARCHIVE_EXT_RE.test(rest)) return false;
      const trimmed = rest.replace(/^\/+/, '').replace(/\/+$/, '');
      if (!trimmed) return false;
      return hasCleanSegments(trimmed.split('/'));
    }
    if (prefix === 'git+ssh://' || prefix === 'ssh://') {
      const firstSlash = rest.indexOf('/');
      const head = firstSlash === -1 ? rest : rest.slice(0, firstSlash);
      const atInAuth = head.indexOf('@');
      if (atInAuth !== -1) {
        if (head.indexOf('@', atInAuth + 1) !== -1) return false;
        const userinfo = head.slice(0, atInAuth);
        if (userinfo.includes('[') || userinfo.includes(']')) return false;
      }
      const hostAndPath = atInAuth !== -1 ? rest.slice(atInAuth + 1) : rest;
      if (!hostAndPath.startsWith('[')) {
        const colonInHost = hostAndPath.indexOf(':');
        const slashInHost = hostAndPath.indexOf('/');
        if (colonInHost > 0 && (slashInHost === -1 || colonInHost < slashInHost)) {
          const host = hostAndPath.slice(0, colonInHost);
          const afterColon = hostAndPath.slice(colonInHost + 1);
          if (!/^[0-9]+(?:\/|$)/.test(afterColon)) {
            if (!isValidDomainOrIpv4(host) || !afterColon || afterColon.includes(':') || afterColon.startsWith('//')) {
              return false;
            }
            if (ARCHIVE_EXT_RE.test(afterColon)) return false;
            const trimmed = afterColon.replace(/^\/+/, '').replace(/\/+$/, '');
            return trimmed.length > 0 && hasCleanSegments(trimmed.split('/'));
          }
        }
      }
    }
    const pathStart = rest.indexOf('/');
    if (pathStart === -1) return false;
    if (!parseUrlHost(rest.slice(0, pathStart))) return false;
    const rawPath = rest.slice(pathStart).replace(/\/+$/, '');
    if (!rawPath || rawPath === '/' || ARCHIVE_EXT_RE.test(rawPath)) return false;
    return hasCleanSegments(rawPath.slice(1).split('/'));
  }

  // 3. HTTP / HTTPS URLs: any host ending in <name>.git, or known hosted Git repo URLs.
  if (baseLower.startsWith('https://') || baseLower.startsWith('http://')) {
    if (base.includes('?')) return false;
    const schemeEnd = base.indexOf('://') + 3;
    const pathStart = base.indexOf('/', schemeEnd);
    if (pathStart === -1) return false;
    const parsedHost = parseUrlHost(base.slice(schemeEnd, pathStart));
    if (!parsedHost) return false;
    const rawPath = base.slice(pathStart).replace(/\/+$/, '');
    if (!rawPath || rawPath === '/' || ARCHIVE_EXT_RE.test(rawPath)) return false;
    const segments = rawPath.slice(1).split('/');
    if (!hasCleanSegments(segments)) return false;

    const last = segments[segments.length - 1];
    if (last.toLowerCase().endsWith('.git') && last.length > 4) return true;

    const host = parsedHost.toLowerCase().replace(/^www\./, '');
    if (host === 'github.com') {
      return segments.length === 2 || (segments.length >= 4 && segments[2] === 'tree');
    }
    if (host === 'gitlab.com') {
      const dashIdx = segments.indexOf('-');
      if (dashIdx !== -1) {
        return dashIdx >= 2 && segments[dashIdx + 1] === 'tree' && segments.length > dashIdx + 2;
      }
      return segments.length >= 2;
    }
    if (host === 'bitbucket.org') {
      return segments.length === 2 || (segments.length >= 4 && segments[2] === 'src');
    }
    if (host === 'gist.github.com') {
      return segments.length === 1 || segments.length === 2;
    }
    if (host === 'git.sr.ht') {
      return segments.length === 2 || (segments.length >= 4 && segments[2] === 'tree');
    }
    return false;
  }

  // 4. SCP-style Git specs: user@host.tld:org/repo(.git)
  if (colonIdx > 0 && !base.includes('://')) {
    const scp = /^([A-Za-z0-9._-]+)@([^/:@#]+):(.+)$/.exec(base);
    if (scp) {
      const [, , host, scpPath] = scp;
      if (!host.includes('.') || !isValidDomainOrIpv4(host)) return false;
      if (!scpPath || scpPath.startsWith(':') || scpPath.startsWith('//') || ASCII_DIGITS_RE.test(scpPath) || scpPath.includes('?')) {
        return false;
      }
      if (ARCHIVE_EXT_RE.test(scpPath)) return false;
      const trimmed = scpPath.replace(/^\/+/, '').replace(/\/+$/, '');
      if (!trimmed) return false;
      const segs = trimmed.split('/');
      if (!hasCleanSegments(segs)) return false;
      const last = segs[segs.length - 1];
      return segs.length >= 2 || (last.toLowerCase().endsWith('.git') && last.length > 4);
    }
    return false;
  }

  // 5. Bare GitHub shorthand: owner/repo (never scoped @org/pkg, multi-slash paths, or archives)
  if (!base.startsWith('@') && !base.includes('@') && !base.includes(':') && !base.includes('?')) {
    if (ARCHIVE_EXT_RE.test(base)) return false;
    const segments = base.split('/');
    if (segments.length !== 2) return false;
    const [owner, repo] = segments;
    if (!/^[A-Za-z0-9][A-Za-z0-9._-]*$/.test(owner)) return false;
    if (!/^[A-Za-z0-9._-]+$/.test(repo) || repo === '.' || repo === '..' || repo.startsWith('-')) return false;
    return true;
  }

  return false;
}

// npm 12+ defaults allow-git to "none"; root-only keeps transitive Git dependencies blocked.
export function isGitInstallSpec(spec) {
  if (typeof spec !== 'string' || !spec || hasForbiddenSpecChar(spec)) return false;
  if (isDirectGitInstallSpec(spec)) return true;
  const atIdx = spec.indexOf('@', 1);
  if (atIdx > 0) {
    const pkgName = spec.slice(0, atIdx);
    const innerSpec = spec.slice(atIdx + 1);
    if (NPM_PKG_NAME_RE.test(pkgName) && innerSpec) {
      return isDirectGitInstallSpec(innerSpec);
    }
  }
  return false;
}

export function npmCommandForInstall(install, action, spec, env = process.env) {
  const gitArgs = action === 'install' && isGitInstallSpec(spec) ? ['--allow-git=root'] : [];
  const args = action === 'view'
    ? [spec, 'version', '--json', '--prefer-online']
    : ['--ignore-scripts', ...gitArgs, '--no-audit', '--no-fund', spec];
  if (install?.kind === 'volta') {
    return {
      command: install.npmBin,
      args: [action, '-g', ...args],
      env: scrubVoltaEnv(env, install.voltaHome),
    };
  }
  return {
    command: 'npm',
    args: [action, '-g', '--prefix', install.prefix, ...args],
    env,
  };
}

export function formatNpmInstallCommand(install, spec) {
  const flags = isGitInstallSpec(spec) ? '--ignore-scripts --allow-git=root' : '--ignore-scripts';
  const formattedSpec = typeof spec === 'string' && SAFE_UNQUOTED_SPEC_RE.test(spec) ? spec : quoteShellArg(spec);
  if (install?.kind === 'volta') return `npm install -g ${flags} ${formattedSpec}`;
  return `npm install -g --prefix ${quoteShellArg(install.prefix)} ${flags} ${formattedSpec}`;
}

export function formatNpmUninstallCommand(install) {
  if (install?.kind === 'volta') return 'npm uninstall -g pdd';
  return `npm uninstall -g --prefix ${quoteShellArg(install.prefix)} pdd`;
}
