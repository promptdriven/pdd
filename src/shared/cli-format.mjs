// Prompt: prompts/cli/cli-format.prompt.md
import { homedir } from 'node:os';
import { isAbsolute } from 'node:path';

export function pluralWord(count, singular, pluralForm = `${singular}s`) {
  return Number(count) === 1 ? singular : pluralForm;
}

export function plural(count, singular, pluralForm = `${singular}s`) {
  return `${count} ${pluralWord(count, singular, pluralForm)}`;
}

export function formatGitRequiredError(commandName) {
  return `${commandName} needs a Git repository.\nFix: run it inside your project, or run \`git init\`.`;
}

export function shortenHomePath(targetPath, home) {
  if (typeof targetPath !== 'string' || !targetPath) return '';
  let resolvedHome = home;
  if (resolvedHome === undefined) {
    try {
      resolvedHome = process.env.HOME || homedir();
    } catch {
      resolvedHome = '';
    }
  }
  if (typeof resolvedHome !== 'string' || !resolvedHome) return targetPath;
  const trimmedHome = resolvedHome.length > 1 ? resolvedHome.replace(/[\\/]+$/, '') : resolvedHome;
  if (!trimmedHome || trimmedHome === '/' || (!isAbsolute(trimmedHome) && !/^[A-Za-z]:[\\/]/.test(trimmedHome))) {
    return targetPath;
  }
  if (targetPath === trimmedHome) return '~';
  if (targetPath.startsWith(`${trimmedHome}/`) || targetPath.startsWith(`${trimmedHome}\\`)) {
    return `~${targetPath.slice(trimmedHome.length)}`;
  }
  return targetPath;
}
