import type { Status } from './status.ts';

export function label(status: Status): string {
  return `status: ${status}`;
}
