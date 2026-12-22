import { Status } from './status.ts';

export function isPaid(status: string): boolean {
  return status === Status.Paid;
}
