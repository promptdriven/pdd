import type { Line } from '../types.ts';

export function quote(
  lines: Line[],
  onLine: (line: Line, subtotal: number) => void = () => {},
  currency: string = 'USD',
): number {
  let sum = 0;
  for (const line of lines) {
    sum += line.price * line.qty;
    onLine(line, sum);
  }
  return currency === 'USD' ? sum : Math.round(sum * 100) / 100;
}
