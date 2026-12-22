import { quote } from '@/lib/pricing';
import { reserve } from './inventory';
import type { Cart } from './types.ts';

export async function checkout(cart: Cart): Promise<{ total: number }> {
  for (const line of cart.lines) await reserve(line.sku, line.qty);
  return { total: quote(cart.lines) };
}
