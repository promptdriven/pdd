import { quote } from './pricing.js';
import { reserve } from './inventory.js';

export async function checkout(cart) {
  for (const line of cart.lines) await reserve(line.sku, line.qty);
  return { total: quote(cart.lines) };
}
