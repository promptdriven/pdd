import { redeem } from './coupon.js';
import { OutOfStock } from './errors.js';
import { quote } from './pricing.js';
import { take } from './stockroom.js';

export async function fill(lines) {
  const missing = [];
  for (const line of lines) {
    try {
      await take(line.sku, line.qty);
    } catch (error) {
      if (!(error instanceof OutOfStock)) throw error;
      missing.push(line.sku);
    }
  }
  return missing;
}

export function discounted(lines) {
  return quote(lines) - redeem();
}
