import { quote } from '@/lib/pricing';
import type { Cart } from '@/types';

export function report(carts: Cart[]): number[] {
  return carts.map((cart) => quote(cart.lines));
}
