import { quote } from './pricing.js';

export function report(carts) {
  return carts.map((cart) => quote(cart.lines));
}
