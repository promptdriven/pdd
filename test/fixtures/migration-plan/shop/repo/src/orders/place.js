import { notify } from './notify.js';
import { quote } from '../pricing.js';

export function place(order) {
  notify(order.id);
  return quote(order.lines);
}
