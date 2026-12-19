import { place } from './place.js';

export function notify(id) {
  return typeof place === 'function' ? `sent ${id}` : '';
}
