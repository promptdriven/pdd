import { query } from './db.js';
import { OutOfStock } from './errors.js';

export async function take(sku, qty) {
  const [row] = await query('select stock from items where sku = ?', [sku]);
  if (!row || row.stock < qty) throw new OutOfStock(sku);
  await query('update items set stock = stock - ? where sku = ?', [qty, sku]);
}
