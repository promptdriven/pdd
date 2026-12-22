import { query } from './db';

export async function reserve(sku: string, qty: number): Promise<void> {
  const [row] = await query('select stock from items where sku = ?', [sku]);
  if (!row || row.stock < qty) throw new Error('OUT_OF_STOCK');
  await query('update items set stock = stock - ? where sku = ?', [qty, sku]);
}
