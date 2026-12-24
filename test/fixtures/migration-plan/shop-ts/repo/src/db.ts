export interface Row {
  stock: number;
}

export async function query(sql: string, params: unknown[]): Promise<Row[]> {
  throw new Error(`no database configured for ${sql} ${params.length}`);
}
