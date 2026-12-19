export async function query(sql, params) {
  throw new Error(`no database configured for ${sql} ${params.length}`);
}
