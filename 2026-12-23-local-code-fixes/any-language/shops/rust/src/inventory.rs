use crate::db::query;
use serde_json::json;

pub fn reserve(sku: &str, qty: i64) -> Result<(), String> {
    let rows = query("select stock from items where sku = ?", &[json!(sku)]);
    let stock = rows.first().and_then(|row| row["stock"].as_i64());
    if stock.is_none_or(|stock| stock < qty) {
        return Err("OUT_OF_STOCK".into());
    }
    query("update items set stock = stock - ? where sku = ?", &[json!(qty), json!(sku)]);
    Ok(())
}
