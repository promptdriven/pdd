use crate::db::query;
use crate::errors::StockError;
use serde_json::json;

pub fn take(sku: &str, qty: i64) -> Result<(), StockError> {
    let rows = query("select stock from items where sku = ?", &[json!(sku)]);
    let stock = rows.first().and_then(|row| row["stock"].as_i64()).ok_or(StockError::Unknown)?;
    if stock < qty {
        return Err(StockError::OutOfStock);
    }
    query("update items set stock = stock - ? where sku = ?", &[json!(qty), json!(sku)]);
    Ok(())
}
