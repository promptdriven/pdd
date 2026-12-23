use crate::inventory::reserve;
use crate::pricing::{quote, Line};

pub struct Cart {
    pub lines: Vec<Line>,
}

pub struct Receipt {
    pub total: f64,
}

pub fn checkout(cart: &Cart) -> Result<Receipt, String> {
    for line in &cart.lines {
        reserve(&line.sku, line.qty)?;
    }
    Ok(Receipt { total: quote(&cart.lines) })
}
