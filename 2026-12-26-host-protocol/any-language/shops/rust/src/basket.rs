use crate::coupon::redeem;
use crate::errors::StockError;
use crate::pricing::{quote, Line};
use crate::stockroom::take;

pub fn fill(lines: &[Line]) -> Vec<String> {
    let mut missing = vec![];
    for line in lines {
        match take(&line.sku, line.qty) {
            Ok(()) => {}
            Err(StockError::OutOfStock) => missing.push(line.sku.clone()),
            Err(other) => panic!("{other:?}"),
        }
    }
    missing
}

pub fn discounted(lines: &[Line]) -> f64 {
    quote(lines) - redeem()
}
