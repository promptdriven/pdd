pub struct Line {
    pub sku: String,
    pub qty: i64,
    pub price: f64,
}

pub fn quote(lines: &[Line]) -> f64 {
    lines.iter().map(|line| line.price * line.qty as f64).sum()
}
