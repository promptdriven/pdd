use std::sync::atomic::{AtomicBool, Ordering};

static USED: AtomicBool = AtomicBool::new(false);

pub fn redeem() -> f64 {
    if USED.swap(true, Ordering::SeqCst) { 0.0 } else { 3.0 }
}
