//! Exact arbitrarily-large integer (`BigInt`) JSON AST, parser, serializer, strict
//! duplicate-key checker, and exact arithmetic (`#3777`) with zero `f64` precision loss.

use serde_json::Value;
use std::cmp::Ordering;
use std::collections::HashSet;

/// Arbitrary-precision signed base-10^9 integer (zero `f64` rounding on `9007199254740993` or
/// arbitrarily large integers).
#[derive(Debug, Clone, Eq)]
pub struct BigInt {
    neg: bool,
    /// Little-endian base-1_000_000_000 limbs; canonical zero has `neg = false, limbs = []`.
    limbs: Vec<u32>,
}

const BASE: u64 = 1_000_000_000;

impl BigInt {
    pub fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    pub fn from_i64(n: i64) -> Self {
        Self::from_i128(n as i128)
    }

    pub fn from_u64(n: u64) -> Self {
        Self::from_u128(n as u128)
    }

    pub fn from_i128(n: i128) -> Self {
        if n == 0 {
            return Self::zero();
        }
        let neg = n < 0;
        let mag = n.unsigned_abs();
        let mut out = Self::from_u128(mag);
        out.neg = neg;
        out.normalize();
        out
    }

    pub fn from_u128(mut mag: u128) -> Self {
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % (BASE as u128)) as u32);
            mag /= BASE as u128;
        }
        Self { neg: false, limbs }
    }

    pub fn parse_decimal(s: &str) -> Option<Self> {
        let bytes = s.as_bytes();
        if bytes.is_empty() {
            return None;
        }
        let (neg, rest) = if bytes[0] == b'-' {
            (true, &s[1..])
        } else {
            (false, s)
        };
        if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        if rest.len() > 1 && rest.starts_with('0') {
            return None;
        }
        let mut limbs = Vec::new();
        let mut end = rest.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let chunk: u32 = rest[start..end].parse().ok()?;
            limbs.push(chunk);
            end = start;
        }
        let mut out = Self { neg, limbs };
        out.normalize();
        Some(out)
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_positive(&self) -> bool {
        !self.neg && !self.limbs.is_empty()
    }

    pub fn to_decimal_string(&self) -> String {
        if self.limbs.is_empty() {
            return "0".to_string();
        }
        let mut out = String::new();
        if self.neg {
            out.push('-');
        }
        let mut it = self.limbs.iter().rev();
        if let Some(first) = it.next() {
            out.push_str(&first.to_string());
        }
        for limb in it {
            out.push_str(&format!("{limb:09}"));
        }
        out
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn cmp_mag(&self, other: &Self) -> Ordering {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len().cmp(&other.limbs.len());
        }
        for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
            if a != b {
                return a.cmp(b);
            }
        }
        Ordering::Equal
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let len = a.len().max(b.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry = 0u64;
        for i in 0..len {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let sum = av + bv + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Assumes `|a| >= |b|`.
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for (i, &limb) in a.iter().enumerate() {
            let av = limb as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        out
    }

    pub fn add_exact(&self, other: &Self) -> Self {
        if self.neg == other.neg {
            let mut out = Self {
                neg: self.neg,
                limbs: Self::add_mag(&self.limbs, &other.limbs),
            };
            out.normalize();
            out
        } else {
            match self.cmp_mag(other) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut out = Self {
                        neg: self.neg,
                        limbs: Self::sub_mag(&self.limbs, &other.limbs),
                    };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = Self {
                        neg: other.neg,
                        limbs: Self::sub_mag(&other.limbs, &self.limbs),
                    };
                    out.normalize();
                    out
                }
            }
        }
    }

    pub fn mul_exact(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let prod = (a as u64) * (b as u64) + (out[i + j] as u64) + carry;
                out[i + j] = (prod % BASE) as u32;
                carry = prod / BASE;
            }
            let mut idx = i + other.limbs.len();
            while carry > 0 {
                let sum = (out[idx] as u64) + carry;
                out[idx] = (sum % BASE) as u32;
                carry = sum / BASE;
                idx += 1;
            }
        }
        let mut res = Self {
            neg: self.neg != other.neg,
            limbs: out,
        };
        res.normalize();
        res
    }

    /// Compare a `BigInt` against a finite `f64` with full precision.
    pub fn cmp_f64(&self, f: f64) -> Option<Ordering> {
        if !f.is_finite() {
            return None;
        }
        let floor_val = f.floor();
        if let Some(floor_bi) = bigint_from_integral_f64(floor_val) {
            match self.cmp(&floor_bi) {
                Ordering::Less => Some(Ordering::Less),
                Ordering::Greater => Some(Ordering::Greater),
                Ordering::Equal => {
                    if f == floor_val {
                        Some(Ordering::Equal)
                    } else {
                        Some(Ordering::Less)
                    }
                }
            }
        } else {
            None
        }
    }
}

fn bigint_from_integral_f64(v: f64) -> Option<BigInt> {
    if !v.is_finite() || v.fract() != 0.0 {
        return None;
    }
    if v == 0.0 {
        return Some(BigInt::zero());
    }
    let bits = v.to_bits();
    let neg = (bits >> 63) != 0;
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
    let mantissa = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
    let shift = exp - 52;
    let mut bi = if shift >= 0 {
        let mut cur = BigInt::from_u64(mantissa);
        let two = BigInt::from_u64(2);
        for _ in 0..shift {
            cur = cur.mul_exact(&two);
        }
        cur
    } else {
        BigInt::from_u64(mantissa >> (-shift))
    };
    bi.neg = neg;
    bi.normalize();
    Some(bi)
}

impl PartialEq for BigInt {
    fn eq(&self, other: &Self) -> bool {
        self.neg == other.neg && self.limbs == other.limbs
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.cmp_mag(other),
            (true, true) => other.cmp_mag(self),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// JSON value preserving arbitrary-precision integers verbatim and object key order.
#[derive(Debug, Clone)]
pub enum ExactValue {
    Null,
    Bool(bool),
    Int(BigInt),
    Float(f64),
    String(String),
    Array(Vec<ExactValue>),
    Object(Vec<(String, ExactValue)>),
}

impl ExactValue {
    pub fn is_object(&self) -> bool {
        matches!(self, ExactValue::Object(_))
    }

    pub fn as_object(&self) -> Option<&[(String, ExactValue)]> {
        match self {
            ExactValue::Object(entries) => Some(entries),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[ExactValue]> {
        match self {
            ExactValue::Array(arr) => Some(arr),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            ExactValue::String(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            ExactValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&ExactValue> {
        self.as_object()?
            .iter()
            .rev()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    pub fn has_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn from_serde(v: &Value) -> Self {
        match v {
            Value::Null => ExactValue::Null,
            Value::Bool(b) => ExactValue::Bool(*b),
            Value::Number(n) => {
                if let Some(i) = n.as_i64() {
                    ExactValue::Int(BigInt::from_i64(i))
                } else if let Some(u) = n.as_u64() {
                    ExactValue::Int(BigInt::from_u64(u))
                } else if let Some(f) = n.as_f64() {
                    if f.is_finite() && f.fract() == 0.0 && f.abs() <= 9_007_199_254_740_991.0 {
                        ExactValue::Int(BigInt::from_i64(f as i64))
                    } else {
                        ExactValue::Float(f)
                    }
                } else {
                    ExactValue::Null
                }
            }
            Value::String(s) => ExactValue::String(s.clone()),
            Value::Array(arr) => ExactValue::Array(arr.iter().map(Self::from_serde).collect()),
            Value::Object(map) => ExactValue::Object(
                map.iter()
                    .map(|(k, val)| (k.clone(), Self::from_serde(val)))
                    .collect(),
            ),
        }
    }

    pub fn to_serde(&self) -> Value {
        match self {
            ExactValue::Null => Value::Null,
            ExactValue::Bool(b) => Value::Bool(*b),
            ExactValue::Int(bi) => {
                let s = bi.to_decimal_string();
                if let Ok(i) = s.parse::<i64>() {
                    Value::Number(i.into())
                } else if let Ok(u) = s.parse::<u64>() {
                    Value::Number(u.into())
                } else {
                    Value::String(s)
                }
            }
            ExactValue::Float(f) => serde_json::Number::from_f64(*f)
                .map(Value::Number)
                .unwrap_or(Value::Null),
            ExactValue::String(s) => Value::String(s.clone()),
            ExactValue::Array(arr) => Value::Array(arr.iter().map(Self::to_serde).collect()),
            ExactValue::Object(entries) => {
                let mut map = serde_json::Map::new();
                for (k, v) in entries {
                    map.insert(k.clone(), v.to_serde());
                }
                Value::Object(map)
            }
        }
    }

    pub fn as_exact_bigint(&self) -> Option<BigInt> {
        match self {
            ExactValue::Int(bi) => Some(bi.clone()),
            ExactValue::Float(f)
                if f.is_finite() && f.fract() == 0.0 && f.abs() <= 9_007_199_254_740_991.0 =>
            {
                Some(BigInt::from_i64(*f as i64))
            }
            _ => None,
        }
    }

    pub fn truthy(&self) -> bool {
        match self {
            ExactValue::Null => false,
            ExactValue::Bool(b) => *b,
            ExactValue::Int(bi) => !bi.is_zero(),
            ExactValue::Float(f) => *f != 0.0 && !f.is_nan(),
            ExactValue::String(s) => !s.is_empty(),
            ExactValue::Array(_) | ExactValue::Object(_) => true,
        }
    }
}

/// Deep exact equality matching JS `isDeepStrictEqual(exactValue(a), exactValue(b))`.
pub fn exact_deep_eq(a: &ExactValue, b: &ExactValue) -> bool {
    match (a, b) {
        (ExactValue::Null, ExactValue::Null) => true,
        (ExactValue::Bool(x), ExactValue::Bool(y)) => x == y,
        (ExactValue::String(x), ExactValue::String(y)) => x == y,
        (ExactValue::Int(x), ExactValue::Int(y)) => x == y,
        (ExactValue::Float(x), ExactValue::Float(y)) => {
            if x.is_nan() || y.is_nan() {
                false
            } else {
                *x == *y
            }
        }
        (ExactValue::Int(x), ExactValue::Float(y)) => x.cmp_f64(*y) == Some(Ordering::Equal),
        (ExactValue::Float(x), ExactValue::Int(y)) => y.cmp_f64(*x) == Some(Ordering::Equal),
        (ExactValue::Array(xa), ExactValue::Array(xb)) => {
            xa.len() == xb.len() && xa.iter().zip(xb).all(|(x, y)| exact_deep_eq(x, y))
        }
        (ExactValue::Object(oa), ExactValue::Object(ob)) => {
            if oa.len() != ob.len() {
                return false;
            }
            oa.iter().all(|(k, va)| {
                ob.iter()
                    .find(|(kb, _)| kb == k)
                    .is_some_and(|(_, vb)| exact_deep_eq(va, vb))
            })
        }
        _ => false,
    }
}

/// Exact numeric ordering across `BigInt` and finite `f64`.
pub fn compare_exact_numbers(a: &ExactValue, b: &ExactValue) -> Option<Ordering> {
    match (a, b) {
        (ExactValue::Int(x), ExactValue::Int(y)) => Some(x.cmp(y)),
        (ExactValue::Int(x), ExactValue::Float(y)) => x.cmp_f64(*y),
        (ExactValue::Float(x), ExactValue::Int(y)) => y.cmp_f64(*x).map(Ordering::reverse),
        (ExactValue::Float(x), ExactValue::Float(y)) if x.is_finite() && y.is_finite() => {
            x.partial_cmp(y)
        }
        _ => None,
    }
}

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
    reject_dup_keys: bool,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str, reject_dup_keys: bool) -> Self {
        Self {
            src: text.as_bytes(),
            pos: 0,
            reject_dup_keys,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len()
            && matches!(self.src[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self) -> Result<ExactValue, String> {
        self.skip_ws();
        let &ch = self
            .src
            .get(self.pos)
            .ok_or_else(|| "Unexpected end of JSON input.".to_string())?;
        match ch {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(ExactValue::String),
            b't' => self.expect_lit(b"true", ExactValue::Bool(true)),
            b'f' => self.expect_lit(b"false", ExactValue::Bool(false)),
            b'n' => self.expect_lit(b"null", ExactValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => Err(format!("Unexpected token '{}' in JSON.", ch as char)),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: ExactValue) -> Result<ExactValue, String> {
        if self.src[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err("Invalid JSON literal.".to_string())
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        let start = self.pos;
        if self.src.get(self.pos) != Some(&b'"') {
            return Err("Expected '\"'.".to_string());
        }
        self.pos += 1;
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            if b == b'\\' {
                self.pos += 2;
                if self.pos > self.src.len() {
                    return Err("Unterminated escape in JSON string.".to_string());
                }
            } else if b == b'"' {
                self.pos += 1;
                let slice = std::str::from_utf8(&self.src[start..self.pos])
                    .map_err(|_| "Invalid UTF-8 in JSON string.".to_string())?;
                return serde_json::from_str::<String>(slice)
                    .map_err(|e| format!("Invalid JSON string: {e}"));
            } else if b < 0x20 {
                return Err("Unescaped control character in JSON string.".to_string());
            } else {
                self.pos += 1;
            }
        }
        Err("Unterminated JSON string.".to_string())
    }

    fn parse_number(&mut self) -> Result<ExactValue, String> {
        let start = self.pos;
        if self.src.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        match self.src.get(self.pos) {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.src.get(self.pos), Some(b'0'..=b'9')) {
                    return Err("Leading zero in JSON number.".to_string());
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.src.get(self.pos), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err("Invalid JSON number.".to_string()),
        }
        let mut is_float = false;
        if self.src.get(self.pos) == Some(&b'.') {
            is_float = true;
            self.pos += 1;
            if !matches!(self.src.get(self.pos), Some(b'0'..=b'9')) {
                return Err("Invalid fractional part in JSON number.".to_string());
            }
            while matches!(self.src.get(self.pos), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.src.get(self.pos), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.src.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.src.get(self.pos), Some(b'0'..=b'9')) {
                return Err("Invalid exponent in JSON number.".to_string());
            }
            while matches!(self.src.get(self.pos), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let raw = std::str::from_utf8(&self.src[start..self.pos])
            .map_err(|_| "Invalid UTF-8 in JSON number.".to_string())?;
        if !is_float {
            let bi = BigInt::parse_decimal(raw)
                .ok_or_else(|| format!("Invalid integer token \"{raw}\"."))?;
            return Ok(ExactValue::Int(bi));
        }
        let f: f64 = raw
            .parse()
            .map_err(|_| format!("Invalid float token \"{raw}\"."))?;
        if !f.is_finite() {
            return Err(format!("Non-finite float token \"{raw}\"."));
        }
        Ok(ExactValue::Float(f))
    }

    fn parse_array(&mut self) -> Result<ExactValue, String> {
        self.pos += 1;
        self.skip_ws();
        let mut out = Vec::new();
        if self.src.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(ExactValue::Array(out));
        }
        loop {
            out.push(self.parse_value()?);
            self.skip_ws();
            match self.src.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(ExactValue::Array(out));
                }
                _ => return Err("Expected ',' or ']' in JSON array.".to_string()),
            }
        }
    }

    fn parse_object(&mut self) -> Result<ExactValue, String> {
        self.pos += 1;
        self.skip_ws();
        let mut out: Vec<(String, ExactValue)> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        if self.src.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(ExactValue::Object(out));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if self.reject_dup_keys && !seen.insert(key.clone()) {
                return Err(format!("Duplicate JSON key \"{key}\"."));
            }
            self.skip_ws();
            if self.src.get(self.pos) != Some(&b':') {
                return Err("Expected ':' after object key.".to_string());
            }
            self.pos += 1;
            let val = self.parse_value()?;
            if !self.reject_dup_keys {
                if let Some(slot) = out.iter_mut().find(|(k, _)| k == &key) {
                    slot.1 = val;
                } else {
                    out.push((key, val));
                }
            } else {
                out.push((key, val));
            }
            self.skip_ws();
            match self.src.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(ExactValue::Object(out));
                }
                _ => return Err("Expected ',' or '}' in JSON object.".to_string()),
            }
        }
    }
}

impl<'a> Parser<'a> {
    fn parse_all(mut self) -> Result<ExactValue, String> {
        let val = self.parse_value()?;
        self.skip_ws();
        if self.pos != self.src.len() {
            return Err("Trailing characters after JSON value.".to_string());
        }
        Ok(val)
    }
}

pub fn parse_exact_json(text: &str) -> Result<ExactValue, String> {
    Parser::new(text, false).parse_all()
}

pub fn parse_strict_exact_json(text: &str) -> Result<ExactValue, String> {
    Parser::new(text, true).parse_all()
}

pub fn stringify_exact_json(val: &ExactValue) -> String {
    let mut out = String::new();
    write_exact_json(val, None, 0, &mut out);
    out
}

pub fn stringify_exact_json_pretty(val: &ExactValue, indent: usize) -> String {
    let mut out = String::new();
    write_exact_json(val, Some(indent), 0, &mut out);
    out
}

fn format_js_number(n: &serde_json::Number) -> String {
    if let Some(i) = n.as_i64() {
        return i.to_string();
    }
    if let Some(u) = n.as_u64() {
        return u.to_string();
    }
    if let Some(f) = n.as_f64() {
        if !f.is_finite() {
            return "null".to_string();
        }
        if f == 0.0 {
            return "0".to_string();
        }
        if f.fract() == 0.0 && f.abs() < 1e21 && f.abs() < (i128::MAX as f64) {
            return (f as i128).to_string();
        }
        return serde_json::to_string(&f).unwrap_or_else(|_| n.to_string());
    }
    n.to_string()
}

fn write_exact_json(val: &ExactValue, indent: Option<usize>, depth: usize, out: &mut String) {
    match val {
        ExactValue::Null => out.push_str("null"),
        ExactValue::Bool(true) => out.push_str("true"),
        ExactValue::Bool(false) => out.push_str("false"),
        ExactValue::Int(bi) => out.push_str(&bi.to_decimal_string()),
        ExactValue::Float(f) => {
            if let Some(num) = serde_json::Number::from_f64(*f) {
                out.push_str(&format_js_number(&num));
            } else {
                out.push_str("null");
            }
        }
        ExactValue::String(s) => {
            let escaped = serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_string());
            out.push_str(&escaped);
        }
        ExactValue::Array(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if let Some(step) = indent {
                    out.push('\n');
                    for _ in 0..(depth + 1) * step {
                        out.push(' ');
                    }
                }
                write_exact_json(item, indent, depth + 1, out);
            }
            if let Some(step) = indent {
                out.push('\n');
                for _ in 0..depth * step {
                    out.push(' ');
                }
            }
            out.push(']');
        }
        ExactValue::Object(entries) => {
            if entries.is_empty() {
                out.push_str("{}");
                return;
            }
            out.push('{');
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if let Some(step) = indent {
                    out.push('\n');
                    for _ in 0..(depth + 1) * step {
                        out.push(' ');
                    }
                }
                let escaped = serde_json::to_string(k).unwrap_or_else(|_| "\"\"".to_string());
                out.push_str(&escaped);
                out.push(':');
                if indent.is_some() {
                    out.push(' ');
                }
                write_exact_json(v, indent, depth + 1, out);
            }
            if let Some(step) = indent {
                out.push('\n');
                for _ in 0..depth * step {
                    out.push(' ');
                }
            }
            out.push('}');
        }
    }
}

pub fn is_valid_json_pointer(pointer: &str) -> bool {
    if pointer.is_empty() {
        return true;
    }
    if !pointer.starts_with('/') {
        return false;
    }
    let bytes = pointer.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'~' {
            if !matches!(bytes.get(i + 1), Some(b'0' | b'1')) {
                return false;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    true
}

#[derive(Debug)]
pub enum PointerLookup<'a> {
    Found(&'a ExactValue),
    Missing,
    Invalid,
}

pub fn resolve_json_pointer<'a>(root: &'a ExactValue, pointer: &str) -> PointerLookup<'a> {
    if !is_valid_json_pointer(pointer) {
        return PointerLookup::Invalid;
    }
    if pointer.is_empty() {
        return PointerLookup::Found(root);
    }
    let mut cur = root;
    for raw_tok in pointer[1..].split('/') {
        let tok = raw_tok.replace("~1", "/").replace("~0", "~");
        match cur {
            ExactValue::Array(arr) => {
                if tok.is_empty()
                    || (tok.len() > 1 && tok.starts_with('0'))
                    || !tok.bytes().all(|b| b.is_ascii_digit())
                {
                    return PointerLookup::Missing;
                }
                let Ok(idx) = tok.parse::<usize>() else {
                    return PointerLookup::Missing;
                };
                match arr.get(idx) {
                    Some(next) => cur = next,
                    None => return PointerLookup::Missing,
                }
            }
            ExactValue::Object(_) => match cur.get(&tok) {
                Some(next) => cur = next,
                None => return PointerLookup::Missing,
            },
            _ => return PointerLookup::Missing,
        }
    }
    PointerLookup::Found(cur)
}
