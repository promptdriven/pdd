// Prompt: prompts/cli/scenario-compile.prompt.md

//! Shared exact-JSON engine for scenario compilation (`pdd-core`) and compiled code tests (`pdd-runtime`).
//!
//! Provides:
//! - Arbitrary-precision signed base-10^9 `BigInt` with exact arithmetic & `f64` comparison (`#3777`)
//! - `ExactValue` AST with strict duplicate-key checking, deep equality, and RFC 6901 JSON Pointer lookup
//! - `ExactJson` / `ExactObj` scenario AST preserving ECMAScript `OrdinaryOwnPropertyKeys` ordering
//!   and V8 `JSON.stringify` number formatting (`15.0` -> `15`, `-0.0` -> `0`, `[1e-6, 1e21)`)

use serde_json::{Map, Number, Value};
use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt::Write as _;

const BASE: u64 = 1_000_000_000;
const MAX_SAFE_INT: i64 = 9_007_199_254_740_991;
const MIN_SAFE_INT: i64 = -9_007_199_254_740_991;
const MAX_SAFE_INT_F64: f64 = 9_007_199_254_740_991.0;
const MIN_SAFE_INT_F64: f64 = -9_007_199_254_740_991.0;
const MAX_NESTING_DEPTH: usize = 256;

/// Arbitrary-precision signed base-10^9 integer (zero `f64` rounding on `9007199254740993` or
/// arbitrarily large integers).
#[derive(Debug, Clone, Eq)]
pub struct BigInt {
    neg: bool,
    /// Little-endian base-1_000_000_000 limbs; canonical zero has `neg = false, limbs = []`.
    limbs: Vec<u32>,
}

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
            let _ = write!(out, "{limb:09}");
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

    /// Characters in a string, items in a list or keys in an object.
    pub fn length(&self) -> Option<ExactValue> {
        let n = match self {
            ExactValue::String(text) => text.chars().count(),
            ExactValue::Array(items) => items.len(),
            ExactValue::Object(fields) => fields.len(),
            _ => return None,
        };
        Some(ExactValue::Int(BigInt::from_u64(n as u64)))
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
                    if f.is_finite() && f.fract() == 0.0 && f.abs() <= MAX_SAFE_INT_F64 {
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
            ExactValue::Float(f) => Number::from_f64(*f)
                .map(Value::Number)
                .unwrap_or(Value::Null),
            ExactValue::String(s) => Value::String(s.clone()),
            ExactValue::Array(arr) => Value::Array(arr.iter().map(Self::to_serde).collect()),
            ExactValue::Object(entries) => {
                let mut map = Map::new();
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
                if f.is_finite() && f.fract() == 0.0 && f.abs() <= MAX_SAFE_INT_F64 =>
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
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    reject_dup_keys: bool,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, reject_dup_keys: bool) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            depth: 0,
            reject_dup_keys,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<ExactValue, String> {
        self.skip_ws();
        let ch = self
            .peek()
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
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err("Invalid JSON literal.".to_string())
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("Unexpected end of unicode escape".to_string());
        }
        let hex = &self.src[self.pos..self.pos + 4];
        let val = u16::from_str_radix(hex, 16)
            .map_err(|_| format!("Invalid unicode escape '\\u{hex}'"))?;
        self.pos += 4;
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("Expected '\"'.".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        let mut chunk_start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                out.push_str(&self.src[chunk_start..self.pos]);
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                out.push_str(&self.src[chunk_start..self.pos]);
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "Unterminated escape in JSON string.".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.pos + 2 > self.bytes.len()
                                || self.bytes[self.pos] != b'\\'
                                || self.bytes[self.pos + 1] != b'u'
                            {
                                return Err("Lone leading surrogate in JSON string".to_string());
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("Invalid trailing surrogate in JSON string".to_string());
                            }
                            let cp =
                                0x10000 + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                            let ch = char::from_u32(cp)
                                .ok_or_else(|| "Invalid unicode scalar value".to_string())?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err("Lone trailing surrogate in JSON string".to_string());
                        } else {
                            let ch = char::from_u32(code as u32)
                                .ok_or_else(|| "Invalid unicode scalar value".to_string())?;
                            out.push(ch);
                        }
                    }
                    other => {
                        return Err(format!("Invalid escape character '\\{}'", other as char));
                    }
                }
                chunk_start = self.pos;
                continue;
            }
            if b < 0x20 {
                return Err("Unescaped control character in JSON string.".to_string());
            }
            self.pos += 1;
        }
        Err("Unterminated JSON string.".to_string())
    }

    fn parse_number(&mut self) -> Result<ExactValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err("Leading zero in JSON number.".to_string());
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err("Invalid JSON number.".to_string()),
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err("Invalid fractional part in JSON number.".to_string());
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err("Invalid exponent in JSON number.".to_string());
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let raw = &self.src[start..self.pos];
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
        self.depth += 1;
        if self.depth > MAX_NESTING_DEPTH {
            return Err("JSON nesting depth exceeded".to_string());
        }
        self.pos += 1;
        self.skip_ws();
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(ExactValue::Array(out));
        }
        loop {
            out.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(ExactValue::Array(out));
                }
                _ => return Err("Expected ',' or ']' in JSON array.".to_string()),
            }
        }
    }

    fn parse_object(&mut self) -> Result<ExactValue, String> {
        self.depth += 1;
        if self.depth > MAX_NESTING_DEPTH {
            return Err("JSON nesting depth exceeded".to_string());
        }
        self.pos += 1;
        self.skip_ws();
        let mut out: Vec<(String, ExactValue)> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(ExactValue::Object(out));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if self.reject_dup_keys && !seen.insert(key.clone()) {
                return Err(format!("Duplicate JSON key \"{key}\"."));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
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
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(ExactValue::Object(out));
                }
                _ => return Err("Expected ',' or '}' in JSON object.".to_string()),
            }
        }
    }

    fn parse_all(mut self) -> Result<ExactValue, String> {
        let val = self.parse_value()?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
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
    write_exact_value(val, None, 0, &mut out);
    out
}

pub fn stringify_exact_json_pretty(val: &ExactValue, indent: usize) -> String {
    let mut out = String::new();
    write_exact_value(val, Some(indent), 0, &mut out);
    out
}

/// Format a finite `f64` identically to JavaScript's `Number.prototype.toString()` / `JSON.stringify`.
fn format_js_f64(f: f64) -> String {
    if !f.is_finite() {
        return "null".to_string();
    }
    if f == 0.0 {
        return "0".to_string();
    }
    let abs = f.abs();
    if f.fract() == 0.0 && (MIN_SAFE_INT_F64..=MAX_SAFE_INT_F64).contains(&f) {
        return (f as i64).to_string();
    }
    let neg = f.is_sign_negative();
    let mag_str = format!("{abs}");
    if abs >= 1e21 || abs < 1e-6 {
        let exp_str = format!("{abs:e}");
        let js_exp = if let Some((mant, exp)) = exp_str.split_once('e') {
            if exp.starts_with('-') {
                format!("{mant}e{exp}")
            } else {
                format!("{mant}e+{exp}")
            }
        } else {
            exp_str
        };
        if neg {
            format!("-{js_exp}")
        } else {
            js_exp
        }
    } else if neg {
        format!("-{mag_str}")
    } else {
        mag_str
    }
}

fn write_json_string(out: &mut String, s: &str) {
    let escaped = serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_string());
    out.push_str(&escaped);
}

fn write_indent(out: &mut String, spaces: usize) {
    for _ in 0..spaces {
        out.push(' ');
    }
}

fn write_exact_value(val: &ExactValue, indent: Option<usize>, depth: usize, out: &mut String) {
    match val {
        ExactValue::Null => out.push_str("null"),
        ExactValue::Bool(true) => out.push_str("true"),
        ExactValue::Bool(false) => out.push_str("false"),
        ExactValue::Int(bi) => out.push_str(&bi.to_decimal_string()),
        ExactValue::Float(f) => out.push_str(&format_js_f64(*f)),
        ExactValue::String(s) => write_json_string(out, s),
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
                    write_indent(out, (depth + 1) * step);
                }
                write_exact_value(item, indent, depth + 1, out);
            }
            if let Some(step) = indent {
                out.push('\n');
                write_indent(out, depth * step);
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
                    write_indent(out, (depth + 1) * step);
                }
                write_json_string(out, k);
                out.push(':');
                if indent.is_some() {
                    out.push(' ');
                }
                write_exact_value(v, indent, depth + 1, out);
            }
            if let Some(step) = indent {
                out.push('\n');
                write_indent(out, depth * step);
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

// ---------------------------------------------------------------------------
// Scenario compiler exact-ordered AST (`ExactObj` / `ExactJson`) backed by
// the shared parser and JS-exact serializer above.
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
pub(crate) struct ExactObj {
    entries: Vec<(String, ExactJson)>,
}

impl ExactObj {
    pub(crate) fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn get(&self, key: &str) -> Option<&ExactJson> {
        self.entries
            .iter()
            .find_map(|(k, v)| (k == key).then_some(v))
    }

    pub(crate) fn get_mut(&mut self, key: &str) -> Option<&mut ExactJson> {
        self.entries
            .iter_mut()
            .find_map(|(k, v)| (k == key).then_some(v))
    }

    pub(crate) fn contains_key(&self, key: &str) -> bool {
        self.entries.iter().any(|(k, _)| k == key)
    }

    pub(crate) fn insert(&mut self, key: String, val: ExactJson) {
        if let Some((_, existing)) = self.entries.iter_mut().find(|(k, _)| k == &key) {
            *existing = val;
        } else {
            self.entries.push((key, val));
        }
    }

    pub(crate) fn remove(&mut self, key: &str) -> Option<ExactJson> {
        let idx = self.entries.iter().position(|(k, _)| k == key)?;
        Some(self.entries.remove(idx).1)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&String, &ExactJson)> {
        self.entries.iter().map(|(k, v)| (k, v))
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &String> {
        self.entries.iter().map(|(k, _)| k)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &ExactJson> {
        self.entries.iter().map(|(_, v)| v)
    }

    /// Return entries in ECMAScript `OrdinaryOwnPropertyKeys` order:
    /// canonical array index keys (`0 <= n < 2^32 - 1`) in ascending numeric order first,
    /// followed by all other string keys in insertion order.
    pub(crate) fn js_ordered_entries(&self) -> Vec<(&str, &ExactJson)> {
        let mut indices: Vec<(u32, usize)> = Vec::new();
        let mut others: Vec<usize> = Vec::with_capacity(self.entries.len());
        for (pos, (k, _)) in self.entries.iter().enumerate() {
            if let Some(idx) = parse_js_array_index(k) {
                indices.push((idx, pos));
            } else {
                others.push(pos);
            }
        }
        indices.sort_unstable_by_key(|&(idx, _)| idx);
        let mut out = Vec::with_capacity(self.entries.len());
        for (_, pos) in indices {
            let (k, v) = &self.entries[pos];
            out.push((k.as_str(), v));
        }
        for pos in others {
            let (k, v) = &self.entries[pos];
            out.push((k.as_str(), v));
        }
        out
    }
}

impl PartialEq for ExactObj {
    fn eq(&self, other: &Self) -> bool {
        if self.entries.len() != other.entries.len() {
            return false;
        }
        self.entries
            .iter()
            .all(|(k, v)| other.get(k).is_some_and(|ov| ov == v))
    }
}

#[derive(Debug, Clone)]
pub(crate) enum ExactJson {
    Null,
    Bool(bool),
    Int(i64),
    BigInt(String),
    Float(f64),
    Str(String),
    Array(Vec<ExactJson>),
    Object(ExactObj),
}

impl PartialEq for ExactJson {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Null, Self::Null) => true,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::BigInt(a), Self::BigInt(b)) => a == b,
            (Self::Float(a), Self::Float(b)) => a == b,
            (Self::Int(a), Self::Float(b)) | (Self::Float(b), Self::Int(a)) => (*a as f64) == *b,
            (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Array(a), Self::Array(b)) => a == b,
            (Self::Object(a), Self::Object(b)) => a == b,
            _ => false,
        }
    }
}

impl ExactJson {
    pub(crate) fn is_null(&self) -> bool {
        matches!(self, Self::Null)
    }

    pub(crate) fn is_object(&self) -> bool {
        matches!(self, Self::Object(_))
    }

    pub(crate) fn is_array(&self) -> bool {
        matches!(self, Self::Array(_))
    }

    pub(crate) fn is_string(&self) -> bool {
        matches!(self, Self::Str(_))
    }

    pub(crate) fn is_number(&self) -> bool {
        matches!(self, Self::Int(_) | Self::BigInt(_) | Self::Float(_))
    }

    pub(crate) fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub(crate) fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Int(n) if *n >= 0 => Some(*n as u64),
            Self::BigInt(s) => s.parse::<u64>().ok(),
            _ => None,
        }
    }

    pub(crate) fn as_array(&self) -> Option<&Vec<ExactJson>> {
        match self {
            Self::Array(arr) => Some(arr),
            _ => None,
        }
    }

    pub(crate) fn as_object(&self) -> Option<&ExactObj> {
        match self {
            Self::Object(obj) => Some(obj),
            _ => None,
        }
    }

    pub(crate) fn as_array_mut(&mut self) -> Option<&mut Vec<Self>> {
        match self {
            Self::Array(items) => Some(items),
            _ => None,
        }
    }

    pub(crate) fn as_object_mut(&mut self) -> Option<&mut ExactObj> {
        match self {
            Self::Object(obj) => Some(obj),
            _ => None,
        }
    }

    pub(crate) fn get(&self, key: &str) -> Option<&ExactJson> {
        self.as_object().and_then(|o| o.get(key))
    }

    pub(crate) fn js_truthy(&self) -> bool {
        match self {
            Self::Null => false,
            Self::Bool(b) => *b,
            Self::Int(n) => *n != 0,
            Self::BigInt(s) => s != "0" && s != "-0",
            Self::Float(f) => *f != 0.0 && !f.is_nan(),
            Self::Str(s) => !s.is_empty(),
            Self::Array(_) | Self::Object(_) => true,
        }
    }

    fn from_exact_value(val: ExactValue) -> Self {
        match val {
            ExactValue::Null => Self::Null,
            ExactValue::Bool(b) => Self::Bool(b),
            ExactValue::Int(bi) => {
                let raw = bi.to_decimal_string();
                if let Ok(n) = raw.parse::<i64>() {
                    if (MIN_SAFE_INT..=MAX_SAFE_INT).contains(&n) {
                        return Self::Int(n);
                    }
                }
                Self::BigInt(raw)
            }
            ExactValue::Float(f) => exact_num_from_f64(f),
            ExactValue::String(s) => Self::Str(s),
            ExactValue::Array(items) => {
                Self::Array(items.into_iter().map(Self::from_exact_value).collect())
            }
            ExactValue::Object(entries) => {
                let mut obj = ExactObj::new();
                for (k, v) in entries {
                    obj.insert(k, Self::from_exact_value(v));
                }
                Self::Object(obj)
            }
        }
    }
}

fn parse_js_array_index(key: &str) -> Option<u32> {
    let bytes = key.as_bytes();
    if bytes.is_empty() || bytes.len() > 10 {
        return None;
    }
    if bytes == b"0" {
        return Some(0);
    }
    if !(b'1'..=b'9').contains(&bytes[0]) || !bytes[1..].iter().all(u8::is_ascii_digit) {
        return None;
    }
    let val = key.parse::<u32>().ok()?;
    (val < u32::MAX).then_some(val)
}

pub(crate) fn exact_num_from_f64(f: f64) -> ExactJson {
    if !f.is_finite() {
        return ExactJson::Null;
    }
    if f == 0.0 {
        return ExactJson::Int(0);
    }
    if f.fract() == 0.0 && (MIN_SAFE_INT_F64..=MAX_SAFE_INT_F64).contains(&f) {
        return ExactJson::Int(f as i64);
    }
    ExactJson::Float(f)
}

pub(crate) fn from_serde_value(val: &Value) -> ExactJson {
    match val {
        Value::Null => ExactJson::Null,
        Value::Bool(b) => ExactJson::Bool(*b),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                if (MIN_SAFE_INT..=MAX_SAFE_INT).contains(&i) {
                    ExactJson::Int(i)
                } else {
                    ExactJson::BigInt(i.to_string())
                }
            } else if let Some(u) = n.as_u64() {
                if u <= MAX_SAFE_INT as u64 {
                    ExactJson::Int(u as i64)
                } else {
                    ExactJson::BigInt(u.to_string())
                }
            } else if let Some(f) = n.as_f64() {
                exact_num_from_f64(f)
            } else {
                ExactJson::Null
            }
        }
        Value::String(s) => ExactJson::Str(s.clone()),
        Value::Array(arr) => ExactJson::Array(arr.iter().map(from_serde_value).collect()),
        Value::Object(map) => {
            let mut obj = ExactObj::new();
            for (k, v) in map {
                obj.insert(k.clone(), from_serde_value(v));
            }
            ExactJson::Object(obj)
        }
    }
}

pub(crate) fn to_serde_value(val: &ExactJson) -> Value {
    match val {
        ExactJson::Null => Value::Null,
        ExactJson::Bool(b) => Value::Bool(*b),
        ExactJson::Int(n) => Value::Number((*n).into()),
        ExactJson::BigInt(s) => {
            if let Ok(u) = s.parse::<u64>() {
                Value::Number(u.into())
            } else if let Ok(i) = s.parse::<i64>() {
                Value::Number(i.into())
            } else if let Ok(f) = s.parse::<f64>() {
                Number::from_f64(f)
                    .map(Value::Number)
                    .unwrap_or(Value::Null)
            } else {
                Value::Null
            }
        }
        ExactJson::Float(f) => Number::from_f64(*f)
            .map(Value::Number)
            .unwrap_or(Value::Null),
        ExactJson::Str(s) => Value::String(s.clone()),
        ExactJson::Array(arr) => Value::Array(arr.iter().map(to_serde_value).collect()),
        ExactJson::Object(obj) => {
            let mut map = Map::new();
            for (k, v) in obj.iter() {
                map.insert(k.clone(), to_serde_value(v));
            }
            Value::Object(map)
        }
    }
}

pub(crate) fn parse_scenario_exact_json(text: &str) -> Result<ExactJson, String> {
    let trimmed = text.strip_prefix('\u{feff}').unwrap_or(text);
    Parser::new(trimmed, false)
        .parse_all()
        .map(ExactJson::from_exact_value)
}

fn write_scenario_exact_json(
    out: &mut String,
    val: &ExactJson,
    space: Option<usize>,
    depth: usize,
) {
    match val {
        ExactJson::Null => out.push_str("null"),
        ExactJson::Bool(true) => out.push_str("true"),
        ExactJson::Bool(false) => out.push_str("false"),
        ExactJson::Int(n) => {
            let _ = write!(out, "{n}");
        }
        ExactJson::BigInt(raw) => out.push_str(raw),
        ExactJson::Float(f) => out.push_str(&format_js_f64(*f)),
        ExactJson::Str(s) => write_json_string(out, s),
        ExactJson::Array(arr) => {
            if arr.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (idx, item) in arr.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                if let Some(sp) = space {
                    out.push('\n');
                    write_indent(out, (depth + 1) * sp);
                }
                write_scenario_exact_json(out, item, space, depth + 1);
            }
            if let Some(sp) = space {
                out.push('\n');
                write_indent(out, depth * sp);
            }
            out.push(']');
        }
        ExactJson::Object(obj) => {
            let ordered = obj.js_ordered_entries();
            if ordered.is_empty() {
                out.push_str("{}");
                return;
            }
            out.push('{');
            for (idx, (k, v)) in ordered.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                if let Some(sp) = space {
                    out.push('\n');
                    write_indent(out, (depth + 1) * sp);
                }
                write_json_string(out, k);
                if space.is_some() {
                    out.push_str(": ");
                } else {
                    out.push(':');
                }
                write_scenario_exact_json(out, v, space, depth + 1);
            }
            if let Some(sp) = space {
                out.push('\n');
                write_indent(out, depth * sp);
            }
            out.push('}');
        }
    }
}

pub(crate) fn stringify_scenario_exact_json(val: &ExactJson, space: Option<usize>) -> String {
    let mut out = String::new();
    write_scenario_exact_json(&mut out, val, space, 0);
    out
}

/// Inspect raw JSON text of a prompt's Runtime interface block to extract exact numeric source
/// tokens for `/limits/max_steps` and `/limits/max_model_calls` (catching `1.0`, `1e0`, etc.).
pub fn extract_limits_raw_number_tokens(raw_json: &str) -> (Option<String>, Option<String>) {
    fn skip_ws(bytes: &[u8], pos: &mut usize) {
        while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t' | b'\n' | b'\r') {
            *pos += 1;
        }
    }
    fn read_str(src: &str, bytes: &[u8], pos: &mut usize) -> Option<String> {
        if bytes.get(*pos) != Some(&b'"') {
            return None;
        }
        let start = *pos;
        *pos += 1;
        while *pos < bytes.len() {
            match bytes[*pos] {
                b'\\' => *pos += 2,
                b'"' => {
                    *pos += 1;
                    return serde_json::from_str::<String>(&src[start..*pos]).ok();
                }
                _ => *pos += 1,
            }
        }
        None
    }
    fn skip_val(src: &str, bytes: &[u8], pos: &mut usize, depth: usize) -> Option<()> {
        if depth > MAX_NESTING_DEPTH {
            return None;
        }
        skip_ws(bytes, pos);
        match bytes.get(*pos)? {
            b'"' => {
                let _ = read_str(src, bytes, pos)?;
                Some(())
            }
            b'{' => {
                *pos += 1;
                skip_ws(bytes, pos);
                if bytes.get(*pos) == Some(&b'}') {
                    *pos += 1;
                    return Some(());
                }
                loop {
                    skip_ws(bytes, pos);
                    let _ = read_str(src, bytes, pos)?;
                    skip_ws(bytes, pos);
                    if bytes.get(*pos) != Some(&b':') {
                        return None;
                    }
                    *pos += 1;
                    skip_val(src, bytes, pos, depth + 1)?;
                    skip_ws(bytes, pos);
                    match bytes.get(*pos) {
                        Some(b',') => *pos += 1,
                        Some(b'}') => {
                            *pos += 1;
                            return Some(());
                        }
                        _ => return None,
                    }
                }
            }
            b'[' => {
                *pos += 1;
                skip_ws(bytes, pos);
                if bytes.get(*pos) == Some(&b']') {
                    *pos += 1;
                    return Some(());
                }
                loop {
                    skip_val(src, bytes, pos, depth + 1)?;
                    skip_ws(bytes, pos);
                    match bytes.get(*pos) {
                        Some(b',') => *pos += 1,
                        Some(b']') => {
                            *pos += 1;
                            return Some(());
                        }
                        _ => return None,
                    }
                }
            }
            _ => {
                while *pos < bytes.len()
                    && !matches!(
                        bytes[*pos],
                        b' ' | b'\t' | b'\n' | b'\r' | b',' | b'}' | b']'
                    )
                {
                    *pos += 1;
                }
                Some(())
            }
        }
    }

    let bytes = raw_json.as_bytes();
    let mut pos = 0usize;
    skip_ws(bytes, &mut pos);
    if bytes.get(pos) != Some(&b'{') {
        return (None, None);
    }
    pos += 1;
    let mut max_steps_tok = None;
    let mut max_model_calls_tok = None;
    skip_ws(bytes, &mut pos);
    if bytes.get(pos) == Some(&b'}') {
        return (None, None);
    }
    loop {
        skip_ws(bytes, &mut pos);
        let Some(key) = read_str(raw_json, bytes, &mut pos) else {
            break;
        };
        skip_ws(bytes, &mut pos);
        if bytes.get(pos) != Some(&b':') {
            break;
        }
        pos += 1;
        skip_ws(bytes, &mut pos);
        if key == "limits" && bytes.get(pos) == Some(&b'{') {
            pos += 1;
            skip_ws(bytes, &mut pos);
            if bytes.get(pos) != Some(&b'}') {
                loop {
                    skip_ws(bytes, &mut pos);
                    let Some(lk) = read_str(raw_json, bytes, &mut pos) else {
                        break;
                    };
                    skip_ws(bytes, &mut pos);
                    if bytes.get(pos) != Some(&b':') {
                        break;
                    }
                    pos += 1;
                    skip_ws(bytes, &mut pos);
                    let val_start = pos;
                    if skip_val(raw_json, bytes, &mut pos, 2).is_none() {
                        break;
                    }
                    let tok = raw_json[val_start..pos].trim().to_string();
                    if lk == "max_steps" {
                        max_steps_tok = Some(tok);
                    } else if lk == "max_model_calls" {
                        max_model_calls_tok = Some(tok);
                    }
                    skip_ws(bytes, &mut pos);
                    match bytes.get(pos) {
                        Some(b',') => pos += 1,
                        Some(b'}') => {
                            pos += 1;
                            break;
                        }
                        _ => break,
                    }
                }
            } else {
                pos += 1;
            }
        } else if skip_val(raw_json, bytes, &mut pos, 1).is_none() {
            break;
        }
        skip_ws(bytes, &mut pos);
        match bytes.get(pos) {
            Some(b',') => pos += 1,
            Some(b'}') | None => break,
            _ => break,
        }
    }
    (max_steps_tok, max_model_calls_tok)
}
