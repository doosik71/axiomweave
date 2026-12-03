//! Strict JSON and shared transport decoding (kernel-spec §§7, 22).
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, io::Read, ops::Index, rc::Rc};

pub type R<T> = Result<T, String>;
pub fn require(ok: bool, code: &str) -> R<()> {
    if ok { Ok(()) } else { Err(code.into()) }
}
#[derive(Clone, Debug)]
pub struct J(pub Rc<V>);
#[derive(Debug)]
pub enum V {
    S(String),
    N(String),
    A(Vec<J>),
    O(BTreeMap<String, J>),
}
impl J {
    pub fn s(&self) -> R<&str> {
        if let V::S(s) = &*self.0 {
            Ok(s)
        } else {
            Err("E_FORMAT".into())
        }
    }
    pub fn n(&self) -> R<usize> {
        if let V::N(n) = &*self.0 {
            // An unrepresentable index is necessarily outside every bounded table.
            // Retain the decimal spelling for hashing; saturate only for indexing.
            Ok(n.parse().unwrap_or(usize::MAX))
        } else {
            Err("E_FORMAT".into())
        }
    }
    pub fn a(&self) -> R<&[J]> {
        if let V::A(a) = &*self.0 {
            Ok(a)
        } else {
            Err("E_FORMAT".into())
        }
    }
    pub fn o(&self) -> R<&BTreeMap<String, J>> {
        if let V::O(o) = &*self.0 {
            Ok(o)
        } else {
            Err("E_FORMAT".into())
        }
    }
    pub fn has(&self, k: &str) -> bool {
        self.o().is_ok_and(|o| o.contains_key(k))
    }
    pub fn keys(&self, required: &str, optional: &str) -> R<()> {
        let o = self.o()?;
        require(
            required.split_whitespace().all(|k| o.contains_key(k))
                && o.keys().all(|k| {
                    required
                        .split_whitespace()
                        .chain(optional.split_whitespace())
                        .any(|s| s == k)
                }),
            "E_FORMAT",
        )
    }
    pub fn text(s: &str) -> Self {
        J(Rc::new(V::S(s.into())))
    }
}
// Indexing is only used after exact structural validation. Invalid input is never accepted
// after a panic: the public boundary catches it and reports E_INTERNAL.
impl Index<&str> for J {
    type Output = J;
    fn index(&self, k: &str) -> &J {
        &self.o().unwrap()[k]
    }
}
impl Index<usize> for J {
    type Output = J;
    fn index(&self, k: usize) -> &J {
        &self.a().unwrap()[k]
    }
}
// Parse containers directly so duplicate keys and arbitrary nonnegative integers are
// preserved. String escaping is delegated to serde_json's string decoder.
struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}
impl Parser<'_> {
    fn ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }
    fn take(&mut self, b: u8) -> bool {
        self.ws();
        if self.bytes.get(self.pos) == Some(&b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn string(&mut self) -> R<String> {
        self.ws();
        let start = self.pos;
        require(self.bytes.get(self.pos) == Some(&b'"'), "E_FORMAT")?;
        self.pos += 1;
        let mut escaped = false;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                let s: String =
                    serde_json::from_slice(&self.bytes[start..self.pos]).map_err(|_| "E_FORMAT")?;
                require(s.bytes().all(|c| (32..=126).contains(&c)), "E_FORMAT")?;
                return Ok(s);
            }
        }
        Err("E_FORMAT".into())
    }
    fn value(&mut self) -> R<J> {
        self.ws();
        let b = *self.bytes.get(self.pos).ok_or("E_FORMAT")?;
        match b {
            b'"' => Ok(J::text(&self.string()?)),
            b'[' => {
                self.pos += 1;
                let mut a = vec![];
                if !self.take(b']') {
                    loop {
                        a.push(self.value()?);
                        if self.take(b']') {
                            break;
                        }
                        require(self.take(b','), "E_FORMAT")?;
                    }
                }
                Ok(J(Rc::new(V::A(a))))
            }
            b'{' => {
                self.pos += 1;
                let mut o = BTreeMap::new();
                if !self.take(b'}') {
                    loop {
                        let k = self.string()?;
                        require(!o.contains_key(&k) && self.take(b':'), "E_FORMAT")?;
                        o.insert(k, self.value()?);
                        if self.take(b'}') {
                            break;
                        }
                        require(self.take(b','), "E_FORMAT")?;
                    }
                }
                Ok(J(Rc::new(V::O(o))))
            }
            b'-' | b'0'..=b'9' => {
                let negative = b == b'-';
                if negative {
                    self.pos += 1;
                }
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                let digits = &self.bytes[start..self.pos];
                require(!digits.is_empty(), "E_FORMAT")?;
                require(digits.len() == 1 || digits[0] != b'0', "E_FORMAT")?;
                require(!negative || digits == b"0", "E_FORMAT")?;
                require(digits.len() <= 4300, "E_FORMAT")?;
                Ok(J(Rc::new(V::N(
                    std::str::from_utf8(digits).unwrap().into(),
                ))))
            }
            _ => Err("E_FORMAT".into()),
        }
    }
}
pub fn canonical(j: &J, out: &mut impl std::io::Write) -> std::io::Result<()> {
    match &*j.0 {
        V::S(s) => {
            out.write_all(b"\"")?;
            for b in s.bytes() {
                if b == b'"' || b == b'\\' {
                    out.write_all(b"\\")?;
                }
                out.write_all(&[b])?;
            }
            out.write_all(b"\"")
        }
        V::N(n) => write!(out, "{n}"),
        V::A(a) => {
            out.write_all(b"[")?;
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.write_all(b",")?;
                }
                canonical(x, out)?;
            }
            out.write_all(b"]")
        }
        V::O(o) => {
            out.write_all(b"{")?;
            for (i, (k, x)) in o.iter().enumerate() {
                if i > 0 {
                    out.write_all(b",")?;
                }
                canonical(&J::text(k), out)?;
                out.write_all(b":")?;
                canonical(x, out)?;
            }
            out.write_all(b"}")
        }
    }
}
pub fn hash(j: &J, omit: &[&str]) -> String {
    struct Sink(Sha256);
    impl std::io::Write for Sink {
        fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
            self.0.update(b);
            Ok(b.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let o = j
        .o()
        .unwrap()
        .iter()
        .filter(|(k, _)| !omit.contains(&k.as_str()))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let mut sink = Sink(Sha256::new());
    canonical(&J(Rc::new(V::O(o))), &mut sink).unwrap();
    format!("sha256:{:x}", sink.0.finalize())
}
const MAX: usize = 64 * 1024 * 1024;
pub fn load(data: &[u8]) -> R<J> {
    require(data.len() <= MAX, "E_LIMIT")?;
    let mut plain = Vec::new();
    let bytes = if data.starts_with(&[31, 139]) {
        let mut gz = flate2::bufread::GzDecoder::new(data);
        (&mut gz)
            .take((MAX + 1) as u64)
            .read_to_end(&mut plain)
            .map_err(|_| "E_FORMAT".to_string())?;
        require(plain.len() <= MAX, "E_LIMIT")?;
        require(gz.into_inner().is_empty(), "E_FORMAT")?;
        plain.as_slice()
    } else {
        data
    };
    let (mut depth, mut quoted, mut escaped) = (0usize, false, false);
    for &b in bytes {
        if quoted {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                quoted = false;
            }
        } else if b == b'"' {
            quoted = true;
        } else if b == b'[' || b == b'{' {
            depth += 1;
            require(depth <= 512, "E_LIMIT")?;
        } else if b == b']' || b == b'}' {
            depth = depth.saturating_sub(1);
        }
    }
    let mut parser = Parser { bytes, pos: 0 };
    let j = parser.value()?;
    parser.ws();
    require(parser.pos == bytes.len(), "E_FORMAT")?;
    if !j.has("format_version") {
        return Err("E_FORMAT".into());
    }
    match j["format_version"].n()? {
        1 => Ok(j),
        2 => expand(j),
        _ => Err("E_VERSION".into()),
    }
}
#[derive(Clone, Copy)]
struct Stats {
    bytes: u64,
    nodes: u64,
    depth: usize,
}
fn expand(j: J) -> R<J> {
    j.keys("format format_version spec_version fragment kernel_version theory declarations bundle_hash shared","")?;
    let mut shared: Vec<(J, Stats)> = Vec::new();
    fn walk(x: &J, shared: &[(J, Stats)]) -> R<(J, Stats)> {
        if x.has("#") {
            x.keys("#", "")?;
            let i = x["#"].n()?;
            return shared.get(i).cloned().ok_or("E_FORMAT".into());
        }
        let mut st = Stats {
            bytes: 0,
            nodes: 1,
            depth: 1,
        };
        let mut child = |v: &J| -> R<J> {
            let (y, s) = walk(v, shared)?;
            st.bytes = st.bytes.saturating_add(s.bytes);
            st.nodes = st.nodes.saturating_add(s.nodes);
            st.depth = st.depth.max(s.depth + 1);
            Ok(y)
        };
        let y = match &*x.0 {
            V::A(a) => {
                let v = a.iter().map(&mut child).collect::<R<Vec<_>>>()?;
                st.bytes += 2 + a.len().saturating_sub(1) as u64;
                J(Rc::new(V::A(v)))
            }
            V::O(o) => {
                let v = o
                    .iter()
                    .map(|(k, v)| Ok((k.clone(), child(v)?)))
                    .collect::<R<BTreeMap<_, _>>>()?;
                st.bytes += 2
                    + o.len().saturating_sub(1) as u64
                    + o.keys()
                        .map(|k| {
                            let mut b = Vec::new();
                            canonical(&J::text(k), &mut b).unwrap();
                            b.len() as u64 + 1
                        })
                        .sum::<u64>();
                J(Rc::new(V::O(v)))
            }
            _ => {
                let mut b = Vec::new();
                canonical(x, &mut b).unwrap();
                st.bytes = b.len() as u64;
                x.clone()
            }
        };
        require(
            st.bytes <= 1024 * 1024 * 1024 && st.nodes <= 100_000_000,
            "E_LIMIT",
        )?;
        Ok((y, st))
    }
    require(j["shared"].a()?.len() <= 10_000_000, "E_LIMIT")?;
    for x in j["shared"].a()? {
        require(matches!(&*x.0, V::A(_) | V::O(_)), "E_FORMAT")?;
        shared.push(walk(x, &shared)?);
    }
    for d in j["declarations"].a()? {
        require(!d.has("#"), "E_FORMAT")?;
        for k in ["hash", "axioms"] {
            if d.has(k) {
                fn no_ref(x: &J) -> bool {
                    match &*x.0 {
                        V::O(o) => !o.contains_key("#") && o.values().all(no_ref),
                        V::A(a) => a.iter().all(no_ref),
                        _ => true,
                    }
                }
                require(no_ref(&d[k]), "E_FORMAT")?;
            }
        }
    }
    let mut o = j.o()?.clone();
    o.remove("shared");
    o.insert("format_version".into(), J(Rc::new(V::N("1".into()))));
    // References are permitted only inside declarations.
    let (decls, stats) = walk(&j["declarations"], &shared)?;
    require(stats.depth < 512, "E_LIMIT")?;
    o.insert("declarations".into(), decls);
    let result = J(Rc::new(V::O(o)));
    fn measure(x: &J, memo: &mut std::collections::HashMap<usize, Stats>) -> R<Stats> {
        let ptr = Rc::as_ptr(&x.0) as usize;
        if let Some(s) = memo.get(&ptr) {
            return Ok(*s);
        }
        let mut st = Stats {
            bytes: 0,
            nodes: 1,
            depth: 1,
        };
        let children: Vec<&J> = match &*x.0 {
            V::A(a) => a.iter().collect(),
            V::O(o) => o.values().collect(),
            _ => vec![],
        };
        for c in children {
            let s = measure(c, memo)?;
            st.bytes = st.bytes.saturating_add(s.bytes);
            st.nodes = st.nodes.saturating_add(s.nodes);
            st.depth = st.depth.max(s.depth + 1);
        }
        st.bytes += match &*x.0 {
            V::A(a) => 2 + a.len().saturating_sub(1) as u64,
            V::O(o) => {
                2 + o.len().saturating_sub(1) as u64
                    + o.keys()
                        .map(|k| {
                            let mut b = vec![];
                            canonical(&J::text(k), &mut b).unwrap();
                            b.len() as u64 + 1
                        })
                        .sum::<u64>()
            }
            _ => {
                let mut b = vec![];
                canonical(x, &mut b).unwrap();
                b.len() as u64
            }
        };
        require(
            st.bytes <= 1024 * 1024 * 1024 && st.nodes <= 100_000_000 && st.depth <= 512,
            "E_LIMIT",
        )?;
        memo.insert(ptr, st);
        Ok(st)
    }
    measure(&result, &mut std::collections::HashMap::new())?;
    Ok(result)
}
