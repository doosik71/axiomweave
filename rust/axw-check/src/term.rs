//! Interned normal terms; de Bruijn and hereditary substitution, independent of Python.
use crate::json::{J, R, V, require};
use std::collections::{BTreeMap, HashMap};
pub type Id = usize;
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Name(String),
    Fun(Box<Ty>, Box<Ty>),
    Data(String, Vec<Ty>),
}
impl Ty {
    pub fn name(s: &str) -> Self {
        Self::Name(s.into())
    }
    pub fn fun(a: Ty, b: Ty) -> Self {
        Self::Fun(Box::new(a), Box::new(b))
    }
    pub fn subst(&self, m: &BTreeMap<String, Ty>) -> R<Self> {
        fn go(
            t: &Ty,
            m: &BTreeMap<String, Ty>,
            replace: bool,
            depth: usize,
            budget: &mut usize,
        ) -> R<Ty> {
            *budget += 1;
            require(*budget <= 10_000_000 && depth <= 512, "E_LIMIT")?;
            Ok(match t {
                Ty::Name(n) => {
                    if replace && let Some(v) = m.get(n) {
                        return go(v, m, false, depth, budget);
                    }
                    Ty::Name(n.clone())
                }
                Ty::Fun(a, b) => Ty::fun(
                    go(a, m, replace, depth + 1, budget)?,
                    go(b, m, replace, depth + 1, budget)?,
                ),
                Ty::Data(n, ts) => Ty::Data(
                    n.clone(),
                    ts.iter()
                        .map(|t| go(t, m, replace, depth + 1, budget))
                        .collect::<R<_>>()?,
                ),
            })
        }
        go(self, m, true, 0, &mut 0)
    }
    pub fn names(&self, out: &mut Vec<String>) {
        match self {
            Self::Name(n) => out.push(n.clone()),
            Self::Fun(a, b) => {
                a.names(out);
                b.names(out)
            }
            Self::Data(n, ts) => {
                out.push(n.clone());
                for t in ts {
                    t.names(out)
                }
            }
        }
    }
}
pub fn ident(s: &str, local: bool) -> R<()> {
    require(
        !s.is_empty() && s.len() <= if local { 255 } else { 1023 },
        "E_NAME",
    )?;
    let parts: Vec<_> = s.split('.').collect();
    require(
        if local {
            parts.len() == 1
                && !['\0'].contains(&s.chars().next().unwrap())
                && !matches!(s, "and" | "or" | "imp" | "false")
        } else {
            parts.len() >= 2
        },
        "E_NAME",
    )?;
    require(
        parts.iter().all(|p| {
            !p.is_empty()
                && p.len() <= 255
                && (p.as_bytes()[0].is_ascii_alphabetic() || p.starts_with('_'))
                && p.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        }),
        "E_NAME",
    )
}
pub fn ty(j: &J, f: u8, first_order: bool) -> R<Ty> {
    if let V::S(s) = &*j.0 {
        if s == "prop" {
            require(first_order || f >= 3, "E_FRAGMENT")?;
        } else {
            ident(s, !s.contains('.'))?;
            require(first_order || s.contains('.') || f >= 3, "E_FRAGMENT")?;
        }
        return Ok(Ty::name(s));
    }
    let a = j.a()?;
    require(!first_order, "E_FORMAT")?;
    require(a.len() == 3, "E_FORMAT")?;
    match a[0].s()? {
        "fun" => {
            require(f >= 5, "E_FRAGMENT")?;
            Ok(Ty::fun(ty(&a[1], f, false)?, ty(&a[2], f, false)?))
        }
        "ty" => {
            require(f >= 7, "E_FRAGMENT")?;
            ident(a[1].s()?, false)?;
            let ts = a[2].a()?;
            require(!ts.is_empty(), "E_FORMAT")?;
            Ok(Ty::Data(
                a[1].s()?.into(),
                ts.iter().map(|t| ty(t, f, false)).collect::<R<_>>()?,
            ))
        }
        _ => Err("E_FORMAT".into()),
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    False,
    Atom(String),
    Var(usize),
    Bin(String, Id, Id),
    Bind(String, Ty, Id),
    Const(String, String, Vec<Ty>, Vec<Id>),
    Schema(String, Vec<Id>),
    Call(usize, Vec<Id>),
}
#[derive(Default)]
pub struct Arena {
    pub nodes: Vec<Node>,
    map: HashMap<Node, Id>,
    pub steps: usize,
    pub start: usize,
    heights: Vec<usize>,
    beta: usize,
    nesting: usize,
}
impl Arena {
    pub fn begin(&mut self) {
        self.steps = 0;
        self.start = self.nodes.len();
        self.beta = 0;
        self.nesting = 0;
    }
    pub fn add(&mut self, n: Node) -> R<Id> {
        self.steps += 1;
        require(
            self.steps <= 10_000_000 && self.nodes.len().saturating_sub(self.start) < 10_000_000,
            "E_LIMIT",
        )?;
        if let Some(i) = self.map.get(&n) {
            return Ok(*i);
        }
        let height = 1 + match &n {
            Node::Bin(_, a, b) => self.heights[*a].max(self.heights[*b]),
            Node::Bind(_, _, b) => self.heights[*b],
            Node::Const(_, _, _, a) | Node::Schema(_, a) | Node::Call(_, a) => {
                a.iter().map(|&v| self.heights[v]).max().unwrap_or(0)
            }
            _ => 0,
        };
        require(height <= 512, "E_LIMIT")?;
        self.heights.push(height);
        let i = self.nodes.len();
        self.nodes.push(n.clone());
        self.map.insert(n, i);
        Ok(i)
    }
    pub fn var(&mut self, i: usize) -> R<Id> {
        self.add(Node::Var(i))
    }
    pub fn bin(&mut self, s: &str, a: Id, b: Id) -> R<Id> {
        self.add(Node::Bin(s.into(), a, b))
    }
    pub fn bind(&mut self, s: &str, t: Ty, b: Id) -> R<Id> {
        self.add(Node::Bind(s.into(), t, b))
    }
    pub fn parse(&mut self, j: &J, f: u8, prop: bool) -> R<Id> {
        let a = j.a()?;
        require(!a.is_empty(), "E_FORMAT")?;
        let s = a[0].s()?;
        let min = match s {
            "atom" | "false" | "and" | "or" | "imp" => 0,
            "var" | "app" | "pred" | "pvar" | "forall" | "exists" => 1,
            "eq" => 2,
            "lam" | "call" => 5,
            "papp" => 7,
            _ => return Err("E_FORMAT".into()),
        };
        require(f >= min, "E_FRAGMENT")?;
        if f < 5 {
            require(
                if prop {
                    !matches!(s, "var" | "app")
                } else {
                    matches!(s, "var" | "app")
                },
                "E_FORMAT",
            )?;
        }
        let arity = match s {
            "false" => 1,
            "atom" | "var" => 2,
            "papp" => 4,
            _ => 3,
        };
        require(a.len() == arity, "E_FORMAT")?;
        let n = match s {
            "false" => Node::False,
            "atom" => {
                ident(a[1].s()?, true)?;
                Node::Atom(a[1].s()?.into())
            }
            "var" => Node::Var(a[1].n()?),
            "and" | "or" | "imp" | "eq" => {
                let x = self.parse(&a[1], f, s != "eq")?;
                let y = self.parse(&a[2], f, s != "eq")?;
                Node::Bin(s.into(), x, y)
            }
            "forall" | "exists" | "lam" => {
                let t = ty(&a[1], f, false)?;
                let x = self.parse(&a[2], f, s != "lam")?;
                Node::Bind(s.into(), t, x)
            }
            "app" | "pred" | "pvar" | "papp" => {
                let name = a[1].s()?;
                ident(name, s == "pvar")?;
                let ts = if s == "papp" {
                    let ts = a[2].a()?;
                    require(!ts.is_empty(), "E_FORMAT")?;
                    ts.iter().map(|t| ty(t, f, false)).collect::<R<Vec<_>>>()?
                } else {
                    vec![]
                };
                let args = a[if s == "papp" { 3 } else { 2 }]
                    .a()?
                    .iter()
                    .map(|x| self.parse(x, f, false))
                    .collect::<R<Vec<_>>>()?;
                if s == "pvar" {
                    require(!args.is_empty(), "E_FORMAT")?;
                    Node::Schema(name.into(), args)
                } else {
                    Node::Const(s.into(), name.into(), ts, args)
                }
            }
            "call" => {
                let args = a[2]
                    .a()?
                    .iter()
                    .map(|x| self.parse(x, f, false))
                    .collect::<R<Vec<_>>>()?;
                require(!args.is_empty(), "E_FORMAT")?;
                Node::Call(a[1].n()?, args)
            }
            _ => unreachable!(),
        };
        self.add(n)
    }
    // Simultaneously replace a block of binders. None means lowering and detects escape.
    pub fn inst(&mut self, x: Id, args: &[Id]) -> R<Id> {
        self.transform(x, 0, Some(args), 0, 0)
    }
    pub fn shift(&mut self, x: Id, amount: isize, cut: usize) -> R<Id> {
        self.transform(x, 0, None, amount, cut)
    }
    fn transform(
        &mut self,
        x: Id,
        d: usize,
        args: Option<&[Id]>,
        shift: isize,
        cut: usize,
    ) -> R<Id> {
        self.nesting += 1;
        if self.nesting > 4096 {
            self.nesting -= 1;
            return Err("E_LIMIT".into());
        }
        let result = self.transform_inner(x, d, args, shift, cut);
        self.nesting -= 1;
        result
    }
    fn transform_inner(
        &mut self,
        x: Id,
        d: usize,
        args: Option<&[Id]>,
        shift: isize,
        cut: usize,
    ) -> R<Id> {
        require(d <= 512, "E_LIMIT")?;
        let n = self.nodes[x].clone();
        let idx = |i: usize| -> R<usize> {
            if i < d + cut {
                Ok(i)
            } else {
                let v = i as isize + shift;
                require(v >= d as isize, "E_VAR_ESCAPE")?;
                Ok(v as usize)
            }
        };
        let out = match n {
            Node::Var(i) | Node::Call(i, _) => {
                let old = if let Node::Call(_, a) = self.nodes[x].clone() {
                    a
                } else {
                    vec![]
                };
                let a = old
                    .iter()
                    .map(|&t| self.transform(t, d, args, shift, cut))
                    .collect::<R<Vec<_>>>()?;
                if let Some(ts) = args {
                    if i >= d && i < d + ts.len() {
                        let v = self.shift(ts[ts.len() - 1 - (i - d)], d as isize, 0)?;
                        return self.apply(v, &a);
                    }
                    let k = if i >= d + ts.len() { i - ts.len() } else { i };
                    if a.is_empty() {
                        Node::Var(k)
                    } else {
                        Node::Call(k, a)
                    }
                } else {
                    let k = idx(i)?;
                    if a.is_empty() {
                        Node::Var(k)
                    } else {
                        Node::Call(k, a)
                    }
                }
            }
            Node::Bin(s, a, b) => {
                let a = self.transform(a, d, args, shift, cut)?;
                let b = self.transform(b, d, args, shift, cut)?;
                Node::Bin(s, a, b)
            }
            Node::Bind(s, t, b) => {
                let b = self.transform(b, d + 1, args, shift, cut)?;
                Node::Bind(s, t, b)
            }
            Node::Const(s, n, ts, a) => Node::Const(
                s,
                n,
                ts,
                a.iter()
                    .map(|&t| self.transform(t, d, args, shift, cut))
                    .collect::<R<_>>()?,
            ),
            Node::Schema(n, a) => Node::Schema(
                n,
                a.iter()
                    .map(|&t| self.transform(t, d, args, shift, cut))
                    .collect::<R<_>>()?,
            ),
            n => n,
        };
        self.add(out)
    }
    pub fn apply(&mut self, x: Id, args: &[Id]) -> R<Id> {
        self.nesting += 1;
        if self.nesting > 4096 {
            self.nesting -= 1;
            return Err("E_LIMIT".into());
        }
        let result = self.apply_inner(x, args);
        self.nesting -= 1;
        result
    }
    fn apply_inner(&mut self, x: Id, args: &[Id]) -> R<Id> {
        if args.is_empty() {
            return Ok(x);
        }
        let n = match self.nodes[x].clone() {
            Node::Var(i) => Node::Call(i, args.to_vec()),
            Node::Call(i, mut a) => {
                a.extend(args);
                Node::Call(i, a)
            }
            Node::Const(s, n, ts, mut a) => {
                a.extend(args);
                Node::Const(s, n, ts, a)
            }
            Node::Bind(s, _, b) if s == "lam" => {
                self.beta += 1;
                require(self.beta <= 1_000_000, "E_LIMIT")?;
                let b = self.inst(b, &args[..1])?;
                return self.apply(b, &args[1..]);
            }
            _ => return Err("E_TYPE".into()),
        };
        self.add(n)
    }
    pub fn types(&mut self, x: Id, m: &BTreeMap<String, Ty>) -> R<Id> {
        let n = match self.nodes[x].clone() {
            Node::Bin(s, a, b) => {
                let a = self.types(a, m)?;
                let b = self.types(b, m)?;
                Node::Bin(s, a, b)
            }
            Node::Bind(s, t, b) => {
                let b = self.types(b, m)?;
                Node::Bind(s, t.subst(m)?, b)
            }
            Node::Const(s, n, ts, a) => Node::Const(
                s,
                n,
                ts.iter().map(|t| t.subst(m)).collect::<R<_>>()?,
                a.iter().map(|&v| self.types(v, m)).collect::<R<_>>()?,
            ),
            Node::Schema(n, a) => {
                Node::Schema(n, a.iter().map(|&v| self.types(v, m)).collect::<R<_>>()?)
            }
            Node::Call(i, a) => {
                Node::Call(i, a.iter().map(|&v| self.types(v, m)).collect::<R<_>>()?)
            }
            n => n,
        };
        self.add(n)
    }
    pub fn schemas(&mut self, x: Id, m: &BTreeMap<String, (usize, Id)>, d: usize) -> R<Id> {
        let n = self.nodes[x].clone();
        if let Node::Atom(name) | Node::Schema(name, _) = &n
            && let Some(&(k, b)) = m.get(name)
        {
            let args = if let Node::Schema(_, a) = &n {
                a.as_slice()
            } else {
                &[]
            };
            let b = self.shift(b, d as isize, k)?;
            return self.inst(b, args);
        }
        let n = match n {
            Node::Bin(s, a, b) => {
                let a = self.schemas(a, m, d)?;
                let b = self.schemas(b, m, d)?;
                Node::Bin(s, a, b)
            }
            Node::Bind(s, t, b) => {
                let b = self.schemas(b, m, d + 1)?;
                Node::Bind(s, t, b)
            }
            Node::Const(s, n, ts, a) => Node::Const(
                s,
                n,
                ts,
                a.iter().map(|&v| self.schemas(v, m, d)).collect::<R<_>>()?,
            ),
            Node::Schema(n, a) => Node::Schema(
                n,
                a.iter().map(|&v| self.schemas(v, m, d)).collect::<R<_>>()?,
            ),
            Node::Call(i, a) => Node::Call(
                i,
                a.iter().map(|&v| self.schemas(v, m, d)).collect::<R<_>>()?,
            ),
            n => n,
        };
        self.add(n)
    }
    pub fn children(&self, x: Id) -> Vec<Id> {
        match &self.nodes[x] {
            Node::Bin(_, a, b) => vec![*a, *b],
            Node::Bind(_, _, b) => vec![*b],
            Node::Const(_, _, _, a) | Node::Schema(_, a) | Node::Call(_, a) => a.clone(),
            _ => vec![],
        }
    }
    pub fn schema_free(&self, x: Id) -> bool {
        !matches!(self.nodes[x], Node::Atom(_) | Node::Schema(..))
            && self.children(x).iter().all(|&v| self.schema_free(v))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn beta_limit_is_per_declaration_and_rejects_before_more_reduction() {
        let mut a = Arena::default();
        let v = a.var(0).unwrap();
        let identity = a.bind("lam", Ty::name("prop"), v).unwrap();
        let value = a.add(Node::False).unwrap();
        a.begin();
        for _ in 0..1_000_000 {
            assert_eq!(a.apply(identity, &[value]).unwrap(), value);
        }
        assert_eq!(a.apply(identity, &[value]).unwrap_err(), "E_LIMIT");
        a.begin();
        assert_eq!(a.apply(identity, &[value]).unwrap(), value);
    }
}
