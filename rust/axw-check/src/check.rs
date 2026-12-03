use crate::json::{J, R, hash, load, require};
use crate::term::{Arena, Id, Node, Ty, ident, ty};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
type Axioms = BTreeSet<String>;
type Signature = BTreeMap<String, Vec<Ty>>;
type Hyp = BTreeMap<String, (Id, usize)>;
type Branch = (String, Vec<Ty>, Vec<usize>);
const EXT: [&str; 2] = ["hol.funext", "hol.propext"];
const CHOICE: &str = "hol.choice.unique_choice";
const NAT: &str = "arith.Nat";
pub fn policy(ext: bool) -> BTreeMap<String, String> {
    let pairs = [
        (
            "classical.em",
            "e3dde0812143549271fc6753bfb9f64adce3be606a7b1eedfdd7feff7282c0dc",
        ),
        (
            "arith.succ_ne_zero",
            "756e2b6a0efec199b64ec6aa4e3e49407a16bc4fb14130af5bd6765bdfd7bd56",
        ),
        (
            "arith.succ_inj",
            "fde2203bfef7f1ccf157aa7b975f46b7ddd9c9e545a9d36de32c9bee438d3f4b",
        ),
        (
            "arith.add_zero",
            "811b749e6d0bcb653f48075bef18d9552b7855bca3750ed14a522aa40d066ba4",
        ),
        (
            "arith.add_succ",
            "40292ce86e7e2590f7db45aaf6195ec0f7b372d4abc8c51f59e293ad75123087",
        ),
        (
            "arith.mul_zero",
            "ed7db7a8ebb11ea9ba0a5110b05e9a330e8e7bc990dcbec68d0015c1daf066f1",
        ),
        (
            "arith.mul_succ",
            "baf1f29869d1ebc264b5d6220b854553ba76adc8715b012f0c8902d08d89067a",
        ),
        (
            "arith.induction",
            "b34d4328e56bf5d1eea2660ea593047f902ededfebb8a082ec6e7b5252339115",
        ),
        (
            "hol.funext",
            "4e21f56e05dc8749ffcef6a3d3010106d4110d66a6e4048db7b452cc2f0e79fa",
        ),
        (
            "hol.propext",
            "b54e189c203650d266d5f407fe54189182716ac43cacc7ed2f93269ad81a54a6",
        ),
        (
            CHOICE,
            "516871a08e397d4b3898a705bd029ab4e7c341f2cb2c674665515849603cd074",
        ),
    ];
    pairs[..if ext { 11 } else { 8 }]
        .iter()
        .map(|(n, h)| (n.to_string(), format!("sha256:{h}")))
        .collect()
}
fn arith() -> Axioms {
    policy(false)
        .into_keys()
        .filter(|n| n.starts_with("arith."))
        .collect()
}
fn ext() -> Axioms {
    EXT.iter().map(|s| s.to_string()).collect()
}
fn params(j: &J, key: &str, f: u8, allow_empty: bool) -> R<Vec<String>> {
    if !j.has(key) {
        return Ok(vec![]);
    }
    let a = j[key].a()?;
    require(allow_empty || !a.is_empty(), "E_FORMAT")?;
    let mut out = vec![];
    for v in a {
        let s = v.s()?;
        ident(s, true)?;
        require(f < 5 || s != "prop", "E_NAME")?;
        require(!out.iter().any(|x| x == s), "E_FORMAT")?;
        out.push(s.into());
    }
    Ok(out)
}
fn hash_text(j: &J) -> R<()> {
    let s = j.s()?;
    require(
        s.len() == 71
            && s.starts_with("sha256:")
            && s[7..]
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        "E_FORMAT",
    )
}
#[derive(Clone)]
struct Decl {
    raw: J,
    kind: String,
    statement: Option<Id>,
    params: Vec<String>,
    deps: Axioms,
}
#[derive(Clone)]
struct Const {
    args: Vec<Ty>,
    result: Ty,
    params: Vec<String>,
    extension: bool,
}
#[derive(Clone)]
struct Sort {
    kind: String,
    params: Vec<String>,
    order: usize,
    extension: bool,
}
pub struct Checker {
    a: Arena,
    f: u8,
    env: BTreeMap<String, Decl>,
    cs: BTreeMap<String, Const>,
    ss: BTreeMap<String, Sort>,
    local: Vec<String>,
}
impl Checker {
    fn new(f: u8) -> Self {
        Self {
            a: Arena::default(),
            f,
            env: BTreeMap::new(),
            cs: BTreeMap::new(),
            ss: BTreeMap::new(),
            local: vec![],
        }
    }
    fn valid_ty(&self, t: &Ty) -> R<()> {
        match t {
            Ty::Name(n) if (n == "prop" && self.f >= 5) || self.local.contains(n) => Ok(()),
            Ty::Name(n) => {
                let s = self.ss.get(n).ok_or("E_UNKNOWN_DECL")?;
                require(s.params.is_empty(), "E_TYPE")
            }
            Ty::Fun(a, b) => {
                self.valid_ty(a)?;
                self.valid_ty(b)
            }
            Ty::Data(n, ts) => {
                let s = self.ss.get(n).ok_or("E_UNKNOWN_DECL")?;
                require(s.kind == "inductive", "E_UNKNOWN_DECL")?;
                require(s.params.len() == ts.len(), "E_TYPE")?;
                for t in ts {
                    self.valid_ty(t)?;
                }
                Ok(())
            }
        }
    }
    fn read_ty(&self, j: &J) -> R<Ty> {
        let t = ty(j, self.f, false)?;
        self.valid_ty(&t)?;
        Ok(t)
    }
    fn type_of(&self, x: Id, d: &[Ty], sig: &mut Signature) -> R<Ty> {
        let prop = Ty::name("prop");
        match &self.a.nodes[x] {
            Node::False => Ok(prop),
            Node::Atom(n) => {
                if let Some(ts) = sig.insert(n.clone(), vec![]) {
                    require(ts.is_empty(), "E_TYPE")?;
                }
                Ok(prop)
            }
            Node::Schema(n, args) => {
                let ts = args
                    .iter()
                    .map(|&v| self.type_of(v, d, sig))
                    .collect::<R<Vec<_>>>()?;
                if let Some(old) = sig.insert(n.clone(), ts.clone()) {
                    require(old == ts, "E_TYPE")?;
                }
                Ok(prop)
            }
            Node::Var(i) => d.iter().rev().nth(*i).cloned().ok_or("E_TYPE".into()),
            Node::Call(i, args) => {
                let t = d.iter().rev().nth(*i).cloned().ok_or("E_TYPE")?;
                self.consume(t, args, d, sig)
            }
            Node::Bind(s, t, b) => {
                self.valid_ty(t)?;
                let mut ds = d.to_vec();
                ds.push(t.clone());
                let r = self.type_of(*b, &ds, sig)?;
                if s == "lam" {
                    Ok(Ty::fun(t.clone(), r))
                } else {
                    require(r == prop, "E_TYPE")?;
                    Ok(prop)
                }
            }
            Node::Bin(s, a, b) => {
                let t = self.type_of(*a, d, sig)?;
                let u = self.type_of(*b, d, sig)?;
                require(t == u && (s == "eq" || t == prop), "E_TYPE")?;
                Ok(prop)
            }
            Node::Const(tag, n, types, args) => {
                let c = if n == "arith.Nat.rec" && self.f == 7 {
                    self.nat_const()?
                } else {
                    self.cs.get(n).cloned().ok_or("E_UNKNOWN_DECL")?
                };
                require((tag == "papp") == !c.params.is_empty(), "E_TYPE")?;
                require(types.len() == c.params.len(), "E_TYPE")?;
                for t in types {
                    self.valid_ty(t)?;
                }
                let m = c
                    .params
                    .iter()
                    .cloned()
                    .zip(types.iter().cloned())
                    .collect();
                require(
                    args.len() >= c.args.len() && (self.f >= 7 || args.len() == c.args.len()),
                    "E_TYPE",
                )?;
                for (t, &v) in c.args.iter().zip(args) {
                    require(self.type_of(v, d, sig)? == t.subst(&m)?, "E_TYPE")?;
                }
                let r = self.consume(c.result.subst(&m)?, &args[c.args.len()..], d, sig)?;
                if tag != "papp" {
                    require((tag == "pred") == (r == prop), "E_TYPE")?;
                }
                Ok(r)
            }
        }
    }
    fn consume(&self, mut t: Ty, args: &[Id], d: &[Ty], sig: &mut Signature) -> R<Ty> {
        for &v in args {
            if let Ty::Fun(a, b) = t {
                require(self.type_of(v, d, sig)? == *a, "E_TYPE")?;
                t = *b;
            } else {
                return Err("E_TYPE".into());
            }
        }
        Ok(t)
    }
    fn prop(&mut self, j: &J, d: &[Ty]) -> R<Id> {
        let x = self.a.parse(j, self.f, true)?;
        require(
            self.type_of(x, d, &mut BTreeMap::new())? == Ty::name("prop"),
            "E_TYPE",
        )?;
        Ok(x)
    }
    fn term(&mut self, j: &J, d: &[Ty]) -> R<(Id, Ty)> {
        let x = self.a.parse(j, self.f, false)?;
        let t = self.type_of(x, d, &mut BTreeMap::new())?;
        Ok((x, t))
    }
    fn need(&self, ns: &Axioms) -> R<()> {
        let p = policy(true);
        for n in ns {
            let d = self.env.get(n).ok_or("E_DEFINITION")?;
            require(
                d.kind == "axiom" && d.raw["hash"].s()? == p[n],
                "E_DEFINITION",
            )?;
        }
        Ok(())
    }
    fn nat_const(&self) -> R<Const> {
        let mut ns = arith();
        ns.extend(ext());
        ns.insert(CHOICE.into());
        self.need(&ns)?;
        require(self.ss.contains_key(NAT), "E_UNKNOWN_DECL")?;
        let g = Ty::name("%result");
        Ok(Const {
            args: vec![
                g.clone(),
                Ty::fun(Ty::name(NAT), Ty::fun(g.clone(), g.clone())),
                Ty::name(NAT),
            ],
            result: g,
            params: vec!["%result".into()],
            extension: false,
        })
    }
    fn split_bin(&self, x: Id, tag: &str) -> R<(Id, Id)> {
        if let Node::Bin(s, a, b) = &self.a.nodes[x]
            && s == tag
        {
            return Ok((*a, *b));
        }
        Err("E_RULE_MISMATCH".into())
    }
    fn split_bind(&self, x: Id, tag: &str) -> R<(Ty, Id)> {
        if let Node::Bind(s, t, b) = &self.a.nodes[x]
            && s == tag
        {
            return Ok((t.clone(), *b));
        }
        Err("E_RULE_MISMATCH".into())
    }
    fn proof_shape(&mut self, p: &J) -> R<()> {
        p.o()?;
        require(p.has("rule"), "E_FORMAT")?;
        let r = p["rule"].s()?;
        let (keys, opt, min, children, props, terms) = match r {
            "hyp" => ("name", "", 0, "", "", ""),
            "and_i" => ("left right", "", 0, "left right", "", ""),
            "and_e1" | "and_e2" => ("of", "", 0, "of", "", ""),
            "or_i1" => ("of right", "", 0, "of", "right", ""),
            "or_i2" => ("left of", "", 0, "of", "left", ""),
            "or_e" => (
                "of left_name left right_name right",
                "",
                0,
                "of left right",
                "",
                "",
            ),
            "imp_i" => ("name hyp body", "", 0, "body", "hyp", ""),
            "imp_e" => ("fn arg", "", 0, "fn arg", "", ""),
            "false_e" => ("of goal", "", 0, "of", "goal", ""),
            "thm" | "ax" => ("name hash subst", "sorts", 0, "", "", ""),
            "all_i" => ("sort body", "", 1, "body", "", ""),
            "all_e" => ("of term", "", 1, "of", "", "term"),
            "ex_i" => ("prop witness of", "", 1, "of", "prop", "witness"),
            "ex_e" => ("of name body", "", 1, "of body", "", ""),
            "eq_refl" => ("term", "", 2, "", "", "term"),
            "eq_e" => ("eq motive of", "", 2, "eq of", "motive", ""),
            "def" => ("name hash", "types", 4, "", "", ""),
            "typedef_pred" | "typedef_inj" | "spec" => ("name hash", "", 6, "", "", ""),
            "typedef_lift" => ("name hash args", "", 6, "", "", ""),
            "ind_inj" | "ind_rec" => ("name hash ctor types", "", 7, "", "", ""),
            "ind_distinct" => ("name hash ctors types", "", 7, "", "", ""),
            "ind_induct" => ("name hash types", "", 7, "", "", ""),
            "nat_rec" => ("ctor types", "", 7, "", "", ""),
            _ => return Err("E_FORMAT".into()),
        };
        require(self.f >= min, "E_FRAGMENT")?;
        p.keys(&format!("rule {keys}"), opt)?;
        for k in ["name", "left_name", "right_name"] {
            if p.has(k) {
                ident(p[k].s()?, matches!(r, "hyp" | "imp_i" | "ex_e" | "or_e"))?;
            }
        }
        if p.has("hash") {
            hash_text(&p["hash"])?;
        }
        for k in children.split_whitespace() {
            self.proof_shape(&p[k])?;
        }
        for k in props.split_whitespace() {
            self.a.parse(&p[k], self.f, true)?;
        }
        for k in terms.split_whitespace() {
            self.a.parse(&p[k], self.f, false)?;
        }
        if p.has("sort") {
            ty(&p["sort"], self.f, false)?;
        }
        for k in ["types", "args"] {
            if p.has(k)
                && matches!(
                    r,
                    "def"
                        | "typedef_lift"
                        | "ind_inj"
                        | "ind_rec"
                        | "ind_distinct"
                        | "ind_induct"
                        | "nat_rec"
                )
            {
                require(k != "types" || self.f >= 7, "E_FRAGMENT")?;
                let a = p[k].a()?;
                require(r != "def" || !a.is_empty(), "E_FORMAT")?;
                for t in a {
                    ty(t, self.f, false)?;
                }
            }
        }
        if p.has("ctor") {
            p["ctor"].n()?;
        }
        if p.has("ctors") {
            let a = p["ctors"].a()?;
            require(a.len() == 2, "E_FORMAT")?;
            require(a[0].n()? < a[1].n()?, "E_FORMAT")?;
        }
        if p.has("sorts") {
            require(self.f >= 3, "E_FRAGMENT")?;
            require(!p["sorts"].o()?.is_empty(), "E_FORMAT")?;
            for (k, v) in p["sorts"].o()? {
                ident(k, true)?;
                ty(v, self.f, false)?;
            }
        }
        if p.has("subst") {
            for (k, v) in p["subst"].o()? {
                ident(k, true)?;
                if v.o().is_ok() {
                    require(self.f >= 1, "E_FRAGMENT")?;
                    v.keys("params body", "")?;
                    let ps = v["params"].a()?;
                    require(!ps.is_empty(), "E_FORMAT")?;
                    for t in ps {
                        ty(t, self.f, false)?;
                    }
                    self.a.parse(&v["body"], self.f, true)?;
                } else {
                    self.a.parse(v, self.f, true)?;
                }
            }
        }
        Ok(())
    }
    fn infer(&mut self, p: &J, d: &[Ty], h: &Hyp) -> R<(Id, Axioms)> {
        let r = p["rule"].s()?;
        let mut deps = Axioms::new();
        macro_rules! sub {
            ($k:expr) => {{
                let (x, ns) = self.infer(&p[$k], d, h)?;
                deps.extend(ns);
                x
            }};
        }
        let x = match r {
            "hyp" => {
                let &(v, depth) = h.get(p["name"].s()?).ok_or("E_HYP_UNKNOWN")?;
                self.a.shift(v, (d.len() - depth) as isize, 0)?
            }
            "and_i" => {
                let a = sub!("left");
                let b = sub!("right");
                self.a.bin("and", a, b)?
            }
            "and_e1" | "and_e2" => {
                let v = sub!("of");
                let (a, b) = self.split_bin(v, "and")?;
                if r == "and_e1" { a } else { b }
            }
            "or_i1" => {
                let a = sub!("of");
                let b = self.prop(&p["right"], d)?;
                self.a.bin("or", a, b)?
            }
            "or_i2" => {
                let a = self.prop(&p["left"], d)?;
                let b = sub!("of");
                self.a.bin("or", a, b)?
            }
            "imp_i" => {
                let v = self.prop(&p["hyp"], d)?;
                let mut hs = h.clone();
                let n = p["name"].s()?;
                require(!hs.contains_key(n), "E_HYP_NOT_FRESH")?;
                hs.insert(n.into(), (v, d.len()));
                let (b, ns) = self.infer(&p["body"], d, &hs)?;
                deps.extend(ns);
                self.a.bin("imp", v, b)?
            }
            "imp_e" => {
                let v = sub!("fn");
                let (a, b) = self.split_bin(v, "imp")?;
                let c = sub!("arg");
                require(a == c, "E_RULE_MISMATCH")?;
                b
            }
            "false_e" => {
                let v = sub!("of");
                require(matches!(self.a.nodes[v], Node::False), "E_RULE_MISMATCH")?;
                self.prop(&p["goal"], d)?
            }
            "or_e" => {
                let v = sub!("of");
                let (a, b) = self.split_bin(v, "or")?;
                let mut results = vec![];
                for (k, n, t) in [("left", "left_name", a), ("right", "right_name", b)] {
                    let mut hs = h.clone();
                    let n = p[n].s()?;
                    require(!hs.contains_key(n), "E_HYP_NOT_FRESH")?;
                    hs.insert(n.into(), (t, d.len()));
                    let (x, ns) = self.infer(&p[k], d, &hs)?;
                    deps.extend(ns);
                    results.push(x);
                }
                require(results[0] == results[1], "E_RULE_MISMATCH")?;
                results[0]
            }
            "all_i" => {
                let t = self.read_ty(&p["sort"])?;
                let mut ds = d.to_vec();
                ds.push(t.clone());
                let (b, ns) = self.infer(&p["body"], &ds, h)?;
                deps.extend(ns);
                self.a.bind("forall", t, b)?
            }
            "all_e" => {
                let v = sub!("of");
                let (t, b) = self.split_bind(v, "forall")?;
                let (u, s) = self.term(&p["term"], d)?;
                require(s == t, "E_TYPE")?;
                self.a.inst(b, &[u])?
            }
            "ex_i" => {
                let (u, t) = self.term(&p["witness"], d)?;
                let mut ds = d.to_vec();
                ds.push(t.clone());
                let b = self.prop(&p["prop"], &ds)?;
                let a = sub!("of");
                let expected = self.a.inst(b, &[u])?;
                require(a == expected, "E_RULE_MISMATCH")?;
                self.a.bind("exists", t, b)?
            }
            "ex_e" => {
                let v = sub!("of");
                let (t, b) = self.split_bind(v, "exists")?;
                let mut ds = d.to_vec();
                ds.push(t);
                let mut hs = h.clone();
                let n = p["name"].s()?;
                require(!hs.contains_key(n), "E_HYP_NOT_FRESH")?;
                hs.insert(n.into(), (b, ds.len()));
                let (c, ns) = self.infer(&p["body"], &ds, &hs)?;
                deps.extend(ns);
                self.a.shift(c, -1, 0)?
            }
            "eq_refl" => {
                let (v, _) = self.term(&p["term"], d)?;
                self.a.bin("eq", v, v)?
            }
            "eq_e" => {
                let v = sub!("eq");
                let (a, b) = self.split_bin(v, "eq")?;
                let t = self.type_of(a, d, &mut Signature::new())?;
                let mut ds = d.to_vec();
                ds.push(t);
                let m = self.prop(&p["motive"], &ds)?;
                let c = sub!("of");
                let expected = self.a.inst(m, &[a])?;
                require(c == expected, "E_RULE_MISMATCH")?;
                self.a.inst(m, &[b])?
            }
            "ax" | "thm" => {
                let v = self
                    .env
                    .get(p["name"].s()?)
                    .cloned()
                    .ok_or("E_UNKNOWN_DECL")?;
                require(
                    v.kind == if r == "ax" { "axiom" } else { "theorem" },
                    "E_UNKNOWN_DECL",
                )?;
                require(v.raw["hash"].s()? == p["hash"].s()?, "E_HASH_MISMATCH")?;
                let mut m = BTreeMap::new();
                if p.has("sorts") {
                    for (k, t) in p["sorts"].o()? {
                        m.insert(k.clone(), self.read_ty(t)?);
                    }
                }
                require(
                    m.keys().cloned().collect::<BTreeSet<_>>()
                        == v.params.iter().cloned().collect(),
                    "E_TYPE",
                )?;
                let stmt = self.a.types(v.statement.unwrap(), &m)?;
                let mut sig = Signature::new();
                self.type_of(stmt, &[], &mut sig)?;
                let mut subst = BTreeMap::new();
                for (k, value) in p["subst"].o()? {
                    let expected = sig.get(k).ok_or("E_SUBST_DOMAIN")?;
                    let (ts, b) = if value.o().is_ok() {
                        let ts = value["params"]
                            .a()?
                            .iter()
                            .map(|x| self.read_ty(x))
                            .collect::<R<Vec<_>>>()?;
                        let mut ds = d.to_vec();
                        ds.extend(ts.clone());
                        (ts, self.prop(&value["body"], &ds)?)
                    } else {
                        (vec![], self.prop(value, d)?)
                    };
                    require(&ts == expected, "E_TYPE")?;
                    subst.insert(k.clone(), (ts.len(), b));
                }
                deps.extend(v.deps);
                self.a.schemas(stmt, &subst, 0)?
            }
            "def" | "spec" => {
                let v = self.reference(p, if r == "def" { "definition" } else { "spec" })?;
                let ts = if p.has("types") {
                    p["types"]
                        .a()?
                        .iter()
                        .map(|t| self.read_ty(t))
                        .collect::<R<Vec<_>>>()?
                } else {
                    vec![]
                };
                require(ts.len() == v.params.len(), "E_TYPE")?;
                let m = v.params.iter().cloned().zip(ts).collect();
                deps.extend(v.deps);
                self.a.types(v.statement.unwrap(), &m)?
            }
            "typedef_pred" | "typedef_inj" | "typedef_lift" => {
                let v = self.reference(p, "typedef")?;
                deps.extend(ext());
                self.typedef_law(&v.raw, r, p)?
            }
            "ind_inj" | "ind_distinct" | "ind_induct" | "ind_rec" => {
                let v = self.reference(p, "inductive")?;
                deps.extend(ext());
                if r == "ind_rec" {
                    deps.insert(CHOICE.into());
                    self.need(&deps)?;
                }
                self.ind_law(&v.raw, r, p)?
            }
            "nat_rec" => {
                self.nat_const()?;
                deps.extend(ext());
                deps.insert(CHOICE.into());
                deps.extend(
                    ["arith.succ_ne_zero", "arith.succ_inj", "arith.induction"]
                        .iter()
                        .map(|s| s.to_string()),
                );
                self.nat_law(p)?
            }
            _ => return Err("E_FORMAT".into()),
        };
        Ok((x, deps))
    }
    fn reference(&self, p: &J, kind: &str) -> R<Decl> {
        let v = self
            .env
            .get(p["name"].s()?)
            .cloned()
            .ok_or("E_UNKNOWN_DECL")?;
        require(v.kind == kind, "E_UNKNOWN_DECL")?;
        require(v.raw["hash"].s()? == p["hash"].s()?, "E_HASH_MISMATCH")?;
        Ok(v)
    }
}

impl Checker {
    fn wrap(&mut self, tag: &str, ts: &[Ty], mut b: Id) -> R<Id> {
        for t in ts.iter().rev() {
            b = self.a.bind(tag, t.clone(), b)?;
        }
        Ok(b)
    }
    fn vars(&mut self, n: usize, offset: usize) -> R<Vec<Id>> {
        (0..n).map(|i| self.a.var(offset + n - 1 - i)).collect()
    }
    fn constant(&mut self, name: &str, ts: Vec<Ty>, args: Vec<Id>, result: &Ty) -> R<Id> {
        self.a.add(Node::Const(
            if !ts.is_empty() {
                "papp"
            } else if *result == Ty::name("prop") {
                "pred"
            } else {
                "app"
            }
            .into(),
            name.into(),
            ts,
            args,
        ))
    }
    fn curry(ts: &[Ty], mut result: Ty) -> Ty {
        for t in ts.iter().rev() {
            result = Ty::fun(t.clone(), result);
        }
        result
    }
    fn eta(&mut self, name: &str, ts: &[Ty], result: &Ty, first: Option<Id>) -> R<Id> {
        let mut args = vec![];
        if let Some(v) = first {
            args.push(self.a.shift(v, ts.len() as isize, 0)?);
        }
        args.extend(self.vars(ts.len(), 0)?);
        let b = self.constant(name, vec![], args, result)?;
        self.wrap("lam", ts, b)
    }
    fn signature(&self, j: &J, full: bool) -> R<(Vec<Ty>, Ty)> {
        let a = j["args"]
            .a()?
            .iter()
            .map(|x| ty(x, self.f, !full))
            .collect::<R<Vec<_>>>()?;
        let r = ty(&j["result"], self.f, !full)?;
        for t in &a {
            self.valid_ty(t)?;
        }
        if r != Ty::name("prop") {
            self.valid_ty(&r)?;
        }
        Ok((a, r))
    }
    fn extension_ty(&self, t: &Ty) -> bool {
        match t {
            Ty::Name(n) => self.ss.get(n).is_some_and(|s| s.extension),
            Ty::Fun(a, b) => self.extension_ty(a) || self.extension_ty(b),
            Ty::Data(n, ts) => {
                self.ss.get(n).is_some_and(|s| s.extension)
                    || ts.iter().any(|t| self.extension_ty(t))
            }
        }
    }
    fn extension(&self, x: Id) -> bool {
        let own = match &self.a.nodes[x] {
            Node::Bind(_, t, _) => self.extension_ty(t),
            Node::Const(_, n, ts, _) => {
                self.cs.get(n).is_some_and(|c| c.extension)
                    || ts.iter().any(|t| self.extension_ty(t))
            }
            _ => false,
        };
        own || self.a.children(x).iter().any(|&c| self.extension(c))
    }
    fn contains(&self, x: Id, name: &str) -> bool {
        matches!(&self.a.nodes[x],Node::Const(_,n,_,_) if n==name)
            || self.a.children(x).iter().any(|&c| self.contains(c, name))
    }
    fn first_order(&self, x: Id) -> bool {
        let ok = match &self.a.nodes[x] {
            Node::Bind(_, t, _) => matches!(t,Ty::Name(n) if n.contains('.')),
            Node::Call(..) => false,
            Node::Const(s, _, _, _) => s != "papp",
            _ => true,
        };
        ok && !matches!(&self.a.nodes[x],Node::Bind(s,_,_)if s=="lam")
            && self.a.children(x).iter().all(|&c| self.first_order(c))
    }
    fn definition(
        &mut self,
        j: &J,
        args: &[Ty],
        result: &Ty,
        ps: &[String],
        stmt: Id,
    ) -> R<Axioms> {
        let n = j["name"].s()?;
        require(self.a.schema_free(stmt), "E_DEFINITION")?;
        require(self.f >= 7 || result != &Ty::name("prop"), "E_DEFINITION")?;
        let mut body = stmt;
        let mut explicit = true;
        for t in args {
            if let Node::Bind(s, u, b) = &self.a.nodes[body] {
                if s == "forall" && u == t {
                    body = *b;
                } else {
                    explicit = false;
                    break;
                }
            } else {
                explicit = false;
                break;
            }
        }
        if explicit
            && let Node::Bin(s, l, r) = self.a.nodes[body].clone()
            && s == "eq"
        {
            let vs = self.vars(args.len(), 0)?;
            let ts = ps.iter().map(|p| Ty::name(p)).collect();
            let lhs = self.constant(n, ts, vs, result)?;
            if l == lhs && !self.contains(r, n) {
                require(self.f >= 7 || self.first_order(stmt), "E_DEFINITION")?;
                return Ok(Axioms::new());
            }
        }
        require(
            ps.is_empty()
                && args.last() == Some(&Ty::name(NAT))
                && result != &Ty::name("prop")
                && args
                    .iter()
                    .chain([result])
                    .all(|t| matches!(t,Ty::Name(n)if n.contains('.')))
                && self.first_order(stmt),
            "E_DEFINITION",
        )?;
        require(
            !args.iter().chain([result]).any(|t| self.extension_ty(t)) && !self.extension(stmt),
            "E_DEFINITION",
        )?;
        let (a, b) = self.split_bin(stmt, "and").map_err(|_| "E_DEFINITION")?;
        let k = args.len() - 1;
        let strip = |mut v: Id, ts: &[Ty], arena: &Arena| -> R<Id> {
            for t in ts {
                match &arena.nodes[v] {
                    Node::Bind(s, u, b) if s == "forall" && u == t => v = *b,
                    _ => return Err("E_DEFINITION".into()),
                }
            }
            Ok(v)
        };
        let a = strip(a, &args[..k], &self.a)?;
        let b = strip(b, args, &self.a)?;
        let (al, ar) = self.split_bin(a, "eq").map_err(|_| "E_DEFINITION")?;
        let (bl, br) = self.split_bin(b, "eq").map_err(|_| "E_DEFINITION")?;
        let z = self.constant("arith.zero", vec![], vec![], &Ty::name(NAT))?;
        let v = self.a.var(0)?;
        let succ = self.constant("arith.succ", vec![], vec![v], &Ty::name(NAT))?;
        let mut aa = self.vars(k, 0)?;
        aa.push(z);
        let expected = self.constant(n, vec![], aa, result)?;
        require(al == expected && !self.contains(ar, n), "E_DEFINITION")?;
        let mut ba = self.vars(k, 1)?;
        ba.push(succ);
        let expected = self.constant(n, vec![], ba, result)?;
        require(bl == expected, "E_DEFINITION")?;
        let vs = self.vars(args.len(), 0)?;
        let call = self.constant(n, vec![], vs, result)?;
        fn calls(a: &mut Arena, x: Id, n: &str, call: Id, depth: usize) -> R<()> {
            if let Node::Const(_, name, _, _) = &a.nodes[x]
                && name == n
            {
                let e = a.shift(call, depth as isize, 0)?;
                require(x == e, "E_DEFINITION")?;
            }
            let extra = usize::from(matches!(a.nodes[x], Node::Bind(..)));
            for v in a.children(x) {
                calls(a, v, n, call, depth + extra)?;
            }
            Ok(())
        }
        calls(&mut self.a, br, n, call, 0)?;
        let ns = arith();
        self.need(&ns)?;
        for (name, as_, r) in [
            ("arith.zero", vec![], Ty::name(NAT)),
            ("arith.succ", vec![Ty::name(NAT)], Ty::name(NAT)),
        ] {
            require(
                self.env.get(name).is_some_and(|d| d.kind == "const"),
                "E_DEFINITION",
            )?;
            let c = self.cs.get(name).ok_or("E_DEFINITION")?;
            require(
                c.args == as_ && c.result == r && c.params.is_empty(),
                "E_DEFINITION",
            )?;
        }
        Ok(ns)
    }
    fn over(&self, j: &J) -> R<(Vec<Ty>, Ty, Ty)> {
        let t = self.read_ty(j)?;
        let (mut args, mut r) = (vec![], t.clone());
        while let Ty::Fun(a, b) = r {
            require(matches!(&*a,Ty::Name(n)if n.contains('.')), "E_DEFINITION")?;
            args.push(*a);
            r = *b;
        }
        require(
            matches!(&r,Ty::Name(n)if n=="prop"||n.contains('.')),
            "E_DEFINITION",
        )?;
        Ok((args, r, t))
    }
    fn before(&self, t: &Ty, order: usize) -> R<()> {
        match t {
            Ty::Name(n) if n == "prop" => Ok(()),
            Ty::Name(n) => {
                require(n.contains('.'), "E_DEFINITION")?;
                let s = self.ss.get(n).ok_or("E_UNKNOWN_DECL")?;
                require(s.params.is_empty(), "E_TYPE")?;
                require(s.order <= order, "E_DEFINITION")
            }
            Ty::Fun(a, b) => {
                self.before(a, order)?;
                self.before(b, order)
            }
            Ty::Data(n, ts) => {
                let s = self.ss.get(n).ok_or("E_UNKNOWN_DECL")?;
                require(s.kind == "inductive", "E_UNKNOWN_DECL")?;
                require(ts.len() == s.params.len(), "E_TYPE")?;
                require(s.order <= order, "E_DEFINITION")?;
                for t in ts {
                    self.before(t, order)?;
                }
                Ok(())
            }
        }
    }
    fn typedef_law(&mut self, j: &J, rule: &str, p: &J) -> R<Id> {
        let n = j["name"].s()?;
        let t = Ty::name(n);
        let (args, res, over) = self.over(&j["over"])?;
        let pred = self.a.parse(&j["pred"], self.f, false)?;
        let rep = format!("{n}.rep");
        match rule {
            "typedef_pred" => {
                let v = self.a.var(0)?;
                let r = self.eta(&rep, &args, &res, Some(v))?;
                let b = self.a.apply(pred, &[r])?;
                self.a.bind("forall", t, b)
            }
            "typedef_inj" => {
                let v = self.a.var(1)?;
                let u = self.a.var(0)?;
                let a = self.eta(&rep, &args, &res, Some(v))?;
                let b = self.eta(&rep, &args, &res, Some(u))?;
                let eq = self.a.bin("eq", a, b)?;
                let out = self.a.bin("eq", v, u)?;
                let out = self.a.bin("imp", eq, out)?;
                self.wrap("forall", &[t.clone(), t], out)
            }
            _ => {
                let ts = p["args"]
                    .a()?
                    .iter()
                    .map(|x| self.read_ty(x))
                    .collect::<R<Vec<_>>>()?;
                let order = self.ss[n].order;
                for u in &ts {
                    self.before(u, order)?;
                }
                let k = ts.len();
                let vs = self.vars(k, 0)?;
                let f = self.a.var(k)?;
                let fx = self.a.apply(f, &vs)?;
                let condition = self.a.apply(pred, &[fx])?;
                let condition = self.wrap("forall", &ts, condition)?;
                let vs = self.vars(k, 0)?;
                let g = self.a.var(k)?;
                let gx = self.a.apply(g, &vs)?;
                let rg = self.eta(&rep, &args, &res, Some(gx))?;
                let f = self.a.var(k + 1)?;
                let fx = self.a.apply(f, &vs)?;
                let eq = self.a.bin("eq", rg, fx)?;
                let eq = self.wrap("forall", &ts, eq)?;
                let ex = self.a.bind("exists", Self::curry(&ts, t), eq)?;
                let out = self.a.bin("imp", condition, ex)?;
                self.a.bind("forall", Self::curry(&ts, over), out)
            }
        }
    }
    fn data_type(n: &str, types: &[Ty]) -> Ty {
        if types.is_empty() {
            Ty::name(n)
        } else {
            Ty::Data(n.into(), types.to_vec())
        }
    }
    fn branches(&self, j: &J, ts: &[Ty]) -> R<Vec<Branch>> {
        let ps = params(j, "params", self.f, true)?;
        let m = ps.into_iter().zip(ts.iter().cloned()).collect();
        let generic = Self::data_type(
            j["name"].s()?,
            &params(j, "params", self.f, true)?
                .iter()
                .map(|s| Ty::name(s))
                .collect::<Vec<_>>(),
        );
        j["constructors"]
            .a()?
            .iter()
            .map(|c| {
                let raw = c["args"]
                    .a()?
                    .iter()
                    .map(|x| ty(x, self.f, false))
                    .collect::<R<Vec<_>>>()?;
                let recursive = raw
                    .iter()
                    .enumerate()
                    .filter(|(_, t)| **t == generic)
                    .map(|(i, _)| i)
                    .collect();
                let args = raw.iter().map(|t| t.subst(&m)).collect::<R<_>>()?;
                Ok((c["name"].s()?.into(), args, recursive))
            })
            .collect()
    }
    fn ind_law(&mut self, j: &J, rule: &str, p: &J) -> R<Id> {
        let ts = p["types"]
            .a()?
            .iter()
            .map(|x| self.read_ty(x))
            .collect::<R<Vec<_>>>()?;
        let count = j["params"].a()?.len();
        require(ts.len() == count + usize::from(rule == "ind_rec"), "E_TYPE")?;
        let types = &ts[..count];
        let n = j["name"].s()?;
        let target = Self::data_type(n, types);
        let branches = self.branches(j, types)?;
        if rule == "ind_inj" || rule == "ind_distinct" {
            let (i, k) = if rule == "ind_inj" {
                let i = p["ctor"].n()?;
                (i, i)
            } else {
                (p["ctors"][0].n()?, p["ctors"][1].n()?)
            };
            require(i < branches.len() && k < branches.len(), "E_FORMAT")?;
            let (c, as_, _) = &branches[i];
            let (e, bs, _) = &branches[k];
            require(rule != "ind_inj" || !as_.is_empty(), "E_FORMAT")?;
            let av = self.vars(as_.len(), bs.len())?;
            let bv = self.vars(bs.len(), 0)?;
            let a = self.constant(c, types.to_vec(), av.clone(), &target)?;
            let b = self.constant(e, types.to_vec(), bv.clone(), &target)?;
            let eq = self.a.bin("eq", a, b)?;
            let out = if rule == "ind_distinct" {
                self.a.add(Node::False)?
            } else {
                let mut es = vec![];
                for (&a, &b) in av.iter().zip(&bv) {
                    es.push(self.a.bin("eq", a, b)?);
                }
                let mut b = es[0];
                for &e in &es[1..] {
                    b = self.a.bin("and", b, e)?;
                }
                b
            };
            let b = self.a.bin("imp", eq, out)?;
            let mut all = as_.clone();
            all.extend(bs.clone());
            return self.wrap("forall", &all, b);
        }
        if rule == "ind_induct" {
            let pty = Ty::fun(target.clone(), Ty::name("prop"));
            let v = self.a.var(0)?;
            let pvar = self.a.var(1)?;
            let mut body = self.a.apply(pvar, &[v])?;
            body = self.a.bind("forall", target.clone(), body)?;
            for (c, args, rec) in branches.iter().rev() {
                let vs = self.vars(args.len(), 0)?;
                let ctor = self.constant(c, types.to_vec(), vs.clone(), &target)?;
                let pv = self.a.var(args.len())?;
                let mut h = self.a.apply(pv, &[ctor])?;
                for &i in rec.iter().rev() {
                    let premise = self.a.apply(pv, &[vs[i]])?;
                    h = self.a.bin("imp", premise, h)?;
                }
                h = self.wrap("forall", args, h)?;
                body = self.a.bin("imp", h, body)?;
            }
            return self.a.bind("forall", pty, body);
        }
        let gamma = ts[count].clone();
        let mut ftypes = vec![];
        for (_, args, rec) in &branches {
            let mut inputs = args.clone();
            inputs.extend(vec![gamma.clone(); rec.len()]);
            ftypes.push(Self::curry(&inputs, gamma.clone()));
        }
        let i = p["ctor"].n()?;
        require(i < branches.len(), "E_FORMAT")?;
        let (c, args, rec) = &branches[i];
        let vs = self.vars(args.len(), 0)?;
        let fs = self.vars(branches.len(), args.len())?;
        let ctor = self.constant(c, types.to_vec(), vs.clone(), &target)?;
        let recname = format!("{n}.rec");
        let mut left_args = fs.clone();
        left_args.push(ctor);
        let lhs = self.constant(&recname, ts.clone(), left_args, &gamma)?;
        let mut rhs_args = vs.clone();
        for &k in rec {
            let mut xs = fs.clone();
            xs.push(vs[k]);
            rhs_args.push(self.constant(&recname, ts.clone(), xs, &gamma)?);
        }
        let rhs = self.a.apply(fs[i], &rhs_args)?;
        let eq = self.a.bin("eq", lhs, rhs)?;
        let mut all = ftypes;
        all.extend(args.clone());
        self.wrap("forall", &all, eq)
    }
    fn nat_law(&mut self, p: &J) -> R<Id> {
        let ts = p["types"]
            .a()?
            .iter()
            .map(|x| self.read_ty(x))
            .collect::<R<Vec<_>>>()?;
        require(ts.len() == 1, "E_TYPE")?;
        let ctor = p["ctor"].n()?;
        require(ctor < 2, "E_FORMAT")?;
        let g = ts[0].clone();
        let step = Ty::fun(Ty::name(NAT), Ty::fun(g.clone(), g.clone()));
        let extra = ctor;
        let z = self.a.var(1 + extra)?;
        let s = self.a.var(extra)?;
        let zero = self.constant("arith.zero", vec![], vec![], &Ty::name(NAT))?;
        let (u, rhs) = if ctor == 0 {
            (zero, z)
        } else {
            let n = self.a.var(0)?;
            let succ = self.constant("arith.succ", vec![], vec![n], &Ty::name(NAT))?;
            let rec = self.constant("arith.Nat.rec", ts.clone(), vec![z, s, n], &g)?;
            let rhs = self.a.apply(s, &[n, rec])?;
            (succ, rhs)
        };
        let lhs = self.constant("arith.Nat.rec", ts, vec![z, s, u], &g)?;
        let eq = self.a.bin("eq", lhs, rhs)?;
        let mut all = vec![g, step];
        if ctor == 1 {
            all.push(Ty::name(NAT));
        }
        self.wrap("forall", &all, eq)
    }
}

impl Checker {
    fn shape(&mut self, j: &J) -> R<()> {
        j.o()?;
        require(j.has("kind") && j.has("name") && j.has("hash"), "E_FORMAT")?;
        let k = j["kind"].s()?;
        let (keys, opt, min) = match k {
            "sort" => ("", "", 1),
            "const" => ("args result", "", 1),
            "axiom" => ("statement", "sort_params", 0),
            "theorem" => ("statement proof axioms", "sort_params", 0),
            "definition" => ("args result statement", "type_params", 4),
            "typedef" => ("over pred", "", 6),
            "spec" => ("args result exists exists_hash", "", 6),
            "inductive" => ("params constructors", "", 7),
            _ => return Err("E_FORMAT".into()),
        };
        require(self.f >= min, "E_FRAGMENT")?;
        j.keys(&format!("kind name hash {keys}"), opt)?;
        ident(j["name"].s()?, false)?;
        hash_text(&j["hash"])?;
        if j.has("sort_params") {
            require(self.f >= 3, "E_FRAGMENT")?;
            params(j, "sort_params", self.f, false)?;
        }
        if j.has("type_params") {
            require(self.f >= 7, "E_FRAGMENT")?;
            params(j, "type_params", self.f, false)?;
        }
        if j.has("args") {
            let full = self.f >= 7 && k == "definition";
            for t in j["args"].a()? {
                let t = ty(t, self.f, !full)?;
                require(
                    full || matches!(t,Ty::Name(ref n)if n.contains('.')),
                    "E_NAME",
                )?;
            }
            let result = ty(&j["result"], self.f, !full)?;
            require(
                full || matches!(result,Ty::Name(ref n)if n=="prop"||n.contains('.')),
                "E_NAME",
            )?;
        }
        if j.has("statement") {
            self.a.parse(&j["statement"], self.f, true)?;
        }
        if j.has("proof") {
            self.proof_shape(&j["proof"])?;
        }
        if j.has("axioms") {
            let mut prev = "";
            for x in j["axioms"].a()? {
                let n = x.s()?;
                ident(n, false)?;
                require(n > prev, "E_FORMAT")?;
                prev = n;
            }
        }
        if k == "typedef" {
            ty(&j["over"], self.f, false)?;
            self.a.parse(&j["pred"], self.f, false)?;
        }
        if k == "spec" {
            ident(j["exists"].s()?, false)?;
            hash_text(&j["exists_hash"])?;
        }
        if k == "inductive" {
            params(j, "params", self.f, true)?;
            for c in j["constructors"].a()? {
                c.keys("name args", "")?;
                ident(c["name"].s()?, false)?;
                for t in c["args"].a()? {
                    ty(t, self.f, false)?;
                }
            }
        }
        Ok(())
    }
    fn declare(&mut self, j: &J, order: usize) -> R<Decl> {
        require(
            hash(j, &["hash", "axioms"]) == j["hash"].s()?,
            "E_HASH_MISMATCH",
        )?;
        let k = j["kind"].s()?;
        let name = j["name"].s()?;
        self.local = params(
            j,
            if k == "definition" {
                "type_params"
            } else {
                "sort_params"
            },
            self.f,
            false,
        )?;
        let mut decl = Decl {
            raw: j.clone(),
            kind: k.into(),
            statement: None,
            params: self.local.clone(),
            deps: Axioms::new(),
        };
        match k {
            "sort" => {
                self.ss.insert(
                    name.into(),
                    Sort {
                        kind: k.into(),
                        params: vec![],
                        order,
                        extension: false,
                    },
                );
            }
            "const" | "definition" | "spec" => {
                let (args, result) = self.signature(j, self.f >= 7 && k == "definition")?;
                if k == "const" {
                    require(
                        !args.iter().chain([&result]).any(|t| {
                            self.extension_ty(t) || {
                                let mut ns = vec![];
                                t.names(&mut ns);
                                ns.iter()
                                    .any(|n| self.ss.get(n).is_some_and(|s| s.kind == "inductive"))
                            }
                        }),
                        "E_DEFINITION",
                    )?;
                }
                let mut c = Const {
                    args: args.clone(),
                    result: result.clone(),
                    params: decl.params.clone(),
                    extension: false,
                };
                if k == "definition" {
                    self.cs.insert(name.into(), c.clone());
                    let checked: R<(Id, Axioms)> = (|| {
                        let x = self.prop(&j["statement"], &[])?;
                        let deps = self.definition(j, &args, &result, &decl.params, x)?;
                        Ok((x, deps))
                    })();
                    self.cs.remove(name);
                    let (x, ns) = checked?;
                    c.extension = args.iter().chain([&result]).any(|t| self.extension_ty(t))
                        || self.extension(x);
                    decl.statement = Some(x);
                    decl.deps = ns;
                } else if k == "spec" {
                    let e = self
                        .env
                        .get(j["exists"].s()?)
                        .cloned()
                        .ok_or("E_UNKNOWN_DECL")?;
                    require(e.kind == "theorem", "E_UNKNOWN_DECL")?;
                    require(
                        e.raw["hash"].s()? == j["exists_hash"].s()?,
                        "E_HASH_MISMATCH",
                    )?;
                    require(e.params.is_empty(), "E_DEFINITION")?;
                    let (t, b) = self
                        .split_bind(e.statement.unwrap(), "exists")
                        .map_err(|_| "E_DEFINITION")?;
                    require(
                        t == Self::curry(&args, result.clone()) && self.a.schema_free(b),
                        "E_DEFINITION",
                    )?;
                    let eta = self.eta(name, &args, &result, None)?;
                    decl.statement = Some(self.a.inst(b, &[eta])?);
                    decl.deps = e.deps;
                    c.extension = true;
                }
                self.cs.insert(name.into(), c);
            }
            "axiom" | "theorem" => {
                let x = self.prop(&j["statement"], &[])?;
                decl.statement = Some(x);
                if k == "axiom" {
                    decl.deps.insert(name.into());
                } else {
                    let (v, ns) = self.infer(&j["proof"], &[], &Hyp::new())?;
                    require(v == x, "E_CONCLUSION_MISMATCH")?;
                    let recorded = j["axioms"]
                        .a()?
                        .iter()
                        .map(|s| Ok(s.s()?.to_string()))
                        .collect::<R<Vec<_>>>()?;
                    require(
                        recorded == ns.iter().cloned().collect::<Vec<_>>(),
                        "E_AXIOMS_MISMATCH",
                    )?;
                    decl.deps = ns;
                }
            }
            "typedef" => {
                self.need(&ext())?;
                let (args, result, over) = self.over(&j["over"])?;
                let pred = self.a.parse(&j["pred"], self.f, false)?;
                require(self.a.schema_free(pred), "E_DEFINITION")?;
                require(
                    self.type_of(pred, &[], &mut Signature::new())?
                        == Ty::fun(over, Ty::name("prop")),
                    "E_TYPE",
                )?;
                self.ss.insert(
                    name.into(),
                    Sort {
                        kind: k.into(),
                        params: vec![],
                        order,
                        extension: true,
                    },
                );
                let mut inputs = vec![Ty::name(name)];
                inputs.extend(args);
                self.cs.insert(
                    format!("{name}.rep"),
                    Const {
                        args: inputs,
                        result,
                        params: vec![],
                        extension: true,
                    },
                );
            }
            "inductive" => {
                let mut ns = arith();
                ns.extend(ext());
                self.need(&ns)?;
                let ps = params(j, "params", self.f, true)?;
                self.local = ps.clone();
                decl.params = ps.clone();
                let target =
                    Self::data_type(name, &ps.iter().map(|s| Ty::name(s)).collect::<Vec<_>>());
                let mut branches = vec![];
                let mut extension = false;
                for c in j["constructors"].a()? {
                    let args = c["args"]
                        .a()?
                        .iter()
                        .map(|x| ty(x, self.f, false))
                        .collect::<R<Vec<_>>>()?;
                    let mut rec = vec![];
                    for (i, t) in args.iter().enumerate() {
                        if *t == target {
                            rec.push(i);
                        } else {
                            let mut names = vec![];
                            t.names(&mut names);
                            require(!names.iter().any(|n| n == name), "E_DEFINITION")?;
                            self.valid_ty(t)?;
                            extension |= self.extension_ty(t);
                        }
                    }
                    branches.push((c["name"].s()?.to_string(), args, rec));
                }
                self.ss.insert(
                    name.into(),
                    Sort {
                        kind: k.into(),
                        params: ps.clone(),
                        order,
                        extension,
                    },
                );
                let mut gamma = "Result".to_string();
                while ps.contains(&gamma) {
                    gamma.push('_');
                }
                let g = Ty::name(&gamma);
                let mut ftypes = vec![];
                for (c, args, rec) in &branches {
                    self.cs.insert(
                        c.clone(),
                        Const {
                            args: args.clone(),
                            result: target.clone(),
                            params: ps.clone(),
                            extension,
                        },
                    );
                    let mut inputs = args.clone();
                    inputs.extend(vec![g.clone(); rec.len()]);
                    ftypes.push(Self::curry(&inputs, g.clone()));
                }
                ftypes.push(target);
                let mut recparams = ps;
                recparams.push(gamma);
                self.cs.insert(
                    format!("{name}.rec"),
                    Const {
                        args: ftypes,
                        result: g,
                        params: recparams,
                        extension,
                    },
                );
            }
            _ => unreachable!(),
        }
        Ok(decl)
    }
}
fn run(data: &[u8], allowed: &BTreeMap<String, String>) -> R<Value> {
    let b = load(data)?;
    b.keys("format format_version spec_version fragment kernel_version theory declarations bundle_hash","")?;
    require(b["format"].s()? == "axwp", "E_VERSION")?;
    let f = match b["fragment"].s()? {
        "L0" => 0,
        "L1" => 1,
        "L2" => 2,
        "L2S" => 3,
        "L2D" => 4,
        "L4" => 5,
        "L4T" => 6,
        "L5" => 7,
        _ => return Err("E_VERSION".into()),
    };
    b["spec_version"].s()?;
    b["kernel_version"].s()?;
    let name = b["theory"].s()?;
    ident(&format!("{name}.x"), false)?;
    hash_text(&b["bundle_hash"])?;
    require(
        hash(&b, &["bundle_hash"]) == b["bundle_hash"].s()?,
        "E_HASH_MISMATCH",
    )?;
    let ds = b["declarations"].a()?;
    require(ds.len() <= 100_000, "E_LIMIT")?;
    let mut c = Checker::new(f);
    for d in ds {
        c.a.begin();
        c.shape(d)?;
    }
    let mut names = BTreeSet::new();
    if f == 7 {
        names.insert("arith.Nat.rec".to_string());
    }
    for d in ds {
        let n = d["name"].s()?;
        let mut introduced = vec![n.to_string()];
        match d["kind"].s()? {
            "typedef" => introduced.push(format!("{n}.rep")),
            "inductive" => {
                introduced.push(format!("{n}.rec"));
                for ctor in d["constructors"].a()? {
                    introduced.push(ctor["name"].s()?.into());
                }
            }
            _ => {}
        }
        for n in introduced {
            require(names.insert(n), "E_DUPLICATE_DECL")?;
        }
    }
    for d in ds {
        if d["kind"].s()? == "axiom" {
            let n = d["name"].s()?;
            let actual = hash(d, &["hash", "axioms"]);
            require(allowed.get(n) == Some(&actual), "E_AXIOM_NOT_ALLOWED")?;
        }
    }
    if ds
        .iter()
        .any(|d| matches!(d["kind"].s(), Ok("typedef" | "inductive")))
    {
        let p = policy(true);
        for d in ds {
            if d["kind"].s()? == "axiom" && d.has("sort_params") {
                let h = d["hash"].s()?;
                require(
                    h == p["hol.funext"] || (f == 7 && h == p[CHOICE]),
                    "E_DEFINITION",
                )?;
            }
        }
    }
    let mut results = vec![];
    let mut ok = true;
    for (i, d) in ds.iter().enumerate() {
        c.a.begin();
        let n = d["name"].s()?;
        match c.declare(d, i) {
            Ok(v) => {
                let status = if v.kind == "theorem" {
                    "VERIFIED"
                } else {
                    "ACCEPTED"
                };
                let reported = if status == "VERIFIED" {
                    v.deps.clone()
                } else {
                    Axioms::new()
                };
                results
                    .push(json!({"name":n,"status":status,"axioms":reported,"error":Value::Null}));
                c.env.insert(n.into(), v);
            }
            Err(code) => {
                ok = false;
                results
                    .push(json!({"name":n,"status":"REJECTED","axioms":[],"error":{"code":code}}));
            }
        }
    }
    Ok(json!({"bundle_ok":true,"ok":ok,"bundle_error":Value::Null,"results":results}))
}
pub fn check(data: &[u8], allowed: &BTreeMap<String, String>) -> Value {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(data, allowed))) {
        Ok(Ok(v)) => v,
        Ok(Err(code)) => {
            json!({"bundle_ok":false,"ok":false,"bundle_error":{"code":code},"results":[]})
        }
        Err(_) => {
            json!({"bundle_ok":false,"ok":false,"bundle_error":{"code":"E_INTERNAL"},"results":[]})
        }
    }
}
