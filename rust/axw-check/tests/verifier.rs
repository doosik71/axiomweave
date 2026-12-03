use axw_check::{
    check::{check, policy},
    json::{J, hash},
};
use serde_json::{Value, json};

fn j(v: &Value) -> J {
    // Public transport parser additionally requires bundle metadata, so build J here.
    use axw_check::json::V;
    use std::rc::Rc;
    J(Rc::new(match v {
        Value::String(s) => V::S(s.clone()),
        Value::Number(n) => V::N(n.to_string()),
        Value::Array(a) => V::A(a.iter().map(j).collect()),
        Value::Object(o) => V::O(o.iter().map(|(k, v)| (k.clone(), j(v))).collect()),
        _ => panic!("test JSON"),
    }))
}
fn bundle() -> Value {
    let mut d = json!({"kind":"theorem","name":"test.logic.id","statement":["imp",["atom","P"],["atom","P"]],"proof":{"rule":"imp_i","name":"h","hyp":["atom","P"],"body":{"rule":"hyp","name":"h"}},"axioms":[]});
    d["hash"] = hash(&j(&d), &["hash", "axioms"]).into();
    let mut b = json!({"format":"axwp","format_version":1,"spec_version":"0.1","fragment":"L0","kernel_version":"test","theory":"test.logic","declarations":[d]});
    b["bundle_hash"] = hash(&j(&b), &["bundle_hash"]).into();
    b
}
fn run(b: &Value) -> Value {
    check(&serde_json::to_vec(b).unwrap(), &policy(false))
}
#[test]
fn recompute_conclusion_after_hash_repair() {
    let mut b = bundle();
    assert_eq!(run(&b)["ok"], true);
    b["declarations"][0]["statement"] = json!(["false"]);
    let d = &mut b["declarations"][0];
    d["hash"] = hash(&j(d), &["hash", "axioms"]).into();
    b["bundle_hash"] = hash(&j(&b), &["bundle_hash"]).into();
    let r = run(&b);
    assert_eq!(r["bundle_ok"], true);
    assert_eq!(r["results"][0]["error"]["code"], "E_CONCLUSION_MISMATCH");
}
#[test]
fn strict_json_never_accepts_invalid_tokens() {
    for bytes in [
        b"{} {}".as_slice(),
        b"{\"a\":1,\"a\":2}",
        b"[true]",
        b"[null]",
        b"[1.0]",
        b"[-1]",
        b"[01]",
        b"[\"\\u0000\"]",
        b"[\"\\u00e9\"]",
        b"[1,]",
        b"{\"x\":1,}",
    ] {
        let r = check(bytes, &policy(false));
        assert_eq!(r["ok"], false, "{bytes:?}");
        assert_ne!(r["bundle_error"]["code"], "E_INTERNAL");
    }
}
#[test]
fn huge_variable_index_is_a_type_error_not_a_parser_error() {
    let mut b = bundle();
    b["fragment"] = json!("L4");
    b["declarations"][0]["proof"] = json!({"rule":"eq_refl","term":["var",123456789]});
    let d = &mut b["declarations"][0];
    d["hash"] = hash(&j(d), &["hash", "axioms"]).into();
    b["bundle_hash"] = hash(&j(&b), &["bundle_hash"]).into();
    let r = run(&b);
    assert_eq!(r["bundle_ok"], true);
    assert_eq!(r["results"][0]["error"]["code"], "E_TYPE");
}
#[test]
fn v2_and_gzip_preserve_verdict() {
    let b = bundle();
    let mut shared = b.clone();
    shared["format_version"] = json!(2);
    shared["shared"] = json!([["atom", "P"]]);
    shared["declarations"][0]["proof"]["hyp"] = json!({"#":0});
    assert_eq!(run(&b), run(&shared));
    use std::io::Write;
    let mut gz = flate2::write::GzEncoder::new(vec![], flate2::Compression::default());
    gz.write_all(&serde_json::to_vec(&shared).unwrap()).unwrap();
    let bytes = gz.finish().unwrap();
    assert_eq!(check(&bytes, &policy(false)), run(&b));
    let mut twice = bytes.clone();
    twice.extend(bytes);
    assert_eq!(check(&twice, &policy(false))["ok"], false);
}
#[test]
fn exponential_dag_is_rejected_without_expanding() {
    let mut b = bundle();
    b["format_version"] = json!(2);
    let mut shared = vec![json!(["false"])];
    for i in 0..60 {
        shared.push(json!(["and",{"#":i},{"#":i}]));
    }
    b["shared"] = Value::Array(shared);
    b["declarations"][0]["statement"] = json!({"#":60});
    assert_eq!(run(&b)["bundle_error"]["code"], "E_LIMIT");
}
#[test]
fn deterministic_raw_byte_fuzz_does_not_panic() {
    let base = serde_json::to_vec(&bundle()).unwrap();
    let mut rng = 1503u64;
    for _ in 0..2000 {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
        let mut data = base.clone();
        let i = (rng as usize) % data.len();
        data[i] = (rng >> 32) as u8;
        let r = check(&data, &policy(false));
        assert_ne!(r["bundle_error"]["code"], "E_INTERNAL");
    }
}
