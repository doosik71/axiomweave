use std::{collections::BTreeMap, io::Read};
fn main() {
    // Bound recursive decoding and substitution on a dedicated stack on Windows too.
    let code = std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap_or(1);
    std::process::exit(code);
}
fn run() -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut file = None;
    let mut ext = false;
    let mut empty = false;
    let mut extra = BTreeMap::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--policy" => {
                i += 1;
                match args.get(i).map(String::as_str) {
                    Some("extensional") => ext = true,
                    Some("standard") => ext = false,
                    _ => return usage(),
                }
            }
            "--allow" => {
                i += 1;
                let Some((n, h)) = args.get(i).and_then(|s| s.split_once('=')) else {
                    return usage();
                };
                extra.insert(n.to_string(), h.to_string());
            }
            "--no-standard" => empty = true,
            "--help" | "-h" => {
                usage();
                return 0;
            }
            s => {
                if file.is_some() {
                    return usage();
                }
                file = Some(s.to_string());
            }
        }
        i += 1;
    }
    let Some(file) = file else { return usage() };
    let mut data = vec![];
    let read = if file == "-" {
        std::io::stdin()
            .take(64 * 1024 * 1024 + 1)
            .read_to_end(&mut data)
    } else {
        match std::fs::File::open(file) {
            Ok(f) => f.take(64 * 1024 * 1024 + 1).read_to_end(&mut data),
            Err(e) => {
                eprintln!("{e}");
                return 2;
            }
        }
    };
    if let Err(e) = read {
        eprintln!("{e}");
        return 2;
    }
    let mut allowed = if empty {
        BTreeMap::new()
    } else {
        axw_check::check::policy(ext)
    };
    allowed.extend(extra);
    let r = axw_check::check::check(&data, &allowed);
    println!("{r}");
    if r["ok"] == true { 0 } else { 1 }
}
fn usage() -> i32 {
    eprintln!(
        "Usage: axw-check FILE|- [--policy standard|extensional] [--no-standard] [--allow NAME=HASH]..."
    );
    2
}
