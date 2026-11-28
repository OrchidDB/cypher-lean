use std::{env, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rerun-if-changed=native/bridge.c");
    println!("cargo:rerun-if-changed=.lake/build/lib/libCypherLean.a");
    println!("cargo:rerun-if-env-changed=LEAN");
    let lean = env::var("LEAN").unwrap_or_else(|_| "lean".into());
    let prefix = Command::new(lean)
        .arg("--print-prefix")
        .output()
        .expect("install the pinned Lean toolchain");
    assert!(prefix.status.success());
    let root = PathBuf::from(String::from_utf8(prefix.stdout).unwrap().trim());
    let dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let obj = dir.join("bridge.o");
    assert!(
        Command::new("cc")
            .arg("-c")
            .arg("native/bridge.c")
            .arg("-I")
            .arg(root.join("include"))
            .arg("-o")
            .arg(&obj)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new("ar")
            .arg("rcs")
            .arg(dir.join("libbridge.a"))
            .arg(obj)
            .status()
            .unwrap()
            .success()
    );
    let lib = root.join("lib/lean");
    println!("cargo:rustc-link-search=native={}", dir.display());
    println!(
        "cargo:rustc-link-search=native={}/.lake/build/lib",
        env!("CARGO_MANIFEST_DIR")
    );
    println!("cargo:rustc-link-search=native={}", lib.display());
    println!("cargo:rustc-link-lib=static=bridge");
    println!("cargo:rustc-link-lib=static=CypherLean");
    println!("cargo:rustc-link-lib=dylib=leanshared");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", lib.display());
}
