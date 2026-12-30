use std::{env, fs, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rerun-if-changed=Core.lean");
    println!("cargo:rerun-if-changed=Kernel.lean");
    println!("cargo:rerun-if-changed=lean-toolchain");
    let dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let status = Command::new("lean")
        .args(["-DwarningAsError=true", "Core.lean", "-o"])
        .arg(dir.join("Core.olean"))
        .status()
        .expect("install Lean from lean-toolchain");
    assert!(status.success(), "Lean rejected the decision kernel");
    let output = Command::new("lean")
        .env("LEAN_PATH", &dir)
        .args(["-DwarningAsError=true", "--run", "Kernel.lean"])
        .output()
        .expect("install Lean from lean-toolchain");
    if !output.status.success() {
        panic!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    fs::write(dir.join("kernel.rs"), output.stdout).unwrap();
}
