use std::{env, fs, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rerun-if-changed=Kernel.lean");
    println!("cargo:rerun-if-changed=lean-toolchain");
    let output = Command::new("lean")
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
    let dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(dir.join("kernel.rs"), output.stdout).unwrap();
}
