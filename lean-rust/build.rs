use std::{env, fs, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rerun-if-changed=Core.lean");
    println!("cargo:rerun-if-changed=Kernel.lean");
    println!("cargo:rerun-if-changed=lean-toolchain");
    println!("cargo:rerun-if-env-changed=PATH");
    let version = include_str!("lean-toolchain")
        .trim()
        .strip_prefix("leanprover/lean4:v")
        .expect("expected a Lean release in lean-toolchain");
    let compiler = Command::new("lean")
        .arg("--version")
        .output()
        .expect("install Lean from lean-toolchain");
    let banner = String::from_utf8_lossy(&compiler.stdout);
    assert!(
        compiler.status.success() && banner.starts_with(&format!("Lean (version {version},")),
        "expected Lean {version} from lean-toolchain, got {banner:?}"
    );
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
