use std::{
    fs, io,
    os::unix::fs::DirBuilderExt,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

// Store::open with create=true requires a path that does not exist yet.
// Reserve a private parent atomically, even after an interrupted test run.
pub(crate) struct TestDir(PathBuf);

impl TestDir {
    pub(crate) fn new() -> Self {
        // A parallel test must not reclaim a path while its previous owner
        // is checking cleanup. mkdir still handles stale paths from other runs.
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let attempt = NEXT.fetch_add(1, Ordering::Relaxed);
            let name = format!("tig-test-{}-{attempt}", std::process::id());
            let parent = std::env::temp_dir().join(name);
            match fs::DirBuilder::new().mode(0o700).create(&parent) {
                Ok(()) => return Self(parent),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("cannot reserve a test directory: {e}"),
            }
        }
    }

    pub(crate) fn repo(&self) -> PathBuf {
        self.0.join("repo")
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn cleans_only_its_own_files_and_does_not_recycle_paths() {
    let first = TestDir::new();
    fs::write(first.repo(), b"keep").unwrap();
    let second = TestDir::new();
    assert_ne!(first.repo(), second.repo());
    let path = second.repo();
    fs::create_dir(&path).unwrap();
    drop(second);
    let third = TestDir::new();
    assert_ne!(third.repo(), path);
    assert!(!path.exists());
    assert_eq!(fs::read(first.repo()).unwrap(), b"keep");
}
