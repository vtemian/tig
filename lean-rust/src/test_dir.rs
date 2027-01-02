use std::{fs, io, os::unix::fs::DirBuilderExt, path::PathBuf};

// Store::open with create=true requires a path that does not exist yet.
// Reserve a private parent atomically, even after an interrupted test run.
pub(crate) struct TestDir(PathBuf);

impl TestDir {
    pub(crate) fn new() -> Self {
        for attempt in 0u64.. {
            let name = format!("tig-test-{}-{attempt}", std::process::id());
            let parent = std::env::temp_dir().join(name);
            match fs::DirBuilder::new().mode(0o700).create(&parent) {
                Ok(()) => return Self(parent),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("cannot reserve a test directory: {e}"),
            }
        }
        unreachable!()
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
fn skips_existing_parent_and_cleans_only_its_own_files() {
    let first = TestDir::new();
    fs::write(first.repo(), b"keep").unwrap();
    let second = TestDir::new();
    assert_ne!(first.repo(), second.repo());
    let path = second.repo();
    fs::create_dir(&path).unwrap();
    drop(second);
    assert!(!path.exists());
    assert_eq!(fs::read(first.repo()).unwrap(), b"keep");
}
