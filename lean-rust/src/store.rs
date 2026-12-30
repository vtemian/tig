//! Linux directory operations. The owned directory file holds LOCK_EX from
//! before replay until publication finishes or the command is abandoned.
use crate::codec::{address, id, reference, Check, Snapshot};
use crate::journal::Journal;
use crate::kernel::{reserve, Install};
use std::collections::BTreeMap;
use std::ffi::{CStr, CString};
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd, RawFd};

fn open(dir: RawFd, name: &CStr, flags: i32) -> io::Result<File> {
    let flags = flags | libc::O_CLOEXEC | libc::O_NOCTTY;
    // SAFETY: name is terminated. On success take sole ownership of the new fd.
    let fd = unsafe { libc::openat(dir, name.as_ptr(), flags, 0o600 as libc::mode_t) };
    if fd < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(unsafe { File::from_raw_fd(fd) })
}

fn close(file: File) -> Check<()> {
    // SAFETY: transfer ownership once. Never retry close on Linux.
    if unsafe { libc::close(file.into_raw_fd()) } == 0 {
        Ok(())
    } else {
        Err("close failed")
    }
}

fn lock(path: &str, create: bool) -> Check<File> {
    if path.len() >= 4096 {
        return Err("invalid repository path");
    }
    let path = CString::new(path).map_err(|_| "invalid repository path")?;
    // SAFETY: path is a live NUL-terminated string.
    if create && unsafe { libc::mkdirat(libc::AT_FDCWD, path.as_ptr(), 0o700) } != 0 {
        return Err("cannot create new repository");
    }
    let dir = open(libc::AT_FDCWD, &path, libc::O_DIRECTORY).map_err(|err| {
        if err.raw_os_error() == Some(libc::ENOTDIR) {
            "expected a Tig 1 directory"
        } else {
            "cannot open repository"
        }
    })?;
    // SAFETY: dir stays live throughout flock.
    if unsafe { libc::flock(dir.as_raw_fd(), libc::LOCK_EX) } != 0 {
        return Err("cannot acquire repository lock");
    }
    if create {
        let msg = "parent directory sync failed";
        let parent = open(dir.as_raw_fd(), c"..", libc::O_DIRECTORY).map_err(|_| msg)?;
        parent
            .sync_all()
            .map_err(|_| msg)
            .and(close(parent).map_err(|_| msg))?;
    }
    Ok(dir)
}

fn read(dir: &File, name: &CStr, error: &'static str) -> Check<Option<Vec<u8>>> {
    let mut f = match open(dir.as_raw_fd(), name, libc::O_NOFOLLOW) {
        Ok(f) => f,
        Err(e) if e.raw_os_error() == Some(libc::ENOENT) => return Ok(None),
        Err(_) => return Err(error),
    };
    let mut bytes = Vec::new();
    let result = f.read_to_end(&mut bytes);
    let closed = close(f);
    result.map_err(|_| error)?;
    closed.map_err(|_| error)?;
    Ok(Some(bytes))
}

fn replace(dir: &File, name: &CStr, bytes: &[u8]) -> Check<()> {
    let fd = dir.as_raw_fd();
    let tmp = c"pending";
    // SAFETY: both names and the descriptor stay valid for both *at calls.
    if unsafe { libc::unlinkat(fd, tmp.as_ptr(), 0) } != 0
        && io::Error::last_os_error().raw_os_error() != Some(libc::ENOENT)
    {
        return Err("staging cleanup failed");
    }
    let flags = libc::O_WRONLY | libc::O_NOFOLLOW | libc::O_CREAT | libc::O_EXCL;
    let mut f = open(fd, tmp, flags).map_err(|_| "cannot stage file")?;
    let result = f
        .write_all(bytes)
        .map_err(|_| "short write")
        .and_then(|_| f.sync_all().map_err(|_| "file sync failed"));
    result.and(close(f))?;
    if unsafe { libc::renameat(fd, tmp.as_ptr(), fd, name.as_ptr()) } != 0 {
        return Err("atomic rename failed");
    }
    Ok(())
}

pub struct Store {
    dir: File,
    pending: BTreeMap<String, Vec<u8>>,
    pub(crate) journal: Journal,
}

impl Store {
    pub fn open(path: &str, create: bool) -> Check<Self> {
        let mut s = Self {
            dir: lock(path, create)?,
            pending: BTreeMap::new(),
            journal: Journal::default(),
        };
        if !create {
            let bytes = read(&s.dir, c"journal", "missing journal")?.ok_or("missing journal")?;
            s.journal = Journal::replay(bytes, |key| s.snapshot(key))?;
        }
        Ok(s)
    }

    pub fn history(&self) -> &Journal {
        &self.journal
    }

    fn probe(&self, key: &str) -> Check<Option<Vec<u8>>> {
        if !id(key) {
            return Err("invalid object ID");
        }
        if let Some(data) = self.pending.get(key) {
            return Ok(Some(data.clone()));
        }
        read(&self.dir, &CString::new(key).unwrap(), "missing object")
    }

    pub(crate) fn fetch(&self, key: &str) -> Check<Vec<u8>> {
        self.probe(key)?.ok_or("missing object")
    }

    pub(crate) fn verified(key: &str, bytes: &[u8]) -> Check<()> {
        if address(bytes) != key {
            return Err("object digest mismatch");
        }
        Ok(())
    }

    pub(crate) fn read(&self, key: &str) -> Check<Vec<u8>> {
        let bytes = self.fetch(key)?;
        Self::verified(key, &bytes)?;
        Ok(bytes)
    }

    pub(crate) fn snapshot(&self, key: &str) -> Check<Snapshot> {
        Snapshot::decode(&self.read(key)?)
    }

    pub(crate) fn stage(&mut self, data: Vec<u8>) -> Check<String> {
        let key = address(&data);
        let prior = self.probe(&key)?;
        if let Some(bytes) = &prior {
            Self::verified(&key, bytes)?;
        }
        match reserve(prior.is_some(), prior.as_ref() == Some(&data)) {
            Install::Insert => {
                self.pending.insert(key.clone(), data);
            }
            Install::Reject => return Err("object collision"),
            Install::Reuse => {}
        }
        Ok(key)
    }

    pub fn init(mut self) -> Check<String> {
        let root = self.stage(Snapshot::default().encode())?;
        self.branch("main", &root)
    }

    pub fn branch(self, name: &str, key: &str) -> Check<String> {
        if !reference(name) {
            return Err("invalid ref");
        }
        self.publish(name, "", key, None)
    }

    // Consume this locked view even on uncertain commit. Never acknowledge
    // until the rename and both directory barriers have succeeded.
    pub(crate) fn publish(
        self,
        name: &str,
        expected: &str,
        key: &str,
        required: Option<&str>,
    ) -> Check<String> {
        let target = self.snapshot(key)?;
        let bytes = self
            .journal
            .append(name, expected, key, &target, required)?;
        for (id, object) in self.pending {
            replace(&self.dir, &CString::new(id).unwrap(), &object)?;
        }
        self.dir
            .sync_all()
            .map_err(|_| "object directory sync failed")?;
        replace(&self.dir, c"journal", &bytes)?;
        self.dir
            .sync_all()
            .map_err(|_| "uncertain commit, inspect history")?;
        Ok(key.into())
    }
}

#[test]
fn branch_shares_objects_and_rejection_leaves_journal_untouched() {
    use std::fs;
    let repo = std::env::temp_dir().join(format!("tig-store-{}", std::process::id()));
    let path = repo.to_str().unwrap();
    let id = Store::open(path, true).unwrap().init().unwrap();
    let open = || Store::open(path, false).unwrap();
    open().branch("worker", &id).unwrap();
    assert_eq!(fs::read_dir(&repo).unwrap().count(), 2);
    let journal = || fs::read(repo.join("journal")).unwrap();
    let before = journal();
    assert_eq!(open().branch("worker", &id), Err("conflict"));
    assert_eq!(journal(), before);
    fs::write(repo.join(id), b"broken").unwrap();
    assert_eq!(
        Store::open(path, false).err(),
        Some("object digest mismatch")
    );
    fs::remove_dir_all(repo).unwrap();
}
