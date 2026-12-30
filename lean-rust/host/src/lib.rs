//! Linux transport for Lean. No repository state or decisions live here.
use std::ffi::{c_void, CString};
use std::os::unix::ffi::OsStringExt;
use std::sync::OnceLock;

unsafe extern "C" {
    fn tig_reply(error: u32, value: u32, bytes: *const u8, len: usize) -> *mut c_void;
}

// A failed write still reports the length of the successfully written prefix.
type Reply = Result<(u32, Vec<u8>), (i32, u32)>;

fn errno() -> i32 {
    std::io::Error::last_os_error()
        .raw_os_error()
        .unwrap_or(libc::EIO)
}

fn read_all(fd: i32) -> Reply {
    let mut data = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        // SAFETY: the entire buffer is writable during this synchronous call.
        let n = unsafe { libc::read(fd, buf.as_mut_ptr().cast(), buf.len()) };
        if n == 0 {
            return Ok((0, data));
        }
        if n < 0 {
            let code = errno();
            if code != libc::EINTR {
                return Err((code, 0));
            }
        } else {
            data.extend_from_slice(&buf[..n as usize]);
        }
    }
}

fn write_all(fd: i32, data: &[u8]) -> Reply {
    let mut done = 0;
    while done < data.len() {
        let rest = &data[done..];
        // SAFETY: rest describes exactly the readable suffix of the input.
        let n = unsafe { libc::write(fd, rest.as_ptr().cast(), rest.len()) };
        if n <= 0 {
            let code = if n == 0 { libc::EIO } else { errno() };
            if code != libc::EINTR {
                return Err((code, done.min(u32::MAX as usize) as u32));
            }
        } else {
            done += n as usize;
        }
    }
    Ok((done.min(u32::MAX as usize) as u32, Vec::new()))
}

/// # Safety
/// The caller owns descriptors supplied to close, and must not concurrently
/// access them through Rust's I/O types. File names live through the syscall.
unsafe fn request(op: u32, raw: u32, data: &[u8]) -> Reply {
    if op == 11 {
        // args_os materializes the entire process argument list. Take one
        // snapshot, then serve each raw word once to Lean, including argv[0].
        static ARGV: OnceLock<Vec<Vec<u8>>> = OnceLock::new();
        return ARGV
            .get_or_init(|| std::env::args_os().map(OsStringExt::into_vec).collect())
            .get(raw as usize)
            .map(|s| (0, s.clone()))
            .ok_or((libc::ENOENT, 0));
    }
    let fd = if op == 3 && raw == u32::MAX {
        libc::AT_FDCWD
    } else {
        raw as i32
    };
    let flags = libc::O_CLOEXEC | libc::O_NOCTTY;
    // Keep any allocation alive until after errno is captured.
    let name;
    // SAFETY: names are NUL-terminated, openat is given a mode on creation,
    // and only the caller's explicitly surrendered descriptor is closed.
    let result = unsafe {
        match op {
            0 => return read_all(fd),
            1 => return write_all(fd, data),
            4 => libc::flock(fd, libc::LOCK_EX),
            8 => libc::fsync(fd),
            9 => libc::close(fd),
            _ => {
                name = CString::new(data).map_err(|_| (libc::EINVAL, 0))?;
                let path = name.as_ptr();
                match op {
                    2 => libc::mkdirat(libc::AT_FDCWD, path, 0o700),
                    3 => libc::openat(fd, path, flags | libc::O_DIRECTORY),
                    5 => libc::openat(fd, path, flags | libc::O_RDONLY | libc::O_NOFOLLOW),
                    6 => libc::unlinkat(fd, path, 0),
                    7 => libc::openat(
                        fd,
                        path,
                        flags | libc::O_NOFOLLOW | libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL,
                        0o600 as libc::mode_t,
                    ),
                    10 => libc::renameat(fd, c"pending".as_ptr(), fd, path),
                    _ => return Err((libc::EINVAL, 0)),
                }
            }
        }
    };
    if result < 0 {
        Err((errno(), 0))
    } else {
        Ok((result as u32, Vec::new()))
    }
}

/// # Safety
/// The input must be readable for len bytes until return, or null when empty.
/// The caller controls descriptor lifetimes, including ownership for close.
/// tig_reply must copy the returned bytes synchronously and never unwind.
#[no_mangle]
pub unsafe extern "C" fn tig_linux(op: u32, fd: u32, input: *const u8, len: usize) -> *mut c_void {
    // SAFETY: the ABI guarantees the slice lifetime and descriptor ownership.
    let result = if len == 0 {
        unsafe { request(op, fd, &[]) }
    } else if input.is_null() || len > isize::MAX as usize {
        Err((libc::EINVAL, 0))
    } else {
        unsafe { request(op, fd, std::slice::from_raw_parts(input, len)) }
    };
    let (error, value, bytes) = match result {
        Ok((value, bytes)) => (0, value, bytes),
        Err((code, count)) => (code as u32, count, Vec::new()),
    };
    // SAFETY: bytes stays live until the callback has copied its contents.
    unsafe { tig_reply(error, value, bytes.as_ptr(), bytes.len()) }
}
