//! Unbuffered DVIZ stdout with a progress deadline for Unix pipes and sockets.
use std::fs::File;
use std::io::{self, Write};
use std::os::fd::{AsFd, BorrowedFd};
use std::time::Instant;

use rustix::event::{PollFd, PollFlags, poll};
use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
use rustix::io::{Errno, retry_on_intr};

// Keep the restoration guard on the command thread. The writer may be
// detached on timeout. A parent can still hold the same open file description.
pub(super) struct Nonblocking<'a> {
    fd: BorrowedFd<'a>,
    restore: Option<OFlags>,
}

impl<'a> Nonblocking<'a> {
    pub(super) fn new(fd: &'a impl AsFd) -> io::Result<Self> {
        let fd = fd.as_fd();
        let flags = fcntl_getfl(fd)?;
        let restore = if flags.contains(OFlags::NONBLOCK) {
            None
        } else {
            fcntl_setfl(fd, flags | OFlags::NONBLOCK)?;
            Some(flags)
        };
        Ok(Self { fd, restore })
    }
}

impl Drop for Nonblocking<'_> {
    fn drop(&mut self) {
        if let Some(flags) = self.restore {
            let _ = retry_on_intr(|| fcntl_setfl(self.fd, flags));
        }
    }
}

pub(super) struct Stdout(File);

impl Stdout {
    pub(super) fn new() -> io::Result<Self> {
        // Bypass the global line buffer so a partial frame is never flushed on exit.
        Ok(Self(File::from(io::stdout().as_fd().try_clone_to_owned()?)))
    }
}

impl Write for Stdout {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        // write_all calls us again after each partial write. Only actual
        // progress restarts the timer, never a signal or a spurious wake.
        let deadline = Instant::now() + super::viz::LIVE_TIMEOUT;
        loop {
            match self.0.write(bytes) {
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                    ) => {}
                result => return result,
            }
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return Err(io::ErrorKind::TimedOut.into());
            }
            let timeout = left.try_into().expect("five seconds fits a timespec");
            let mut fds = [PollFd::new(&self.0, PollFlags::OUT)];
            match poll(&mut fds, Some(&timeout)) {
                Ok(0) => return Err(io::ErrorKind::TimedOut.into()),
                Ok(_) | Err(Errno::INTR) => {}
                Err(e) => return Err(e.into()),
            }
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
