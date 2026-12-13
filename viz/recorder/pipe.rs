//! Bound Unix pipe and socket writes, including partial END handoffs.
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

pub(super) struct Output<'a, W>(pub &'a mut W, pub Option<Instant>);

impl<W: Write + AsFd> Write for Output<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        // Tentative batches have a progress timeout. Every part of END,
        // including a WebSocket header, shares the one absolute deadline.
        let deadline = self
            .1
            .unwrap_or_else(|| Instant::now() + super::viz::LIVE_TIMEOUT);
        loop {
            if Instant::now() >= deadline {
                return Err(io::ErrorKind::TimedOut.into());
            }
            match self.0.write(bytes) {
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                    ) => {}
                result => return result,
            }
            let left = super::viz::remaining(deadline).map_err(|_| io::ErrorKind::TimedOut)?;
            let timeout = left.try_into().expect("five seconds fits a timespec");
            let mut fds = [PollFd::new(&*self.0, PollFlags::OUT)];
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

#[test]
fn expired_end_cannot_use_newly_available_output_space() {
    use std::io::Read;
    let (mut reader, mut writer) = io::pipe().unwrap();
    let deadline = Instant::now();
    let err = Output(&mut writer, Some(deadline))
        .write_all(b"END")
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::TimedOut);
    drop(writer);
    assert_eq!(reader.read(&mut [0]).unwrap(), 0);
}
