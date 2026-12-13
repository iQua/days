//! Unbuffered DVIZ stdout with a progress deadline for Unix pipes.
use std::fs::File;
use std::io::{self, Write};
use std::os::fd::AsFd;
use std::os::unix::fs::FileTypeExt;
use std::time::Instant;

use rustix::event::{PollFd, PollFlags, poll};
use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
use rustix::io::{Errno, retry_on_intr};

pub(super) struct Stdout {
    file: File,
    restore: Option<OFlags>,
}

impl Stdout {
    pub(super) fn new() -> io::Result<Self> {
        // Bypass the global line buffer so no partial frame is flushed on exit.
        let file = File::from(io::stdout().as_fd().try_clone_to_owned()?);
        let mut restore = None;
        if file.metadata()?.file_type().is_fifo() {
            let flags = fcntl_getfl(&file)?;
            if !flags.contains(OFlags::NONBLOCK) {
                fcntl_setfl(&file, flags | OFlags::NONBLOCK)?;
                restore = Some(flags);
            }
        }
        Ok(Self { file, restore })
    }
}

impl Drop for Stdout {
    fn drop(&mut self) {
        // Duplicates, including a parent's copy, share file status flags.
        if let Some(flags) = self.restore {
            let _ = retry_on_intr(|| fcntl_setfl(&self.file, flags));
        }
    }
}

impl Write for Stdout {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        // write_all calls us again after each partial write. Only actual
        // progress restarts the timer, never a signal or a spurious wake.
        let deadline = Instant::now() + super::IO_TIMEOUT;
        loop {
            match self.file.write(bytes) {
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
            let mut fds = [PollFd::new(&self.file, PollFlags::OUT)];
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
