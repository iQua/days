#![cfg(feature = "viz")]

use std::process::{Command, Output};

const PULSE: &str = "viz/recorder/pulse.toml";

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_days-viz"))
        .args(args)
        .output()
        .unwrap()
}

// Compare every byte, apart from the fresh run ID and tentative bit.
fn check_pulse(mut bytes: Vec<u8>, tentative: bool) {
    let mut rest = bytes.as_mut_slice();
    let mut flags = vec![];
    let run_id = rest[16..24].to_vec();
    while !rest.is_empty() {
        let n = u32::from_le_bytes(rest[8..12].try_into().unwrap()) as usize;
        assert_eq!(rest[16..24], run_id);
        rest[16..24].copy_from_slice(&2u64.to_le_bytes());
        flags.push(rest[7]);
        rest[7] = 0;
        rest = &mut rest[n..];
    }
    let mut expected = vec![u8::from(tentative); 6];
    expected.push(0);
    assert_eq!(flags, expected);
    assert_eq!(bytes, include_bytes!("../viz/golden/pulse.bin"));
}

fn live_pulse(exact: bool, check: impl Fn(Vec<u8>, bool)) {
    let mut args = vec![
        "record",
        "--live",
        PULSE,
        "--workers",
        "2",
        "--exclusive-horizon-ns",
        "2500",
        "--tap-headroom-bytes",
        "1048576",
    ];
    if exact {
        args.push("--exact");
    }
    let raw = run(&args);
    assert!(
        raw.status.success(),
        "{}",
        String::from_utf8_lossy(&raw.stderr)
    );
    check(raw.stdout, true);
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("winner.dvz");
    args.extend(["--tap-pages", "8", "--out", out.to_str().unwrap()]);
    let file = run(&args);
    assert!(
        file.status.success(),
        "{}",
        String::from_utf8_lossy(&file.stderr)
    );
    check(std::fs::read(&out).unwrap(), false);
}

/// The values of `--backend` are the engine names of `days`; `scalar` and `cpu` stay accepted.
#[test]
fn the_record_line_names_the_engines_serial_and_multicore() {
    for (value, endpoint, windows) in [
        ("serial", "Serial", "serial"),
        ("scalar", "Serial", "serial"),
        ("multicore", "Multicore", "multicore"),
        ("cpu", "Multicore", "multicore"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("pulse.dvz");
        let result = run(&[
            "record",
            "--backend",
            value,
            "--exclusive-horizon-ns",
            "2500",
            "--out",
            out.to_str().unwrap(),
            PULSE,
        ]);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let status = String::from_utf8_lossy(&result.stdout);
        assert!(
            status.contains(&format!(" endpoint={endpoint} windows={windows} ")),
            "{status}"
        );
    }
    let refused = run(&["record", "--live", "--backend", "serial", PULSE]);
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(!refused.status.success());
    assert!(stderr.contains("multicore or Metal"), "{stderr}");
}

#[test]
fn live_stdout_is_tentative_and_file_contains_only_the_confirmed_winner() {
    live_pulse(true, check_pulse);
}

#[test]
fn default_live_windows_preserve_pulse_bytes_digest_and_summary() {
    fn check(mut stream: &[u8], tentative: bool) {
        // Independent DVIZ2 seed for the six ungrouped links of pulse.bin.
        let mut hash = 0x78e9_0d1d_e02c_3226_u64;
        let golden = include_bytes!("../viz/golden/pulse.bin");
        let mut completed = [0u128; 6];
        let mut next = 0;
        let mut seq = 0;
        loop {
            let n = u32::from_le_bytes(stream[8..12].try_into().unwrap()) as usize;
            let (frame, rest) = stream.split_at(n);
            stream = rest;
            assert_eq!(&frame[..6], b"DVIZ\x02\0");
            assert_eq!(frame[7], u8::from(tentative && frame[6] != 5));
            assert_eq!(u64::from_le_bytes(frame[24..32].try_into().unwrap()), seq);
            seq += 1;
            match frame[6] {
                1 if seq == 1 => assert_eq!(&frame[32..], &golden[32..648]),
                7 => {
                    assert_eq!(n, 120 + 48 * 6);
                    let first = u64::from_le_bytes(frame[32..40].try_into().unwrap());
                    assert_eq!(first, next);
                    next = u64::from_le_bytes(frame[40..48].try_into().unwrap());
                    assert!(first < next && next <= 5);
                    if first == 0 {
                        assert_eq!(next, 1);
                        assert_eq!(&frame[136..152], &1000u128.to_le_bytes());
                        assert_eq!(&frame[152..160], &1u64.to_le_bytes());
                        assert_eq!(frame[160], 1);
                    }
                    let mut feed = |bytes: &[u8]| {
                        for &b in bytes {
                            hash = (hash ^ u64::from(b)).wrapping_mul(0x100000001b3);
                        }
                    };
                    feed(&frame[32..112]);
                    for (sum, row) in completed.iter_mut().zip(frame[120..].as_chunks::<48>().0) {
                        *sum += u128::from_le_bytes(row[..16].try_into().unwrap());
                        assert_eq!(&row[42..], &[0; 6]);
                        feed(&row[..42]);
                    }
                    assert_eq!(&frame[112..120], &hash.to_le_bytes());
                }
                5 => {
                    assert_eq!(next, 5);
                    assert_eq!(completed, [2000, 0, 0, 1000, 0, 0]);
                    let end = &golden[golden.len() - 96..];
                    assert_eq!(&frame[32..72], &end[32..72]);
                    assert_eq!(&frame[72..80], &hash.to_le_bytes());
                    assert_eq!(&frame[80..], &end[80..]);
                    assert!(stream.is_empty());
                    break;
                }
                tag => panic!("unexpected tag {tag}"),
            }
        }
    }
    live_pulse(false, |bytes, tentative| check(&bytes, tentative));
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "run the large Summary check in release mode"
)]
fn ep32_confirmation_does_not_consume_the_output_deadline() {
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("ep32-12.toml");
    let trace = dir.path().join("stdout.dvz");
    let ep32 = include_str!("../configs/workloads/inkling-inference-ep32.toml");
    std::fs::write(
        &config,
        ep32.replace("decode_steps = 2", "decode_steps = 12"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_days-viz"))
        .args(["record", "--live"])
        .arg(config)
        .args([
            "--workers",
            "2",
            "--tap-headroom-bytes",
            "16777216",
            "--exclusive-horizon-ns",
            "5000",
        ])
        .stdout(std::fs::File::create(&trace).unwrap())
        .output()
        .unwrap();

    // Scalar at this cut. Confirmation hashes all 1,784,056,974 bytes of the Summary.
    let bytes = std::fs::read(trace).unwrap();
    let end = bytes.last_chunk::<96>().unwrap();
    assert_eq!(&end[..12], b"DVIZ\x02\0\x05\0\x60\0\0\0");
    assert_eq!(&end[12..24], &bytes[12..24]);
    assert_eq!(&end[32..40], &35u64.to_le_bytes());
    assert_eq!(&end[40..56], &4_604u128.to_le_bytes());
    assert_eq!(&end[80..88], &1_784_056_974u64.to_le_bytes());
    assert_eq!(&end[88..96], &0x9020_6895_f4a3_1a01u64.to_le_bytes());
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn no_grant_or_a_short_grant_emits_no_dictionary_and_preserves_existing_file() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("old.dvz");
    std::fs::write(&out, b"existing").unwrap();
    for extra in [
        vec![],
        vec!["--tap-pages", "1000000", "--tap-headroom-bytes", "1048576"],
        vec!["--out", out.to_str().unwrap(), "--tap-headroom-bytes", "1"],
    ] {
        let mut args = vec!["record", "--live", PULSE];
        args.extend(extra);
        for exact in [false, true] {
            if exact {
                args.push("--exact");
            }
            let result = run(&args);
            assert!(!result.status.success());
            assert!(result.stdout.is_empty());
            assert!(String::from_utf8_lossy(&result.stderr).contains("tap-headroom-bytes"));
            assert_eq!(std::fs::read(&out).unwrap(), b"existing");
            assert_eq!(dir.path().read_dir().unwrap().count(), 1);
        }
    }
}

// Keep the read end open while checking the child exits independently.
fn bounded_exit(mut child: std::process::Child, seconds: u64) -> Output {
    let limit = std::time::Instant::now() + std::time::Duration::from_secs(seconds);
    while child.try_wait().unwrap().is_none() {
        if std::time::Instant::now() >= limit {
            let _ = child.kill();
            let output = child.wait_with_output().unwrap();
            panic!(
                "recorder still running after {seconds}s: {}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    child.wait_with_output().unwrap()
}

#[test]
fn live_server_rejects_an_unrepresentable_worker_layout_before_listening() {
    use std::process::Stdio;
    let child = Command::new(env!("CARGO_BIN_EXE_days-viz"))
        .args([
            "serve",
            "--live",
            "--exact",
            PULSE,
            "--port",
            "0",
            "--workers",
            &usize::MAX.to_string(),
            "--tap-headroom-bytes",
            "16777216",
        ])
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let result = bounded_exit(child, 2);
    let message = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success());
    assert!(message.contains("--workers"), "{message}");
    assert!(
        !message.contains("Serving") && !message.contains("panicked"),
        "{message}"
    );
}

#[cfg(unix)]
mod pipe {
    use super::*;
    use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
    use std::io::Read;
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;
    use std::process::{Child, Stdio};
    use std::time::Duration;

    // The 408 RFC 9438 CUBIC rounds fit in the observer ring and exceed the OS pipe capacity.
    const ARGS: &[&str] = &[
        "record",
        "--live",
        "--exact",
        "configs/viz/abilene.toml",
        "--tap-pages",
        "16",
        "--tap-headroom-bytes",
        "16777216",
    ];

    fn stalled(stdout: Stdio) -> Child {
        Command::new(env!("CARGO_BIN_EXE_days-viz"))
            .args(ARGS)
            .env("DAYS_VIZ_TIMING", "1")
            .stdout(stdout)
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    }

    fn rail() -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_days-viz"));
        cmd.args([
            "record",
            "--live",
            "--exact",
            "viz/recorder/rail.toml",
            "--workers",
            "16",
            "--tap-pages",
            "16",
            "--tap-headroom-bytes",
            "16777216",
        ])
        .env("DAYS_VIZ_TIMING", "1")
        .stderr(Stdio::piped());
        cmd
    }

    #[test]
    fn stalled_or_closed_status_pipe_cannot_revoke_a_committed_file() {
        use std::io::{ErrorKind, Write};
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("winner.dvz");
        let (reader, mut writer) = std::io::pipe().unwrap();
        let flags = fcntl_getfl(&writer).unwrap();
        fcntl_setfl(&writer, flags | OFlags::NONBLOCK).unwrap();
        for block in [&[0; 4096][..], &[0]] {
            let error = loop {
                if let Err(e) = writer.write_all(block) {
                    break e;
                }
            };
            assert_eq!(error.kind(), ErrorKind::WouldBlock);
        }
        fcntl_setfl(&writer, flags).unwrap();
        let record = || {
            std::fs::write(&out, b"previous").unwrap();
            let child = Command::new(env!("CARGO_BIN_EXE_days-viz"))
                .args([
                    "record",
                    "--live",
                    "--exact",
                    PULSE,
                    "--exclusive-horizon-ns",
                    "2500",
                    "--tap-headroom-bytes",
                    "1048576",
                    "--out",
                ])
                .arg(&out)
                .stdout(writer.try_clone().unwrap())
                .stderr(writer.try_clone().unwrap())
                .spawn()
                .unwrap();
            let result = bounded_exit(child, 9);
            check_pulse(std::fs::read(&out).unwrap(), false);
            assert!(result.status.success(), "{result:?}");
        };
        record();
        drop(reader);
        record();
    }

    #[test]
    fn unread_socket_stdout_exits_before_first_read() {
        let (mut reader, writer) = UnixStream::pair().unwrap();
        let child = rail()
            .stdout(OwnedFd::from(writer.try_clone().unwrap()))
            .spawn()
            .unwrap();
        let result = bounded_exit(child, 9);
        let message = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(1), "{message}");
        assert!(message.contains("stage=cpu_return"), "{message}");
        assert!(!fcntl_getfl(&writer).unwrap().contains(OFlags::NONBLOCK));
        drop(writer);
        let mut prefix = Vec::new();
        reader.read_to_end(&mut prefix).unwrap();
        assert!(prefix.starts_with(b"DVIZ"));
    }

    #[test]
    fn unread_merged_stderr_exits_before_first_read_without_text() {
        let (mut reader, writer) = std::io::pipe().unwrap();
        let child = rail()
            .env_remove("DAYS_VIZ_TIMING")
            .stdout(writer.try_clone().unwrap())
            .stderr(writer)
            .spawn()
            .unwrap();
        let result = bounded_exit(child, 9);
        assert_eq!(result.status.code(), Some(1));
        let mut prefix = Vec::new();
        reader.read_to_end(&mut prefix).unwrap();
        assert!(prefix.starts_with(b"DVIZ"));
        assert!(!prefix.windows(9).any(|w| w == b"days-viz:"));
    }

    #[test]
    fn slow_reader_cannot_renew_the_output_deadline() {
        let (mut reader, writer) = std::io::pipe().unwrap();
        let child = rail().stdout(writer).spawn().unwrap();
        // Make enough space for another write every half second, far too
        // little to drain the recording. Stop as soon as the recorder exits.
        let (stop, done) = std::sync::mpsc::channel::<()>();
        let drain = std::thread::spawn(move || {
            let mut reads = 0;
            let mut buf = [0; 8192];
            while done.recv_timeout(Duration::from_millis(500))
                == Err(std::sync::mpsc::RecvTimeoutError::Timeout)
            {
                if reader.read(&mut buf).unwrap() == 0 {
                    break;
                }
                reads += 1;
            }
            reads
        });
        let result = bounded_exit(child, 9);
        drop(stop);
        assert!(drain.join().unwrap() >= 2);
        let message = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(1), "{message}");
        assert!(message.contains("stage=cpu_return"), "{message}");
    }

    #[test]
    fn unread_stdout_exits_incomplete_after_cpu_return() {
        let (mut reader, writer) = std::io::pipe().unwrap();
        let nonblocking = || fcntl_getfl(&writer).unwrap().contains(OFlags::NONBLOCK);
        assert!(!nonblocking());
        let result = bounded_exit(stalled(writer.try_clone().unwrap().into()), 10);
        assert!(!nonblocking());
        drop(writer);
        let mut prefix = Vec::new();
        reader.read_to_end(&mut prefix).unwrap();
        let message = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(1), "{message}");
        assert!(message.contains("stage=cpu_return"), "{message}");
        assert!(message.contains("timed out"), "{message}");
        assert!(prefix.starts_with(b"DVIZ"));
    }

    #[test]
    fn temporary_stdout_stall_preserves_the_complete_stream() {
        fn normalize(mut bytes: Vec<u8>) -> Vec<u8> {
            let mut rest = bytes.as_mut_slice();
            let mut count = 0;
            while !rest.is_empty() {
                let n = u32::from_le_bytes(rest[8..12].try_into().unwrap()) as usize;
                assert!(n >= 32);
                rest[16..24].fill(0);
                rest = &mut rest[n..];
                count += 1;
            }
            assert_eq!(count, 410);
            bytes
        }
        let child = stalled(Stdio::piped());
        std::thread::sleep(std::time::Duration::from_millis(500));
        let resumed = child.wait_with_output().unwrap();
        let uninterrupted = run(ARGS);
        for result in [&resumed, &uninterrupted] {
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
        assert!(normalize(resumed.stdout) == normalize(uninterrupted.stdout));
    }
}

#[test]
#[cfg(all(feature = "metal", target_vendor = "apple"))]
fn live_metal_windows_record_tentative_stdout_and_committed_file() {
    // Reject invalid backend/worker combinations cleanly.
    assert!(
        !run(&["record", "--live", "--backend", "serial", PULSE])
            .status
            .success()
    );
    assert!(
        !run(&[
            "record",
            "--live",
            "--backend",
            "metal",
            "--workers",
            "2",
            PULSE
        ])
        .status
        .success()
    );

    fn verify_v2_metal(mut stream: &[u8], tentative: bool, expected_bytes: u128) {
        let mut completed = 0u128;
        let mut windows = 0usize;
        let mut ended = false;
        let mut seq = 0u64;
        while !stream.is_empty() {
            let n = u32::from_le_bytes(stream[8..12].try_into().unwrap()) as usize;
            let (frame, rest) = stream.split_at(n);
            stream = rest;
            assert_eq!(&frame[..6], b"DVIZ\x02\0");
            assert_eq!(frame[7], u8::from(tentative && frame[6] != 5));
            assert_eq!(u64::from_le_bytes(frame[24..32].try_into().unwrap()), seq);
            seq += 1;
            match frame[6] {
                1 => {
                    assert_eq!(frame[84], 3, "expected Metal backend=3 in DICT");
                    completed = 0;
                    windows = 0;
                }
                6 => {
                    assert!(tentative, "committed recording must not contain INVALIDATE");
                    assert_eq!(u32::from_le_bytes(frame[32..36].try_into().unwrap()), 1);
                }
                7 => {
                    windows += 1;
                    for row in frame[120..].as_chunks::<48>().0 {
                        completed += u128::from_le_bytes(row[..16].try_into().unwrap());
                    }
                }
                5 => {
                    ended = true;
                    assert!(stream.is_empty());
                }
                tag => panic!("unexpected DVIZ v2 tag {tag}"),
            }
        }
        assert!(ended && windows >= 1);
        assert_eq!(completed, expected_bytes);
    }

    for (fixture, cut, expected_bytes) in [
        (PULSE, Some("2500"), 3000u128),
        ("viz/recorder/rail.toml", None, {
            let img = days::scenario::compile_config("viz/recorder/rail.toml").unwrap();
            days_executor::run_scalar(&img, None)
                .unwrap()
                .summary
                .departed_bytes
        }),
        ("configs/viz/abilene.toml", None, {
            let img = days::scenario::compile_config("configs/viz/abilene.toml").unwrap();
            days_executor::run_scalar(&img, None)
                .unwrap()
                .summary
                .departed_bytes
        }),
    ] {
        let mut args = vec![
            "record",
            "--live",
            "--backend",
            "metal",
            fixture,
            "--tap-headroom-bytes",
            "16777216",
        ];
        if let Some(c) = cut {
            args.extend(["--exclusive-horizon-ns", c]);
        }
        let raw = run(&args);
        assert!(
            raw.status.success(),
            "{fixture} stdout failed: {}",
            String::from_utf8_lossy(&raw.stderr)
        );
        verify_v2_metal(&raw.stdout, true, expected_bytes);

        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("metal.dvz");
        args.extend(["--out", out.to_str().unwrap()]);
        let file = run(&args);
        assert!(
            file.status.success(),
            "{fixture} --out failed: {}",
            String::from_utf8_lossy(&file.stderr)
        );
        let status = String::from_utf8_lossy(&file.stdout);
        assert!(status.contains("windows=metal"), "{status}");
        verify_v2_metal(&std::fs::read(&out).unwrap(), false, expected_bytes);
    }
}

#[test]
#[cfg(all(unix, feature = "metal", target_vendor = "apple"))]
fn metal_capacity_retry_drops_unsent_backlog_on_both_live_modes() {
    use std::io::{BufRead, BufReader, Read};
    use std::os::fd::AsRawFd;
    use std::os::unix::net::UnixStream;
    use std::process::Stdio;

    let dir = tempfile::tempdir().unwrap();
    let pulse = std::fs::read_to_string(PULSE).unwrap();
    for exact in [false, true] {
        // With 500 ns spacing, host 0 fills its 4,096-packet queue near 4.10 ms,
        // before the 7.5 ms cutoff. In debug mode, --exact uses 250 ns spacing
        // to reach the same overflow near 1.37 ms and finish the full retry
        // within the 5 s blocked-socket bound.
        let (spacing, cut) = if exact {
            ("0.00000025", "2500000")
        } else {
            ("0.0000005", "7500000")
        };
        let cfg = dir.path().join(if exact {
            "long-exact.toml"
        } else {
            "long.toml"
        });
        std::fs::write(
            &cfg,
            pulse
                .replace("duration = 0.001", "duration = 0.010")
                .replace("size = 2000\n", "size = 10000000\n")
                .replace("0.0000001", spacing),
        )
        .unwrap();
        let (mut reader, writer) = UnixStream::pair().unwrap();
        let mut args = vec![
            "record",
            "--live",
            "--backend",
            "metal",
            "--tap-headroom-bytes",
            "16777216",
            "--exclusive-horizon-ns",
            cut,
        ];
        if exact {
            args.push("--exact");
        }
        let mut child = Command::new(env!("CARGO_BIN_EXE_days-viz"))
            .args(&args)
            .arg(&cfg)
            .env("DAYS_VIZ_TIMING", "1")
            .stdout(Stdio::from(std::os::fd::OwnedFd::from(writer)))
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stderr = BufReader::new(child.stderr.take().unwrap());
        let mut confirmed = false;
        let mut line = String::new();
        while stderr.read_line(&mut line).unwrap() > 0 {
            if line.contains("stage=output_start ") {
                confirmed = true;
                break;
            }
            line.clear();
        }
        assert!(confirmed, "missing stage=output_start for exact={exact}");
        unsafe extern "C" {
            fn ioctl(fd: std::ffi::c_int, request: std::ffi::c_ulong, ...) -> std::ffi::c_int;
        }
        const FIONREAD: std::ffi::c_ulong = 0x4004_667f;
        let mut queued: std::ffi::c_int = 0;
        let rc = unsafe { ioctl(reader.as_raw_fd(), FIONREAD, &mut queued) };
        assert_eq!(rc, 0, "FIONREAD failed");
        let queued = queued as usize;

        let mut data = Vec::new();
        reader.read_to_end(&mut data).unwrap();
        let status = child.wait().unwrap();
        assert!(status.success(), "days-viz failed for exact={exact}");

        let (mut pos, mut seq) = (0usize, 0u64);
        let mut stale_after_queued = Vec::new();
        let mut stale_bytes_after_queued = 0usize;
        let mut invalidation = None;
        let mut ended_attempt = None;
        while pos < data.len() {
            let len = u32::from_le_bytes(data[pos + 8..pos + 12].try_into().unwrap()) as usize;
            let version = u16::from_le_bytes(data[pos + 4..pos + 6].try_into().unwrap());
            let tag = data[pos + 6];
            let attempt = u32::from_le_bytes(data[pos + 12..pos + 16].try_into().unwrap());
            let sn = u64::from_le_bytes(data[pos + 24..pos + 32].try_into().unwrap());
            assert_eq!(version, if exact { 1 } else { 2 });
            assert_eq!(sn, seq);
            if matches!(tag, 2 | 3 | 4 | 7) && pos >= queued && attempt == 0 {
                stale_after_queued.push(seq);
                stale_bytes_after_queued += len;
            }
            if tag == 6 {
                assert_eq!(
                    u32::from_le_bytes(data[pos + 32..pos + 36].try_into().unwrap()),
                    1
                );
                invalidation = Some((seq, attempt));
            }
            if tag == 5 {
                ended_attempt = Some(attempt);
            }
            pos += len;
            seq += 1;
        }
        assert_eq!(ended_attempt, Some(1), "expected retry attempt 1 winner");
        assert!(
            invalidation.is_some(),
            "expected INVALIDATE(reason=1) after queued attempt 0 frames (exact={exact}, queued={queued})"
        );
        // At most one write already in progress when discard occurred may finish:
        // one WINDOW frame in v2, or at most one 64 KiB round batch in v1.
        if exact {
            assert!(
                stale_bytes_after_queued <= (64 << 10) + 4096,
                "stale attempt 0 round batches sent after Metal discard: {stale_bytes_after_queued} bytes ({} frames)",
                stale_after_queued.len()
            );
        } else {
            assert!(
                stale_after_queued.len() <= 1,
                "stale attempt 0 WINDOWs sent after Metal discard: {stale_after_queued:?}"
            );
        }
    }
}

mod live_equals_replay {
    use super::*;
    use std::fmt::Write as _;
    use std::io::{BufRead, BufReader};
    use std::process::{Child, Stdio};

    const RETRY: &str = "viz/recorder/retry.toml";

    struct ScalarOracle {
        result_bytes: u64,
        result_fnv: u64,
        departed_bytes: u128,
        rounds: u64,
        events: u128,
        messages: u128,
    }

    fn scalar_oracle(config: &str, cut: Option<u64>) -> ScalarOracle {
        struct Fnv {
            bytes: u64,
            hash: u64,
        }
        impl std::fmt::Write for Fnv {
            fn write_str(&mut self, s: &str) -> std::fmt::Result {
                self.bytes += s.len() as u64;
                for &b in s.as_bytes() {
                    self.hash = (self.hash ^ u64::from(b)).wrapping_mul(0x100000001b3);
                }
                Ok(())
            }
        }
        let image = days::scenario::compile_config(config).unwrap();
        let run = days_executor::run_scalar_rounds(&image, cut).unwrap();
        let mut fp = Fnv {
            bytes: 0,
            hash: 0xcbf29ce484222325,
        };
        write!(&mut fp, "{:#?}", run.result).unwrap();
        let events = run
            .rounds
            .iter()
            .map(|r| u128::from(r.events_processed))
            .sum();
        let messages = run
            .rounds
            .iter()
            .map(|r| u128::from(r.messages_exchanged))
            .sum();
        ScalarOracle {
            result_bytes: fp.bytes,
            result_fnv: fp.hash,
            departed_bytes: run.result.summary.departed_bytes,
            rounds: run.rounds.len() as u64,
            events,
            messages,
        }
    }

    struct ChildGuard(Child);
    impl Drop for ChildGuard {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    fn spawn_serve(args: &[&str]) -> (ChildGuard, String) {
        let mut child = Command::new(env!("CARGO_BIN_EXE_days-viz"))
            .args(args)
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stderr = BufReader::new(child.stderr.take().unwrap());
        let mut line = String::new();
        while stderr.read_line(&mut line).unwrap() > 0 {
            if let Some(url) = line.trim().strip_prefix("Serving ") {
                let url = url.to_string();
                // Drain remaining stderr on a helper thread so the server never blocks.
                std::thread::spawn(move || {
                    let mut sink = String::new();
                    let _ = stderr.read_line(&mut sink);
                });
                return (ChildGuard(child), url);
            }
            line.clear();
        }
        let status = child.wait().unwrap();
        panic!("days-viz serve exited before listening ({status}): {line}");
    }

    fn verify_with_node(
        live: &str,
        replay: &str,
        replay_ws: Option<&str>,
        expect_retry: u32,
        oracle: &ScalarOracle,
    ) -> String {
        let mut cmd = Command::new("node");
        cmd.args([
            "viz/viewer/test/live-replay.js",
            "--live",
            live,
            "--replay",
            replay,
            "--expect-retry",
            &expect_retry.to_string(),
            "--scalar-bytes",
            &oracle.result_bytes.to_string(),
            "--scalar-fnv",
            &format!("0x{:016x}", oracle.result_fnv),
            "--scalar-departed",
            &oracle.departed_bytes.to_string(),
            "--scalar-rounds",
            &oracle.rounds.to_string(),
            "--scalar-events",
            &oracle.events.to_string(),
            "--scalar-messages",
            &oracle.messages.to_string(),
        ]);
        if let Some(ws) = replay_ws {
            cmd.args(["--replay-ws", ws]);
        }
        let out = cmd
            .output()
            .expect("node must be available for decoder.js verification");
        assert!(
            out.status.success(),
            "live-replay.js failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    #[test]
    fn cpu_live_equals_replay_across_three_views() {
        let dir = tempfile::tempdir().unwrap();
        let retry_oracle = scalar_oracle(RETRY, None);

        // 1. Default DVIZ v2 sampled windows via `days-viz record --live --out --trace`
        //    plus WebSocket replay of the confirmed .dvz via `days-viz serve`.
        let dvz = dir.path().join("cpu-v2.dvz");
        let trace = dir.path().join("cpu-v2.trace");
        let rec = run(&[
            "record",
            "--live",
            "--backend",
            "multicore",
            "--workers",
            "2",
            "--tap-headroom-bytes",
            "16777216",
            "--out",
            dvz.to_str().unwrap(),
            "--trace",
            trace.to_str().unwrap(),
            RETRY,
        ]);
        assert!(
            rec.status.success(),
            "{}",
            String::from_utf8_lossy(&rec.stderr)
        );
        let (_replay_srv, replay_ws) = spawn_serve(&[
            "serve",
            dvz.to_str().unwrap(),
            "--port",
            "0",
            "--pace",
            "100000",
        ]);
        let summary = verify_with_node(
            trace.to_str().unwrap(),
            dvz.to_str().unwrap(),
            Some(&replay_ws),
            0,
            &retry_oracle,
        );
        assert!(summary.contains("\"views_equal\":true"), "{summary}");

        // 2. Live WebSocket stream via `days-viz serve --live --out` compared
        //    with the confirmed .dvz file written from the same run.
        let ws_dvz = dir.path().join("cpu-ws.dvz");
        let (_live_srv, live_ws) = spawn_serve(&[
            "serve",
            "--live",
            RETRY,
            "--backend",
            "multicore",
            "--workers",
            "2",
            "--port",
            "0",
            "--tap-headroom-bytes",
            "16777216",
            "--out",
            ws_dvz.to_str().unwrap(),
        ]);
        let ws_summary =
            verify_with_node(&live_ws, ws_dvz.to_str().unwrap(), None, 0, &retry_oracle);
        assert!(ws_summary.contains("\"views_equal\":true"), "{ws_summary}");

        // 3. Exact DVIZ v1 rounds on pulse.toml via `days-viz record --live --exact`.
        let pulse_oracle = scalar_oracle(PULSE, Some(2500));
        let exact_dvz = dir.path().join("cpu-exact.dvz");
        let exact_trace = dir.path().join("cpu-exact.trace");
        let exact = run(&[
            "record",
            "--live",
            "--exact",
            "--backend",
            "multicore",
            "--workers",
            "2",
            "--exclusive-horizon-ns",
            "2500",
            "--tap-headroom-bytes",
            "16777216",
            "--out",
            exact_dvz.to_str().unwrap(),
            "--trace",
            exact_trace.to_str().unwrap(),
            PULSE,
        ]);
        assert!(
            exact.status.success(),
            "{}",
            String::from_utf8_lossy(&exact.stderr)
        );
        let exact_summary = verify_with_node(
            exact_trace.to_str().unwrap(),
            exact_dvz.to_str().unwrap(),
            None,
            0,
            &pulse_oracle,
        );
        assert!(
            exact_summary.contains("\"views_equal\":true"),
            "{exact_summary}"
        );

        // 4. Refused tap must leave an existing --out file untouched even with --trace.
        let preserved = dir.path().join("preserved.dvz");
        let refused_trace = dir.path().join("refused.trace");
        std::fs::write(&preserved, b"existing").unwrap();
        let refused = run(&[
            "record",
            "--live",
            "--backend",
            "multicore",
            "--out",
            preserved.to_str().unwrap(),
            "--trace",
            refused_trace.to_str().unwrap(),
            PULSE,
        ]);
        assert!(!refused.status.success());
        assert_eq!(std::fs::read(&preserved).unwrap(), b"existing");
    }

    #[test]
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    fn metal_live_equals_replay_across_forced_capacity_retry() {
        let dir = tempfile::tempdir().unwrap();
        let oracle = scalar_oracle(RETRY, None);

        // 1. Stock Metal capacity retry on viz/recorder/retry.toml via `days-viz record --live`
        //    (DVIZ v2 sampled windows) plus WebSocket replay via `days-viz serve`.
        let dvz = dir.path().join("metal-retry.dvz");
        let trace = dir.path().join("metal-retry.trace");
        let rec = run(&[
            "record",
            "--live",
            "--backend",
            "metal",
            "--tap-headroom-bytes",
            "16777216",
            "--out",
            dvz.to_str().unwrap(),
            "--trace",
            trace.to_str().unwrap(),
            RETRY,
        ]);
        assert!(
            rec.status.success(),
            "{}",
            String::from_utf8_lossy(&rec.stderr)
        );
        let (_replay_srv, replay_ws) = spawn_serve(&[
            "serve",
            dvz.to_str().unwrap(),
            "--port",
            "0",
            "--pace",
            "100000",
        ]);
        let summary = verify_with_node(
            trace.to_str().unwrap(),
            dvz.to_str().unwrap(),
            Some(&replay_ws),
            1,
            &oracle,
        );
        assert!(summary.contains("\"views_equal\":true"), "{summary}");
        assert!(summary.contains("\"winner_attempt\":1"), "{summary}");

        // 2. Live WebSocket stream via `days-viz serve --live --backend metal --out`
        //    (same path the INFOCOM demo script uses) compared with its confirmed .dvz.
        let ws_dvz = dir.path().join("metal-ws-retry.dvz");
        let (_live_srv, live_ws) = spawn_serve(&[
            "serve",
            "--live",
            RETRY,
            "--backend",
            "metal",
            "--port",
            "0",
            "--tap-headroom-bytes",
            "16777216",
            "--out",
            ws_dvz.to_str().unwrap(),
        ]);
        let ws_summary = verify_with_node(&live_ws, ws_dvz.to_str().unwrap(), None, 1, &oracle);
        assert!(ws_summary.contains("\"views_equal\":true"), "{ws_summary}");
        assert!(ws_summary.contains("\"winner_attempt\":1"), "{ws_summary}");

        // 3. Exact DVIZ v1 rounds across the stock Metal capacity retry
        //    (250 ns spacing hits the 4,097-packet overflow near 1.37 ms so both
        //    debug and release finish quickly).
        let exact_cfg = dir.path().join("retry-exact.toml");
        let retry_text = std::fs::read_to_string(RETRY).unwrap();
        std::fs::write(&exact_cfg, retry_text.replace("0.0000005", "0.00000025")).unwrap();
        let exact_oracle = scalar_oracle(exact_cfg.to_str().unwrap(), Some(2_500_000));
        let exact_dvz = dir.path().join("metal-exact-retry.dvz");
        let exact_trace = dir.path().join("metal-exact-retry.trace");
        let exact = run(&[
            "record",
            "--live",
            "--exact",
            "--backend",
            "metal",
            "--tap-headroom-bytes",
            "16777216",
            "--exclusive-horizon-ns",
            "2500000",
            "--out",
            exact_dvz.to_str().unwrap(),
            "--trace",
            exact_trace.to_str().unwrap(),
            exact_cfg.to_str().unwrap(),
        ]);
        assert!(
            exact.status.success(),
            "{}",
            String::from_utf8_lossy(&exact.stderr)
        );
        let exact_summary = verify_with_node(
            exact_trace.to_str().unwrap(),
            exact_dvz.to_str().unwrap(),
            None,
            1,
            &exact_oracle,
        );
        assert!(
            exact_summary.contains("\"views_equal\":true"),
            "{exact_summary}"
        );
        assert!(
            exact_summary.contains("\"winner_attempt\":1"),
            "{exact_summary}"
        );
    }
}
