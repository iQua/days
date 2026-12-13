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

#[test]
fn live_stdout_is_tentative_and_file_contains_only_the_confirmed_winner() {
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
    let raw = run(&args);
    assert!(
        raw.status.success(),
        "{}",
        String::from_utf8_lossy(&raw.stderr)
    );
    check_pulse(raw.stdout, true);
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("winner.dvz");
    args.extend(["--tap-pages", "8", "--out", out.to_str().unwrap()]);
    let file = run(&args);
    assert!(
        file.status.success(),
        "{}",
        String::from_utf8_lossy(&file.stderr)
    );
    check_pulse(std::fs::read(&out).unwrap(), false);
}

#[test]
fn no_grant_or_a_short_grant_emits_no_dictionary_and_preserves_existing_file() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("old.dvz");
    std::fs::write(&out, b"existing").unwrap();
    for args in [
        vec!["record", "--live", PULSE],
        vec![
            "record",
            "--live",
            PULSE,
            "--tap-pages",
            "1000000",
            "--tap-headroom-bytes",
            "1048576",
        ],
        vec![
            "record",
            "--live",
            PULSE,
            "--out",
            out.to_str().unwrap(),
            "--tap-headroom-bytes",
            "1",
        ],
    ] {
        let result = run(&args);
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains("tap-headroom-bytes"));
        assert_eq!(std::fs::read(&out).unwrap(), b"existing");
        assert_eq!(dir.path().read_dir().unwrap().count(), 1);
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
    use rustix::fs::{OFlags, fcntl_getfl};
    use std::io::Read;
    use std::process::{Child, Stdio};

    // 421 rounds fit in the observer ring and exceed the OS pipe capacity.
    const ARGS: &[&str] = &[
        "record",
        "--live",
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
            assert_eq!(count, 423);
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
