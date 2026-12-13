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
