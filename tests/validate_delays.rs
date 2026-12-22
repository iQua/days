//! Check the messages of the route delays that validation derives for future feedback.
//!
//! One helper walks every route (`executor/src/validate/route.rs`, `delays`), and the caller names
//! the packet. The messages for initial packets are pinned in `executor/tests/validate.rs`.
//!
//! Run: `cargo test -p days --test validate_delays` (default matrix, any profile).

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{Backend, validate};

/// Makes the reverse route's last link too slow and expects the refusal for `label`.
fn refuses(config: &str, label: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(config);
    let mut image = compile_config(path).expect("the fixture lowers");
    validate(&image, Backend::Scalar).expect("the fixture validates");
    let forward = image
        .flows
        .iter()
        .flat_map(|flow| flow.route.iter().copied())
        .collect::<Vec<_>>();
    let (flow, link) = image
        .flows
        .iter()
        .find_map(|flow| {
            let link = flow.reverse_route.iter().find(|id| !forward.contains(id))?;
            Some((flow.id, *link))
        })
        .expect("a link that only feedback takes");
    image.links[link.0 as usize].propagation_ns = u64::MAX;
    let error = validate(&image, Backend::Scalar)
        .expect_err("the edited image is rejected")
        .to_string();
    assert_eq!(
        error,
        format!(
            "link {link:?} delay overflows for flow {flow:?} {label}: link arrival time exceeds the u64 nanosecond domain"
        )
    );
}

#[test]
fn feedback_delay_refusals_name_the_packet() {
    for (config, label) in [
        ("configs/leanguard/tcp_reno.toml", "TCP ACK"),
        ("configs/dcqcn/dcqcn_single_flow.toml", "DCQCN CNP"),
        ("configs/roce/roce_gbn_lossy.toml", "RoCE feedback"),
        ("configs/roce/swift_example.toml", "Swift feedback"),
        ("configs/roce/hpcc_int.toml", "HPCC feedback"),
    ] {
        refuses(config, label);
    }
}
