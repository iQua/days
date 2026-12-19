//! Structural policy coordinates use the actual populated switches and local host ranks.

use days::topos::build::PairingPolicy::{SameSwitchNext, SwitchOffsetHalf};
use days::topos::build::{HostAttachments, build_graph_with_profile_from_str};

#[test]
fn sparse_switch_ranks_and_empty_requests() {
    let hosts = HostAttachments::identity(vec![7, 2, 9, 4]).unwrap();
    assert_eq!(
        hosts.structural_flow_pairs(SwitchOffsetHalf, 3).unwrap(),
        [(2, 7), (4, 9), (7, 2)]
    );
    assert_eq!(
        hosts.structural_flow_pairs(SameSwitchNext, 0).unwrap_err(),
        "SameSwitchNext pairing requires at least two hosts per attachment switch"
    );
    let odd = HostAttachments::identity(vec![7, 2, 9]).unwrap();
    assert_eq!(
        odd.structural_flow_pairs(SwitchOffsetHalf, 0).unwrap_err(),
        "SwitchOffsetHalf pairing requires an even attachment-switch count, got 3"
    );
}

#[test]
fn rail_prefix_follows_gpu_order_across_segments() {
    let (_, hosts, _) = build_graph_with_profile_from_str(
        r#"
[topology]
category = "SpectrumX"
[topology.spectrum_x]
gpus = 12
gpus_per_server = 2
nics_per_asw = 3
psws = 1
gpu_type = "A100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25
"#,
    )
    .unwrap();
    // The four switch rows are [0,2,4], [1,3,5], [6,8,10], [7,9,11].
    assert_eq!(
        hosts.structural_flow_pairs(SwitchOffsetHalf, 7).unwrap(),
        [(0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 0)]
    );
    assert_eq!(
        hosts.structural_flow_pairs(SameSwitchNext, 7).unwrap(),
        [(0, 2), (1, 3), (2, 4), (3, 5), (4, 0), (5, 1), (6, 8)]
    );
}
