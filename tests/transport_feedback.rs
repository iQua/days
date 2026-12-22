//! Check DCQCN and RoCE feedback on three uncontended links each way at one byte per ns.

use days::scenario::{CompileError, compile_config};
use days_executor::{
    Backend, FlowGeneratorKind, GeneratorStatus, PacketKind, SimulationImage, run_scalar, validate,
};

fn single_flow(kind: &str, options: &str) -> Result<SimulationImage, CompileError> {
    let text = format!(
        r#"seed = 21
duration = 0.001
edges = [[0, 1]]
hosts = [0, 1]

[switch]
port_rate = 8000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 100000
ecn = {{ kmin_bytes = 1, kmax_bytes = 1, pmax = 1 }}

[[flow]]
flow_type = "{kind}"
graph = [[0, 1]]

[flow.traffic]
size = 10000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[flow.traffic.dcqcn]
max_rate_gbps = 8
pacing_interval_ns = 1000
rate_decrease_interval_ns = 900
g = 0
{options}
"#
    );
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path())
}

fn checkpoint(mut image: SimulationImage, horizon: u64) -> SimulationImage {
    let result = run_scalar(&image, Some(horizon)).unwrap();
    image.host_states = result.host_states;
    image.switch_states = result.switch_states;
    image.initial_packets = result.resident_packets;
    image.initial_events = result.pending_events;
    image
}

#[test]
fn cnp_materializing_a_cut_leaves_a_resumable_pacer() {
    // First CNP at 3192 arms a cut at 4093. The second CNP at 4192
    // materializes it between ticks. The 5000 ns tick can earn only 500 B.
    let prefix = checkpoint(single_flow("DCQCN", "").unwrap(), 4_200);
    let sender = &prefix.host_states[0].generators[0];
    let FlowGeneratorKind::Dcqcn(flow) = sender.kind else {
        unreachable!()
    };
    assert_eq!(sender.feedback.arrivals, 2);
    assert_eq!(flow.controller.current_rate_bps, 4_000_000_000);
    validate(&prefix, Backend::Scalar).expect("a Scalar CNP prefix must be resumable");
    assert_eq!(sender.next_emission.status, GeneratorStatus::Blocked);
}

#[test]
fn accepted_cnp_sizes_remain_valid_in_flight() {
    let mut image = single_flow("DCQCN", "").unwrap();
    let FlowGeneratorKind::Dcqcn(ref mut flow) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    flow.cnp_size_bytes = 80;
    image.host_states[1].dcqcn_receivers_slice_mut()[0].cnp_size_bytes = 80;
    // The validator may enforce the 64-byte wire contract at entry. If it
    // accepts 80, the resulting CNP must also pass checkpoint validation.
    if validate(&image, Backend::Scalar).is_ok() {
        let prefix = checkpoint(image, 3_010);
        assert!(prefix.initial_packets.iter().any(|packet| {
            matches!(packet.kind, PacketKind::DcqcnCnp(_)) && packet.size_bytes == 80
        }));
        validate(&prefix, Backend::Scalar).expect("the emitted CNP must be legal");
    }
}

const QP: &str = "[flow.traffic.roce]\nretransmit_timeout_ns = 0\n";

#[test]
fn nack_only_window_must_allow_the_first_ack_without_loss() {
    let options = format!("{QP}window_bytes = 1000\nack_every_packets = 2");
    // Accept either an explicit refusal or a receiver that breaks the tie
    // when its sender cannot transmit the next packet without an ACK.
    let image = match single_flow("RoCE", &options) {
        Ok(image) => image,
        Err(error) => {
            assert!(error.to_string().contains("ack_every_packets"), "{error}");
            return;
        }
    };
    let result = run_scalar(&image, None).unwrap();
    assert_eq!(result.summary.dropped_packets, 0);
    let sender = &result.host_states[0].generators[0];
    assert_eq!(
        sender.next_emission.status,
        GeneratorStatus::Finished,
        "emitted {} B, {} feedback arrivals, {} pending events",
        sender.bytes_emitted,
        sender.feedback.arrivals,
        result.pending_events.len()
    );
}

#[test]
fn roce_pfc_headroom_uses_the_actual_feedback_frame() {
    // Only class 1 (ACKs and NACKs) is controlled. Each reply is 40 bytes.
    // Headroom = 2 * 40 - 1 + 64 bytes for the reverse control delay.
    let options = format!(
        r#"{QP}feedback_priority = 1
ack_size_bytes = 40
[link]
mode = "Pfc"
[link.pfc]
host_links = true
xoff = [0, 100, 0, 0, 0, 0, 0, 0]
xon = [0, 0, 0, 0, 0, 0, 0, 0]
buffer_capacity = [0, 243, 0, 0, 0, 0, 0, 0]"#
    );
    let image = single_flow("RoCE", &options).expect("the queue pair never emits a 64-byte CNP");
    validate(&image, Backend::Scalar).expect("143 bytes of headroom cover every feedback frame");
}
