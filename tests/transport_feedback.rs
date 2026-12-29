//! Check RoCE feedback on three uncontended links each way at one byte per ns.

use days::scenario::{CompileError, compile_config};
use days_executor::{Backend, GeneratorStatus, SimulationImage, run_scalar, validate};

fn single_flow(options: &str) -> Result<SimulationImage, CompileError> {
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
flow_type = "RoCE"
graph = [[0, 1]]

[flow.traffic]
size = 10000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[flow.traffic.dcqcn]
max_rate_gbps = 8
rate_decrease_interval_ns = 900
g = 0
{options}
"#
    );
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path())
}

const QP: &str = "[flow.traffic.roce]\nretransmit_timeout_ns = 0\n";

#[test]
fn nack_only_window_must_allow_the_first_ack_without_loss() {
    let options = format!("{QP}window_bytes = 1000\nack_every_packets = 2");
    // Accept either an explicit refusal or a receiver that breaks the tie
    // when its sender cannot transmit the next packet without an ACK.
    let image = match single_flow(&options) {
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
    let image = single_flow(&options).expect("only the 40-byte replies count toward headroom");
    validate(&image, Backend::Scalar).expect("143 bytes of headroom cover every feedback frame");
}
