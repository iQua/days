//! Rail lowering must resolve ring participants before choosing local NVLink timing.

use days::scenario::compile_config;
use days::topos::config::{NvlinkDelayModel, SpectrumXConfig};
use days::topos::rail::{RailTopology, ServerLocality};
use days_executor::SimulationImage;

const MINI: &str = include_str!("../configs/rail/rail_mini_roce.toml");

fn compile(text: &str) -> Result<SimulationImage, days::scenario::CompileError> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path())
}

#[test]
fn implicit_ring_uses_every_host_before_testing_locality() {
    let explicit = compile(MINI).unwrap();
    let implicit = MINI
        .lines()
        .filter(|line| !line.starts_with("sources =") && !line.starts_with("sinks ="))
        .collect::<Vec<_>>()
        .join("\n");
    // The default order is exactly the explicit order of the eight GPUs.
    assert_eq!(
        compile(&implicit).unwrap().flows.len(),
        explicit.flows.len()
    );
}

fn local_ring() -> String {
    MINI.replace("flow_count = 8", "flow_count = 2")
        .replace("sources = [0, 1, 2, 3, 4, 5, 6, 7]", "sources = [0, 1]")
        .replace("sinks = [1, 2, 3, 4, 5, 6, 7, 0]", "sinks = [1, 0]")
}

#[test]
fn local_ring_requires_distinct_participants() {
    let duplicate = local_ring()
        .replace("sources = [0, 1]", "sources = [0, 0]")
        .replace("sinks = [1, 0]", "sinks = [0, 0]");
    assert!(
        compile(&duplicate).is_err(),
        "GPU 0 occurs twice in the ring"
    );
}

#[test]
fn local_ring_keeps_the_root_start_offset() {
    let image =
        compile(&local_ring().replace("initial_delay = 0.0", "initial_delay = 0.000002")).unwrap();
    // Two steps, each with two 160,000-byte channels sharing a 300 B/ns port.
    let finish = 2_000 + 2 * (2 * 25 + 320_000_u64.div_ceil(300) + 9_000 / 300);
    let deadlines: Vec<_> = image
        .host_states
        .iter()
        .flat_map(|host| &host.generators)
        .map(|generator| generator.next_emission.departure_time_ns)
        .collect();
    assert_eq!(deadlines, [finish, finish]);
}

fn two_server_locality() -> ServerLocality {
    let config = SpectrumXConfig {
        gpus: 2,
        gpus_per_server: 1,
        nics_per_asw: 2,
        psws: 1,
        gpu_type: "GB10".into(),
        nic_rate_bps: 100_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
        nvlink_delay_model: NvlinkDelayModel::Port,
    };
    ServerLocality::new(RailTopology::new(&config).unwrap().profile())
}

#[test]
fn nvlink_delay_reports_overflow_instead_of_wrapping() {
    // The port must serialize 2^126 bytes at 300 B/ns. Even its delay
    // alone cannot fit in a u64, so the documented result is None.
    assert_eq!(
        two_server_locality().nvlink_message_delay_ns(1 << 63, 1 << 63, 9_000),
        None
    );
}

#[test]
fn max_bdp_counts_only_paths_between_distinct_hosts() {
    let locality = two_server_locality();
    // Both directions have just two 100 Gb/s NIC links. There is no local GPU pair.
    let rtt_ns = 4 * 500 + 2 * 720;
    assert_eq!(locality.max_bdp_bytes(9_000), Some(rtt_ns * 100 / 8));
}

#[test]
fn nvlink_lowering_refusals_keep_their_messages() {
    // At 1 b/s one byte serializes in 8 s, so a 4 GiB same-server message overflows u64 ns.
    let slow = local_ring().replace("nvlink_rate_bps = 2400000000000", "nvlink_rate_bps = 1");
    let sendrecv = slow
        .replace(
            "collective_type = \"RingAllReduce\"",
            "collective_type = \"SendRecv\"",
        )
        .replace("sinks = [1, 0]\n", "")
        .replace("size = 640000", "size = 4294967296");
    assert_eq!(
        compile(&sendrecv).unwrap_err().to_string(),
        "invalid scenario: NVLink delay of a 4294967296-byte message from host 0 to host 1 \
         overflows"
    );
    // Two ranks of a 2-byte ring over the default two channels send empty messages.
    let empty = local_ring()
        .replace(
            "collective_type = \"RingAllReduce\"",
            "collective_type = \"AllGather\"",
        )
        .replace("size = 640000", "size = 2");
    assert_eq!(
        compile(&empty).unwrap_err().to_string(),
        "invalid scenario: single-server collective of 2 bytes over 2 ranks and 2 channels has \
         no message delay (a message of 0 bytes)"
    );
}

/// Only stages are refused with the default chunk policy: a ring inside one server is a delay.
#[test]
fn one_explicit_channel_with_stages_needs_uniform_floor() {
    let channel = |text: &str, sinks: &str, ring: &str| {
        let channel = format!("channels = [[{ring}]]");
        assert!(text.contains(sinks), "{text}");
        text.replace(sinks, &channel)
    };
    let local = channel(&local_ring(), "sinks = [1, 0]", "0, 1");
    compile(&local).expect("a folded ring emits no stage");
    let spread = channel(
        MINI,
        "sinks = [1, 2, 3, 4, 5, 6, 7, 0]",
        "0, 1, 2, 3, 4, 5, 6, 7",
    );
    assert_eq!(
        compile(&spread).unwrap_err().to_string(),
        "invalid scenario: a collective of one explicit ring channel requires chunk = \
         \"UniformFloor\"; for EqualRemainderLast, omit `channels` and list the ring in \
         `sources` and `sinks`"
    );
    let floor = spread.replace("channels =", "chunk = \"UniformFloor\"\nchannels =");
    compile(&floor).expect("one channel of floored messages");
}
