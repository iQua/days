//! Collective lowering and scenario validation through the public compiler.
use days::scenario::collective_shapes::simai_ring_channels;
use days::scenario::{CompileError, compile_config};
use days_executor::SimulationImage;

const RAIL: &str = include_str!("../configs/rail/rail_mini_tcp_allgather.toml");
const ENDPOINTS: &str = "sources = [0, 1, 2, 3, 4, 5, 6, 7]\nsinks = [1, 2, 3, 4, 5, 6, 7, 0]";

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path())
}

fn local_ring() -> String {
    RAIL.replace("flow_count = 8", "flow_count = 2")
        .replace(ENDPOINTS, "sources = [0, 1]\nsinks = [1, 0]")
}

#[test]
fn implicit_rail_ring_visits_all_configured_hosts() {
    let explicit = lower(RAIL).unwrap();
    let implicit = lower(&RAIL.replace(ENDPOINTS, "")).unwrap();
    assert_eq!(explicit.flows.len(), 8 * 7);
    assert_eq!(implicit.flows.len(), explicit.flows.len());
    assert_eq!(implicit, explicit);
}

#[test]
fn implicit_rail_ring_checks_the_configured_host_count() {
    let text = RAIL
        .replace(ENDPOINTS, "")
        .replace("flow_count = 8", "flow_count = 7");
    assert!(
        lower(&text).is_err(),
        "seven ranks cannot default to eight hosts"
    );
}

#[test]
fn local_ring_honors_initial_delay_before_nvlink() {
    let delayed = lower(&local_ring()).unwrap();
    let immediate = lower(&local_ring().replace("0.000005", "0.0")).unwrap();
    assert_eq!(delayed.initial_events.len(), 2);
    assert_eq!(immediate.initial_events.len(), 2);
    for (later, earlier) in delayed.initial_events.iter().zip(&immediate.initial_events) {
        assert_eq!(later.key.time_ns, earlier.key.time_ns + 5_000);
    }
}

#[test]
fn unnamed_local_rings_have_canonical_ids() {
    let ring = local_ring();
    let (fabric, body) = ring.split_once("[[collective]]").unwrap();
    let a = format!("[[collective]]{body}");
    let b = a.replace("4008003", "8000000");
    let ab = lower(&format!("{fabric}{a}{b}")).unwrap();
    let ba = lower(&format!("{fabric}{b}{a}")).unwrap();
    assert!(ab == ba, "anonymous group ids depend on declaration order");
}

#[test]
fn ring_channels_require_equal_ranks_on_each_server() {
    // Two shifted pairs of ranks, but the server boundary splits them 3+1.
    assert_eq!(simai_ring_channels(&[1, 2, 3, 4], |rank| rank / 4), None);
}

#[test]
fn local_ring_rejects_a_duplicate_participant() {
    let text = local_ring()
        .replace("sources = [0, 1]", "sources = [0, 0]")
        .replace("sinks = [1, 0]", "sinks = [0, 0]");
    assert!(lower(&text).is_err(), "a rank cannot occur twice in a ring");
}

#[test]
fn local_rings_still_require_a_compute_gate_when_dependent() {
    // No delay: a delayed ring with `after` is refused for the delay, before its gate is read.
    let ring = local_ring().replace("initial_delay = 0.000005", "initial_delay = 0.0");
    let (fabric, body) = ring.split_once("[[collective]]").unwrap();
    let text = format!(
        "{fabric}[[collective]]\nname = \"first\"{body}\n[[collective]]\nafter = \"first\"{body}"
    );
    let error = lower(&text)
        .expect_err("a ring cannot name only another ring in after")
        .to_string();
    assert!(error.contains("at least one compute group"), "{error}");
}

#[test]
fn unrepresentable_collective_count_is_a_compile_error() {
    let text = RAIL
        .replace(ENDPOINTS, "")
        .replace(
            "[[collective]]",
            "[[collective_set]]\ncollective_count = 9223372036854775807",
        )
        .replace("[collective.", "[collective_set.");
    assert!(lower(&text).is_err(), "the expansion cannot fit a Vec");
}

#[test]
fn quoted_distribution_keys_keep_their_toml_meaning() {
    let quoted = RAIL.replace("pkt_size_dist = { type", "pkt_size_dist = { \"type\"");
    let image = lower(&quoted).expect("a quoted key in a one-line inline table");
    assert!(image == lower(RAIL).unwrap());
}

#[test]
fn size_and_duration_are_mutually_exclusive() {
    let text = RAIL.replace("size = 4008003", "size = 4008003\nduration = 0.001");
    assert!(
        lower(&text).is_err(),
        "the collective declares two termination fields"
    );
}

#[test]
fn pfc_settings_require_pfc_mode() {
    let text = include_str!("../configs/roce/roce_lossless_pfc.toml").replace("mode = \"Pfc\"", "");
    assert!(
        lower(&text).is_err(),
        "link.pfc cannot silently lose every monitor"
    );
}
