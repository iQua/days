//! Each scheduled flow has one packet, one pending event, and one receiver on the same target.

use days::scenario::compile_config;
use days_executor::SimulationImage;

fn repeated_flows(template: &str, count: usize) -> SimulationImage {
    let (prefix, flow) = template.split_at(template.find("[[flow]]").unwrap());
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("receivers.toml");
    std::fs::write(&path, format!("{prefix}{}", flow.repeat(count))).unwrap();
    let image = compile_config(path).expect("many flows with one common target");
    assert_eq!(image.flows.len(), count);
    assert_eq!(image.initial_packets.len(), count);
    assert_eq!(image.initial_events.len(), count);
    assert!(
        image
            .host_states
            .iter()
            .any(|state| state.tcp_receivers.len() == count
                || state.dcqcn_receivers_slice().len() == count)
    );
    image
}

pub(super) fn images() -> (SimulationImage, SimulationImage) {
    let tcp =
        include_str!("../../configs/ci/leanguard_cubic.toml").replace("routing = \"ECMP\"\n", "");
    (repeated_flows(&tcp, 8192), repeated_flows(&tcp, 32768))
}

pub(super) fn dcqcn_images() -> (SimulationImage, SimulationImage) {
    let dcqcn = include_str!("../../configs/dcqcn/leanguard_dcqcn_zero_xoff.toml");
    (repeated_flows(dcqcn, 8192), repeated_flows(dcqcn, 32768))
}
