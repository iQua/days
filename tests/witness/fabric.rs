use days_executor::SimulationImage;
use serde_json::{Value, json};

/// The lowered spray link table and the endpoints of every image link, by link ID. Switches are
/// named by physical switch ID and hosts by host slot, as in the proof.
pub fn fabric_capture(image: &SimulationImage) -> Value {
    let fabric = &image.spray.as_deref().unwrap().fabric;
    let endpoint = |id: days_executor::NodeId| -> [u64; 2] {
        let node = &image.nodes[id.0 as usize];
        assert_eq!(node.id, id);
        match node.kind {
            days_executor::NodeKind::Host => [0, u64::from(node.state_slot)],
            days_executor::NodeKind::Switch => [
                1,
                image.switch_states[node.state_slot as usize].physical_switch,
            ],
        }
    };
    let ids = |links: &[days_executor::LinkId]| links.iter().map(|l| l.0).collect::<Vec<u64>>();
    let endpoints: Vec<[u64; 4]> = image
        .links
        .iter()
        .enumerate()
        .map(|(index, link)| {
            assert_eq!(link.id.0, index as u64);
            let ([a, i], [b, j]) = (endpoint(link.source), endpoint(link.target));
            [a, i, b, j]
        })
        .collect();
    json!({
        "rail": fabric.kind == days_executor::SprayFabricKind::Rail,
        "paramA": fabric.param_a,
        "paramB": fabric.param_b,
        "hostSwitch": fabric.host_switch,
        "hostUplink": ids(&fabric.host_uplink),
        "hostDownlink": ids(&fabric.host_downlink),
        "linkA": ids(&fabric.link_a),
        "linkB": ids(&fabric.link_b),
        "linkC": ids(&fabric.link_c),
        "linkD": ids(&fabric.link_d),
        "endpoints": endpoints,
    })
}
