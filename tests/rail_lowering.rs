//! Check Spectrum-X link rates, delays and per-port switch settings. Rail fabrics
//! require separate rates and delays for each link class.

use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{NodeKind, SimulationImage};
use tempfile::TempDir;

fn repo_path(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

fn mini_rail() -> SimulationImage {
    compile_config(repo_path("configs/rail/rail_mini_roce.toml"))
        .unwrap_or_else(|error| panic!("configs/rail/rail_mini_roce.toml must lower: {error}"))
}

fn lower_variant(edit: impl FnOnce(String) -> String) -> Result<SimulationImage, String> {
    let text = fs::read_to_string(repo_path("configs/rail/rail_mini_roce.toml")).expect("fixture");
    let directory = TempDir::new().expect("temp dir");
    let path = directory.path().join("variant.toml");
    fs::write(&path, edit(text)).expect("write variant");
    compile_config(&path).map_err(|error| error.to_string())
}

#[test]
fn rail_links_take_their_class_rate_and_delay() {
    let image = mini_rail();
    let kind = |node: days_executor::NodeId| image.nodes[node.0 as usize].kind;
    let mut host_links = 0;
    let mut uplinks = 0;
    let mut lanes = 0;
    for link in &image.links {
        if kind(link.source) == NodeKind::Host && kind(link.target) == NodeKind::Host {
            // A same-server notify lane: two NVLink hops (tests/stage_notify.rs).
            assert_eq!(
                (link.rate_bps, link.propagation_ns),
                (2_400_000_000_000, 50)
            );
            lanes += 1;
            continue;
        }
        assert_eq!(link.propagation_ns, 500, "link {:?}", link.id);
        if kind(link.source) == NodeKind::Host || kind(link.target) == NodeKind::Host {
            assert_eq!(link.rate_bps, 100_000_000_000, "NIC link {:?}", link.id);
            host_links += 1;
        } else {
            assert_eq!(link.rate_bps, 400_000_000_000, "uplink {:?}", link.id);
            uplinks += 1;
        }
    }
    // 8 GPUs x 2 directions; 4 ASWs x 2 PSWs x 2 directions; the ring's 4 same-server hops.
    assert_eq!((host_links, uplinks, lanes), (16, 16, 4));
    assert_eq!(image.host_states.len(), 8);
}

#[test]
fn rail_scenarios_refuse_the_single_rate_and_delay_keys() {
    let rated = lower_variant(|text| text.replace("[switch]\n", "[switch]\nport_rate = 1000\n"))
        .expect_err("a port rate on the rail fabric is refused");
    assert!(rated.contains("switch.port_rate"), "{rated}");
    let delayed = lower_variant(|text| {
        text.replace(
            "[link]\nmode = \"Pfc\"\n",
            "[link]\nmode = \"Pfc\"\npropagation_ns = 9\n",
        )
    })
    .expect_err("a uniform delay on the rail fabric is refused");
    assert!(delayed.contains("propagation"), "{delayed}");
}

#[test]
fn other_topologies_still_require_a_port_rate() {
    let directory = TempDir::new().expect("temp dir");
    let path = directory.path().join("unrated.toml");
    let text = fs::read_to_string(repo_path("configs/roce/roce_ring_allreduce_lossless.toml"))
        .expect("fixture")
        .replace("port_rate = 1000000000\n", "");
    fs::write(&path, text).expect("write");
    let error = compile_config(&path).expect_err("no rate").to_string();
    assert!(error.contains("`switch.port_rate` is missing"), "{error}");
}

mod switch_rows {
    //! In `configs/rail/rail_mini_roce.toml`, the egress rate selects the ECN ramp.
    //! The switch tier selects XOFF and XON. The controlled link's rate determines
    //! how much headroom each ingress monitor needs.

    use std::fs;
    use std::path::{Path, PathBuf};

    use days::scenario::compile_config;
    use days_executor::{DropMarkPolicy, NodeKind, SimulationImage};
    use tempfile::TempDir;

    fn repo_path(relative: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
    }

    fn lower_text(text: &str) -> Result<SimulationImage, String> {
        let directory = TempDir::new().expect("temp dir");
        let path = directory.path().join("rows.toml");
        fs::write(&path, text).expect("write");
        compile_config(&path).map_err(|error| error.to_string())
    }

    fn fixture_text() -> String {
        fs::read_to_string(repo_path("configs/rail/rail_mini_roce.toml")).expect("fixture")
    }

    #[test]
    fn ecn_rows_follow_the_egress_rate() {
        let image = lower_text(&fixture_text()).expect("lowers");
        let mut seen = std::collections::BTreeMap::<(u64, u64, u64, u64, u64), usize>::new();
        for state in &image.switch_states {
            let queue = &state.queues[0];
            let link = image.links[queue.egress_link.expect("egress").0 as usize];
            let DropMarkPolicy::EcnRamp(policy) = queue.drop_mark else {
                panic!("ECN ramp expected");
            };
            assert_eq!(policy.capacity_bytes, 33_554_432);
            assert_eq!(queue.queue_capacity_packets, 3729);
            *seen
                .entry((
                    link.rate_bps,
                    policy.kmin_bytes,
                    policy.kmax_bytes,
                    policy.pmax_numerator,
                    policy.pmax_denominator,
                ))
                .or_default() += 1;
        }
        // ASW downlinks to the 8 GPUs at 100G; ASW uplinks and PSW downlinks at 400G (4 x 2 x 2).
        assert_eq!(
            seen.into_iter().collect::<Vec<_>>(),
            vec![
                ((100_000_000_000, 400_000, 1_600_000, 1, 5), 8),
                ((400_000_000_000, 800_000, 3_200_000, 1, 5), 16)
            ]
        );
    }

    #[test]
    fn pfc_thresholds_follow_the_tier_and_the_controlled_rate() {
        let image = lower_text(&fixture_text()).expect("lowers");
        let asws = 4;
        let mut checked = 0;
        for state in &image.switch_states {
            let Some(pfc) = state.queues[0].pfc_state() else {
                continue;
            };
            let asw = state.physical_switch < asws;
            for ingress in &pfc.ingresses {
                let controlled = image.links[ingress.controlled_link.0 as usize];
                let (xoff, xon) = if asw {
                    (4_168_818, 4_165_746)
                } else {
                    (4_154_756, 4_151_684)
                };
                let headroom = if controlled.rate_bps == 100_000_000_000 {
                    30_574
                } else {
                    75_000
                };
                assert_eq!(ingress.xoff_threshold_bytes, [0, 0, 0, xoff, 0, 0, 0, 0]);
                assert_eq!(ingress.xon_threshold_bytes, [0, 0, 0, xon, 0, 0, 0, 0]);
                assert_eq!(
                    ingress.buffer_capacity_bytes,
                    [0, 0, 0, xoff + headroom, 0, 0, 0, 0]
                );
                let host_ingress = image.nodes[controlled.source.0 as usize].kind == NodeKind::Host;
                assert_eq!(host_ingress, controlled.rate_bps == 100_000_000_000);
                checked += 1;
            }
        }
        assert!(checked > 0);
    }

    #[test]
    fn the_rows_are_refused_where_they_are_ambiguous_or_incomplete() {
        let text = fixture_text();
        let cases = [
        (
            text.replace("ecn_capacity_bytes = 33_554_432\n", ""),
            "ecn_capacity_bytes",
        ),
        (
            text.replace(
                "    { rate_bps = 100000000000, kmin_bytes = 400_000, kmax_bytes = 1_600_000, pmax = 0.2 },\n",
                "",
            ),
            "ecn_by_rate",
        ),
        (
            text.replace("host_links = true\n", "host_links = true\nxoff = [0, 0, 0, 1, 0, 0, 0, 0]\n"),
            "by_tier",
        ),
        (
            text.replace("    { rate_bps = 100000000000, bytes = 30574 },\n", ""),
            "headroom_by_rate",
        ),
        (
            text.replace(
                "    { tier = \"psw\", xoff = [0, 0, 0, 4154756, 0, 0, 0, 0], xon = [0, 0, 0, 4151684, 0, 0, 0, 0] },\n",
                "",
            ),
            "by_tier",
        ),
    ];
        for (variant, needle) in cases {
            let error = lower_text(&variant).expect_err(needle);
            assert!(error.contains(needle), "{needle}: {error}");
        }
        // Tiers are rail tiers.
        let off_rail = fs::read_to_string(repo_path("configs/roce/roce_ring_allreduce_lossless.toml"))
        .expect("fixture")
        .replace(
            "xoff = [0, 0, 0, 20000, 0, 0, 0, 0]\nxon = [0, 0, 0, 10000, 0, 0, 0, 0]\n",
            "by_tier = [\n    { tier = \"asw\", xoff = [0, 0, 0, 20000, 0, 0, 0, 0], xon = [0, 0, 0, 10000, 0, 0, 0, 0] },\n    { tier = \"psw\", xoff = [0, 0, 0, 20000, 0, 0, 0, 0], xon = [0, 0, 0, 10000, 0, 0, 0, 0] },\n]\n",
        );
        let error = lower_text(&off_rail).expect_err("tiers off the rail");
        assert!(error.contains("by_tier"), "{error}");
    }
}
