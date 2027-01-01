//! What the policy refuses by name. Each scenario is accepted with the other routing policies, or
//! without the refused part.
use super::*;
use days::scenario::compile_config_with_ecmp_manifest;

fn text(flows: &[String]) -> String {
    Net {
        seed: 1,
        topology: TREE,
        delay_ns: 500,
        switch: FIFO,
    }
    .text(flows)
}

fn pair() -> String {
    text(&[roce((0, 13), 8000, 0, "none")])
}

#[track_caller]
fn unsupported(text: &str, name: &str) {
    let error = lower(text).unwrap_err().to_string();
    assert!(
        error.contains("Adaptive") && error.contains(name),
        "{error}"
    );
}

/// Refused with adaptive routing and accepted with one path per flow.
#[track_caller]
fn only_here(text: &str, name: &str) {
    unsupported(text, name);
    lower(&text.replace("\"Adaptive\"", "\"FatTreeEcmp\"")).unwrap();
}

#[test]
fn links() {
    lower(&pair()).unwrap();
    let mode = |table: &str| {
        pair()
            .replace(
                "propagation_ns = 500\n",
                &format!("propagation_ns = 500\n{table}"),
            )
            .replace("capacity = 64", "capacity = 0")
    };
    let classes = |bytes: u32| format!("[{bytes}, {bytes}, 0, 0, 0, 0, 0, 0]");
    let pfc = format!(
        "mode = \"Pfc\"\n[link.pfc]\nxoff = {}\nxon = {}\nbuffer_capacity = {}\n",
        classes(3000),
        classes(1000),
        classes(100_000)
    );
    only_here(&mode(&pfc), "PFC");
    only_here(
        &mode(
            "mode = \"Credit\"\n[link.credit]\ninitial_credits = 4\nunit_bytes = 1000\n\
             coalesce_units = 2\n",
        ),
        "link credits",
    );
}

#[test]
fn transports() {
    let with = |table: &str| text(&[flow("RoCE", (0, 13), 8000, 0, table)]);
    let table = |control: &str| {
        format!(
            "[flow.traffic.roce]\ncongestion_control = \"{control}\"\nretransmit_timeout_ns = 500000\n"
        )
    };
    only_here(&with(&table("none")), "Go-back-N");
    let swift = table("swift") + "[flow.traffic.swift]\nbase_target_ns = 13500\nhop_ns = 0\n";
    only_here(&with(&swift), "Swift");
    let plb = swift.clone() + "[flow.traffic.swift.plb]\n";
    unsupported(&with(&plb), "PLB");
    lower(&with(&plb).replace("[routing]\npolicy = \"Adaptive\"\n", "")).unwrap();
    let hpcc = "[flow.traffic.hpcc]\nbase_rtt_ns = 10000\ntarget_ppm = 950000\nai_bytes = 500\n\
                max_stage = 5\nmin_rate_bps = 100000000\nmax_rate_bps = 8000000000\n\
                int_bytes_per_hop = 8\n";
    only_here(&with(&(table("hpcc") + hpcc)), "HPCC");
    let bbr = text(&[tcp((0, 13), 8000, 0, "BBR", true)]);
    only_here(&bbr, "BBR");
    let falcon =
        with(&(table("falcon") + "[flow.traffic.falcon]\nbase_target_ns = 9000\nhop_ns = 0\n"));
    let error = lower(&falcon).unwrap_err().to_string();
    assert!(
        error.contains("packet spraying on a Falcon flow"),
        "{error}"
    );
    lower(&falcon.replace("\"Adaptive\"", "\"FatTreeEcmp\"")).unwrap();
}

#[test]
fn keys_of_spraying() {
    for key in [
        "spray = \"permute\"",
        "entropy_count = 16",
        "hold_ns = 1000",
        "saturated_pct = 50",
    ] {
        let name = key.split(' ').next().unwrap();
        let policy = "policy = \"Adaptive\"\n";
        unsupported(&pair().replace(policy, &format!("{policy}{key}\n")), name);
    }
}

fn edges() -> Vec<[u32; 2]> {
    let mut edges = Vec::new();
    for pod in 0..4 {
        for a in 0..2 {
            for b in 0..2 {
                edges.push([2 * pod + a, 8 + 2 * pod + b]);
                edges.push([8 + 2 * pod + b, 16 + 2 * b + a]);
            }
        }
    }
    edges
}

/// The cables of one stage need equal rates and delays. The two stages may differ.
#[test]
fn fabrics() {
    let custom = |cables: &dyn Fn(usize, bool) -> (u64, u64)| {
        let row = |(i, edge): (usize, &[u32; 2])| {
            let (delay, rate) = cables(i, edge[1] >= 16);
            format!("[[link.edge_attributes]]\npropagation_ns = {delay}\nrate_bps = {rate}\n")
        };
        let rows: String = edges().iter().enumerate().map(row).collect();
        format!(
            "seed = 1\nedges = {:?}\nhosts = [0, 1, 6]\nduration = 1.0\n[routing]\n\
             policy = \"Adaptive\"\n[link]\n{rows}[switch]\nport_rate = 8000000000\n{FIFO}{}",
            edges(),
            roce((0, 6), 8000, 0, "none")
        )
    };
    let stage = |core| {
        if core {
            (900, 4_000_000_000)
        } else {
            (500, 8_000_000_000)
        }
    };
    let equal = custom(&|_, core| stage(core));
    replay_runs(&equal);
    let slow = custom(&|i, core| (stage(core).0, stage(core).1 / (1 + u64::from(i == 5))));
    only_here(&slow, "unequal rates in the core stage");
    let far = custom(&|i, core| (stage(core).0 + u64::from(i == 4), stage(core).1));
    only_here(&far, "unequal delays in the leaf stage");
    // One edge less is no fat tree.
    let ring = pair().replace(
        TREE,
        "category = \"Torus\"\n[topology.torus]\ndim = 2\nn = 4",
    );
    unsupported(&ring, "canonical FatTree or SpectrumX");
    lower(&ring.replace("[routing]\npolicy = \"Adaptive\"\n", "")).unwrap();
}

#[track_caller]
fn replay_runs(text: &str) {
    check(&lower(text).unwrap(), None);
}

#[test]
fn the_manifest_and_partitions() {
    use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
    let ecmp = pair().replace("\"Adaptive\"", "\"FatTreeEcmp\"");
    let manifest = |text: &str| {
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), text).unwrap();
        compile_config_with_ecmp_manifest(file.path()).map(|_| ())
    };
    let error = manifest(&pair()).unwrap_err().to_string();
    assert!(
        error.contains("Adaptive") && error.contains("ECMP manifest"),
        "{error}"
    );
    manifest(&ecmp).unwrap();

    let one = CpuConfig {
        workers: 1,
        ..Default::default()
    };
    let config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, one);
    let run = |text: &str| {
        let image = lower(text).unwrap();
        run_partitioned(&image, None, &config, ObservationMode::Summary).map(|_| ())
    };
    let error = run(&pair()).unwrap_err().to_string();
    assert!(
        error.contains("does not support Adaptive routing"),
        "{error}"
    );
    run(&ecmp).unwrap();
}

/// What the kernels of the other policies refuse, those of this one refuse too.
#[test]
fn gpus() {
    let sack = tcp((0, 13), 8000, 0, "Reno", true);
    let selective = roce((1, 12), 8000, 0, "none");
    for backend in [Backend::Metal, Backend::Cuda] {
        for flow in [&sack, &selective] {
            let image = lower(&text(std::slice::from_ref(flow))).unwrap();
            validate(&image, backend).unwrap();
        }
        let both = text(&[sack.clone(), selective.clone()]);
        let wfq =
            text(std::slice::from_ref(&selective)).replace("\"FIFO\"", "\"WFQ\"\nweights = [1, 2]");
        for (text, name) in [
            (&both, "cannot combine TCP SACK with selective RoCE"),
            (&wfq, "WFQ"),
        ] {
            let error = validate(&lower(text).unwrap(), backend).unwrap_err();
            assert!(error.to_string().contains(name), "{error}");
        }
    }
}

#[cfg(feature = "viz")]
#[test]
fn the_viewer() {
    use days_executor::viz::{self, VizObserver};
    let image = lower(&pair()).unwrap();
    let (tap, _rx) = VizObserver::channel(vec![], 128);
    let mut tap = tap.with_host_headroom(16 << 20);
    let one = CpuConfig {
        workers: 1,
        ..Default::default()
    };
    let error = viz::run_cpu(&image, None, one, Some(&mut tap)).unwrap_err();
    assert!(error.to_string().contains("Adaptive"));
    viz::run_cpu(&image, None, one, None).unwrap();
}

#[cfg(feature = "serving")]
#[test]
fn serving_grafts() {
    use days::serving::graft::Graft;
    let graft = |text: &str| {
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), text).unwrap();
        Graft::new(file.path(), None, &[], 9000, 1000).map(|_| ())
    };
    let rail = Net {
        seed: 1,
        topology: &rail(4, 2, 8_000_000_000, 300),
        delay_ns: 300,
        switch: FIFO,
    }
    .text(&[roce((0, 5), 8000, 0, "none")]);
    let error = graft(&rail).unwrap_err().to_string();
    assert!(
        error.contains("Adaptive") && error.contains("serving graft"),
        "{error}"
    );
    graft(&rail.replace("\"Adaptive\"", "\"SimAiEcmp\"")).unwrap();
}

/// The validator refuses the same in an image that no scenario gives.
#[test]
fn images() {
    let sprayed = |table: &str| {
        let policy = "policy = \"Spray\"\nspray = \"permute\"\n";
        let link = format!("propagation_ns = 500\n{table}");
        lower(
            &pair()
                .replace("policy = \"Adaptive\"\n", policy)
                .replace("propagation_ns = 500\n", &link),
        )
        .unwrap()
    };
    let refused = |mut image: SimulationImage, name: &str| {
        image.spray.as_mut().unwrap().config = SprayConfig::ADAPTIVE;
        let error = validate(&image, Backend::Scalar).unwrap_err().to_string();
        assert!(error.contains(name), "{error}");
    };
    refused(
        sprayed(
            "mode = \"Pfc\"\n[link.pfc]\nxoff = [3000, 0, 0, 0, 0, 0, 0, 0]\n\
             xon = [1000, 0, 0, 0, 0, 0, 0, 0]\nbuffer_capacity = [100000, 0, 0, 0, 0, 0, 0, 0]\n",
        ),
        "Adaptive routing cannot be used with PFC",
    );
    refused(sprayed(""), "invalid Adaptive state of a switch");

    let good = lower(&pair()).unwrap();
    validate(&good, Backend::Scalar).unwrap();
    let bad = |change: &dyn Fn(&mut SimulationImage), name: &str| {
        let mut image = good.clone();
        change(&mut image);
        let error = validate(&image, Backend::Scalar).unwrap_err().to_string();
        assert!(error.contains(name), "{error}");
    };
    let up = good.spray.as_ref().unwrap().fabric.link_a[3].0 as usize;
    bad(
        &|image| image.links[up].propagation_ns += 1,
        "equal rates and delays",
    );
    bad(
        &|image| image.links[up].rate_bps *= 2,
        "equal rates and delays",
    );
    let state = "invalid Adaptive state";
    let plan = |change: fn(&mut SprayImage)| {
        move |image: &mut SimulationImage| {
            change(image.spray.as_mut().unwrap());
        }
    };
    bad(&plan(|p| p.switches.truncate(3)), state);
    bad(&plan(|p| p.switches[2].decisions = 1), state);
    bad(&plan(|p| p.switches[2].memory = Some(10)), state);
    bad(
        &plan(|p| p.flows[0].send_ordinal = 1),
        "invalid spray state",
    );
    // No flow uses switch 2.
    let ports = "node NodeId(18) needs one queue for each of its links";
    let missing = |image: &mut SimulationImage| {
        image.switch_states[2].queues.pop();
    };
    bad(&missing, ports);
    bad(&|image| image.switch_states[2].queues.swap(0, 1), ports);
    bad(&|image| image.switch_states[2].queues.clear(), ports);
    // The tables that this check reads are checked before it.
    bad(
        &|image| image.links[up].source = NodeId(999),
        "unknown source node NodeId(999)",
    );
    bad(
        &|image| image.nodes[18].state_slot = 999,
        "but the arena length is 20",
    );
    let policy = |p: &mut SprayImage| {
        p.config.mode = SprayMode::Permute;
    };
    bad(
        &plan(policy),
        "only Adaptive routing keeps choices of switches",
    );
}

#[test]
fn a_switch_has_one_ecn_marking_point() {
    let mut image = lower(&pair().replace(
        "capacity = 64",
        "capacity = 0\necn_capacity_bytes = 9000\n\
         ecn = { kmin_bytes = 1000, kmax_bytes = 8000, pmax = 0.5 }",
    ))
    .unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let port = &mut image.switch_states[0].queues[1];
    let DropMarkPolicy::EcnRamp(ramp) = port.drop_mark else {
        panic!("expected an arrival ramp");
    };
    port.drop_mark = DropMarkPolicy::EcnRampAtDeparture(ramp);
    let error = validate(&image, Backend::Scalar).unwrap_err().to_string();
    assert!(error.contains("ECN marking point"), "{error}");

    // Only ramps mark. A tail-drop queue can share a switch with a departure ramp.
    for queue in &mut image.switch_states[0].queues {
        if matches!(queue.drop_mark, DropMarkPolicy::EcnRamp(_)) {
            queue.drop_mark = DropMarkPolicy::TailDrop;
        }
    }
    validate(&image, Backend::Scalar).unwrap();
}
