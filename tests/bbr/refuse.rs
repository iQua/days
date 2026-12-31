//! What BBR does not support is refused by name, and is accepted without BBR.
use super::beside::DCQCN;
use super::*;
use days::scenario::{compile_config_with_ecmp_manifest, compile_config_with_witnesses};

fn single() -> String {
    format!("{BASE}{}", bbr(0, 4, 20_000))
}

#[track_caller]
fn unsupported(text: &str, why: &str) {
    let error = lower(text).unwrap_err().to_string();
    assert!(error.contains(why), "{error}");
}

#[test]
fn keys() {
    let flow = |keys: &str| format!("{BASE}{}", tcp(0, 4, 20_000, keys));
    lower(&flow(KEYS)).unwrap();
    lower(&flow(&format!("{KEYS}initial_rtt_ns = 1\n"))).unwrap();
    unsupported(
        &flow("cc_algorithm = \"BBR\"\n"),
        "flow.traffic.tcp.sack = true",
    );
    unsupported(
        &flow("cc_algorithm = \"BBR\"\nsack = false\n"),
        "flow.traffic.tcp.sack = true",
    );
    unsupported(
        &flow(&format!("{KEYS}initial_rtt_ns = 0\n")),
        "flow.traffic.tcp.initial_rtt_ns` must be at least 1 ns",
    );
    for ecn in [true, false] {
        unsupported(
            &flow(&format!("{KEYS}ecn = {ecn}\n")),
            "flow.traffic.tcp.ecn` on a BBR flow",
        );
    }
    unsupported(
        &flow(&format!("{KEYS}[flow.traffic.tcp.cubic]\nc = 0.4\n")),
        "CUBIC parameters on a BBR flow",
    );
    for other in ["Reno", "CUBIC", "DCTCP"] {
        let keys = format!("cc_algorithm = \"{other}\"\nsack = true\n");
        lower(&flow(&keys)).unwrap();
        unsupported(
            &flow(&format!("{keys}initial_rtt_ns = 1000\n")),
            "only BBR uses it",
        );
    }
    unsupported(&flow("cc_algorithm = \"BBRv1\"\nsack = true\n"), "BBRv1");
}

/// A run without BBR has the text that it had before BBR.
#[test]
fn the_text_of_other_runs_does_not_name_it() {
    let keys = "cc_algorithm = \"Reno\"\nsack = true\n";
    let plain = lower(&format!("{BASE}{}", tcp(0, 4, 20_000, keys))).unwrap();
    let run = check(&plain, None);
    for text in [format!("{plain:?}"), format!("{run:#?}")] {
        assert!(!text.to_lowercase().contains("bbr"));
    }
    assert!(format!("{:?}", lower(&single()).unwrap()).contains("bbr"));
}

#[test]
fn link_credits() {
    let credit = single().replace(
        "propagation_ns = 5000",
        "propagation_ns = 5000\nmode = \"Credit\"\n\
         [link.credit]\ninitial_credits = 4\nunit_bytes = 1000\ncoalesce_units = 2\n",
    );
    unsupported(&credit, "BBR does not support link credits");
    let plain = credit.replace(KEYS, "cc_algorithm = \"Reno\"\n");
    finished(&check(&lower(&plain).unwrap(), None));
}

pub(super) const TREE: &str = r#"
seed = 51001
duration = 3.0
model_host_attachment = true
[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 2
[switch]
port_rate = 8_000_000_000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"
[link]
propagation_ns = 1000
"#;

#[test]
fn spraying() {
    for policy in [
        "spray = \"random\"",
        "spray = \"permute\"",
        "spray = \"ecmp\"\nentropy_count = 16",
        "spray = \"feedback\"\nentropy_count = 16\nhold_ns = 10000\nsaturated_pct = 67",
    ] {
        let text = format!(
            "{TREE}ecn_threshold_placeholder\n[routing]\npolicy = \"Spray\"\n{policy}\n{}",
            bbr(0, 9, 20_000)
        )
        .replace("ecn_threshold_placeholder\n", "");
        unsupported(&text, "packet spraying of a BBR flow");
        let plain = text.replace(KEYS, "cc_algorithm = \"Reno\"\nsack = true\n");
        if !policy.contains("feedback") {
            lower(&plain).unwrap();
        }
    }
}

#[test]
fn the_manifest_and_the_certificates() {
    let text = format!(
        "{TREE}[routing]\npolicy = \"FatTreeEcmp\"\n{}",
        bbr(0, 9, 20_000)
    );
    let file = file_for(&text);
    finished(&check(&lower(&text).unwrap(), None));
    for error in [
        compile_config_with_ecmp_manifest(file.path()).err(),
        compile_config_with_witnesses(file.path()).err(),
    ] {
        let error = error.unwrap().to_string();
        assert!(error.contains("does not support BBR"), "{error}");
    }
    let plain = file_for(&text.replace(KEYS, "cc_algorithm = \"Reno\"\n"));
    compile_config_with_ecmp_manifest(plain.path()).unwrap();
    compile_config_with_witnesses(plain.path()).unwrap();
}

#[test]
fn partitions() {
    use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
    let one = CpuConfig {
        workers: 1,
        ..Default::default()
    };
    let config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, one);
    let run = |text: &str| {
        let image = lower(text).unwrap();
        run_partitioned(&image, None, &config, ObservationMode::Summary)
    };
    let error = run(&single()).map(|_| ()).unwrap_err().to_string();
    assert!(error.contains("does not support BBR"), "{error}");
    run(&single().replace(KEYS, "cc_algorithm = \"Reno\"\n")).unwrap();
}

#[cfg(feature = "viz")]
#[test]
fn the_viewer() {
    use days_executor::viz::{self, VizObserver};
    let image = lower(&single()).unwrap();
    let (tap, _rx) = VizObserver::channel(vec![], 128);
    let mut tap = tap.with_host_headroom(16 << 20);
    let one = CpuConfig {
        workers: 1,
        ..Default::default()
    };
    let error = viz::run_cpu(&image, None, one, Some(&mut tap)).unwrap_err();
    assert!(error.to_string().contains("BBR"));
    viz::run_cpu(&image, None, one, None).unwrap();
}

/// The GPU engines refuse beside BBR what they refuse beside SACK. The engines of the host run it.
#[test]
fn neighbours_on_a_gpu() {
    let selective = DCQCN.replace(
        "[flow.traffic.roce]\n",
        "[flow.traffic.roce]\nrecovery = \"selective\"\nreorder_packets = 64\nretry_limit = 100\n",
    );
    let (falcon, _) = DCQCN.split_once("[flow.traffic.dcqcn]").unwrap();
    let falcon = format!(
        "{falcon}[flow.traffic.roce]\ncongestion_control = \"falcon\"\n\
         retransmit_timeout_ns = 100000\nfeedback_priority = 2\n\
         [flow.traffic.falcon]\nbase_target_ns = 9000\nhop_ns = 0\n"
    );
    for (other, why) in [
        (selective, "cannot combine TCP SACK with selective RoCE"),
        (falcon, "cannot combine Falcon with TCP SACK"),
    ] {
        let image = lower(&format!("{}{other}", single())).unwrap();
        for backend in [Backend::Metal, Backend::Cuda] {
            let error = validate(&image, backend).unwrap_err().to_string();
            assert!(error.contains(&format!("{backend} {why}")), "{error}");
        }
        let run = check_host(&image, None, ObservationMode::Full);
        let (_, sender) = senders(&run.host_states).next().unwrap();
        assert!(0 < sender.first && sender.first == sender.end);
    }
    for backend in [Backend::Metal, Backend::Cuda] {
        validate(&lower(&single()).unwrap(), backend).unwrap();
    }
}
