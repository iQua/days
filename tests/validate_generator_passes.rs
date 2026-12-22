//! Count calls to each host's generator iterator during Metal validation. The number of
//! passes must stay constant as the number of queue pairs per host grows.
//!
//! Receiver checks and source lookups for pacing timers, CNPs, feedback, RoCE packets and
//! distinct feedback classes all need individual generators. Scanning the host's table for
//! each lookup would make validation quadratic in the number of queue pairs per host.
#![cfg(feature = "test")]

use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    Backend, PacketKind, SimulationImage, run_scalar, take_generator_passes_for_testing, validate,
};

/// Each of the `k` RoCE RingAllReduce collectives spans five hosts and adds `2 × (5 − 1) = 8`
/// stage queue pairs per host, for `40 × k` receivers in total.
fn ring_image(k: usize) -> SimulationImage {
    let mut text = String::from(
        "seed = 42\nedges = [[0, 1], [1, 2], [2, 3], [3, 4]]\nhosts = [0, 1, 2, 3, 4]\n\
         duration = 2.0\n\n[switch]\nport_rate = 1000000000\ncapacity = 300\n\
         discipline = \"FIFO\"\ndrop = \"TailDrop\"\necn_capacity_bytes = 300000\n\
         ecn = { kmin_bytes = 300000, kmax_bytes = 300000, pmax = 1 }\n\n\
         [link]\nmode = \"Pfc\"\n\n[link.pfc]\nhost_links = true\n\
         buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]\nxoff = [0, 0, 0, 20000, 0, 0, 0, 0]\n\
         xon = [0, 0, 0, 10000, 0, 0, 0, 0]\n",
    );
    for index in 0..k {
        text.push_str(&format!(
            "\n[[collective]]\nname = \"allreduce{index}\"\ncollective_type = \"RingAllReduce\"\n\
             flow_type = \"RoCE\"\npriority = 3\nflow_count = 5\nsources = [0, 2, 4, 1, 3]\n\
             sinks = [2, 4, 1, 3, 0]\n\n[collective.traffic]\ninitial_delay = 0.0\nsize = 100000\n\
             arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}\n\
             pkt_size_dist = {{ type = \"DiscreteUniform\", low = 1000, high = 1000 }}\n\n\
             [collective.traffic.dcqcn]\nrate_gbps = 1.0\nmin_rate_gbps = 0.01\n\
             max_rate_gbps = 1.0\ng = 0.00390625\nai_rate_gbps = 0.005\nhai_rate_gbps = 0.05\n\
             rp_timer_ns = 50000\npacing_interval_ns = 1000\n\n\
             [collective.traffic.roce]\nretransmit_timeout_ns = 0\nfeedback_priority = 0\n"
        ));
    }
    let directory = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("validate_generator_passes");
    std::fs::create_dir_all(&directory).expect("scratch directory");
    let path = directory.join(format!("ring_k{k}.toml"));
    let partial = directory.join(format!(
        "ring_k{k}.{:?}.partial",
        std::thread::current().id()
    ));
    std::fs::write(&partial, text).expect("write the image");
    std::fs::rename(&partial, &path).expect("publish the image");
    compile_config(&path).unwrap_or_else(|error| panic!("{} must lower: {error}", path.display()))
}

fn roce_receivers(image: &SimulationImage) -> usize {
    image
        .host_states
        .iter()
        .filter_map(|host| host.roce_receivers.as_deref())
        .map(<[_]>::len)
        .sum()
}

fn validation_passes(image: &SimulationImage) -> usize {
    take_generator_passes_for_testing();
    validate(image, Backend::Metal).expect("the image validates");
    take_generator_passes_for_testing()
}

#[test]
fn validation_passes_over_each_host_generator_table_a_fixed_number_of_times() {
    let mut passes = Vec::new();
    for k in [2, 8] {
        let mut image = ring_image(k);
        assert_eq!(roce_receivers(&image), 40 * k, "8k receivers per host");
        let fresh = validation_passes(&image);

        // Only a running ring exercises the per-reply sender lookup.
        let run = run_scalar(&image, Some(100_000)).unwrap();
        image.host_states = run.host_states;
        image.switch_states = run.switch_states;
        image.initial_packets = run.resident_packets;
        image.initial_events = run.pending_events;
        assert!(
            image
                .initial_packets
                .iter()
                .any(|p| matches!(p.kind, PacketKind::RoceAck(_)))
        );
        let running = validation_passes(&image);
        passes.push((k, image.host_states.len(), fresh, running));
    }
    eprintln!("record=validate_generator_passes {passes:?}");
    assert!(
        passes.iter().all(
            |(_, hosts, fresh, running)| *fresh == PASSES_PER_HOST * hosts && fresh == running
        ),
        "{PASSES_PER_HOST} passes per host, independent of the receivers: {passes:?}"
    );
}

/// Passes over one host's generator table. The PFC headroom check bounds frames for all
/// controlled links in one pass. Flow validation checks table order once per host, and the
/// service-time pass also finds the longest timer interval for the shared time horizon.
/// Partition validation reads the stage table without revisiting any generator.
/// The existing generator index already identifies arrivals without a generator.
/// The packet, PFC, time and future-work checks share the same resident inventory.
const PASSES_PER_HOST: usize = 14;
