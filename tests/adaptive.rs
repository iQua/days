//! Adaptive routing (DRILL(2, 1), R27) in the event engines. Its rules alone are tested in
//! executor/tests/adaptive.rs.
use days::scenario::{CompileError, compile_config};
use days_executor::adaptive::{AdaptiveState, next_hops, samples};
use days_executor::*;
use std::collections::BTreeMap;
use std::num::NonZeroUsize;

#[path = "adaptive/cut.rs"]
mod cut;
#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
#[path = "adaptive/devices.rs"]
mod devices;
#[path = "adaptive/examples.rs"]
mod examples;
#[path = "adaptive/network.rs"]
mod network;
#[path = "adaptive/pfc.rs"]
mod pfc;
#[path = "adaptive/records.rs"]
mod records;
#[path = "adaptive/refuse.rs"]
mod refuse;

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path())
}

#[track_caller]
fn same(expected: &RunResult, actual: &RunResult, engine: &str) {
    assert_eq!(expected.summary, actual.summary, "{engine}");
    assert_eq!(expected, actual, "{engine}");
    assert_eq!(format!("{expected:?}"), format!("{actual:?}"), "{engine}");
    let digest = |run| state_digest(run, NonZeroUsize::MIN);
    assert_eq!(digest(expected), digest(actual), "{engine}");
}

/// Whether the image runs on a GPU. The GPUs have no WFQ, and no kernel holds TCP SACK beside
/// selective RoCE or NSCC.
#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
fn on_a_gpu(image: &SimulationImage, backend: Backend) -> bool {
    let Err(error) = validate(image, backend) else {
        return true;
    };
    let error = error.to_string();
    let known = [
        "WFQ",
        "cannot combine TCP SACK with selective RoCE",
        "cannot combine NSCC with TCP SACK",
    ];
    assert!(known.iter().any(|text| error.contains(text)), "{error}");
    false
}

/// The image as the program gives it to a GPU, which then moves the states out of it, or lent.
#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
fn given(image: &SimulationImage, backend: Backend, mode: ObservationMode) -> RunImage<'_> {
    match mode {
        ObservationMode::Summary => ValidatedImage::new(image.clone(), backend).unwrap().into(),
        ObservationMode::Full => image.into(),
    }
}

/// Compare Scalar with CPU at 1, 2, 4 and 8 workers, with Scalar rounds
/// when trimming is off, and with the GPUs of this build.
#[track_caller]
fn everywhere(image: &SimulationImage, cut: Option<u64>, mode: ObservationMode) -> RunResult {
    let result = run_scalar_with_observations(image, cut, mode).unwrap();
    if image.trim_config().is_none() {
        let rounds = run_scalar_rounds_with_observations(image, cut, mode).unwrap();
        same(&result, &rounds.result, "Scalar rounds");
    }
    for workers in [1, 2, 4, 8] {
        let config = CpuConfig {
            workers,
            ..Default::default()
        };
        let cpu = run_cpu_with_observations(image, cut, config, mode).unwrap();
        same(&result, &cpu.result, &format!("{workers} workers"));
    }
    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    let expected = RunResult {
        // Only the engines of the host count these.
        diagnostics: None,
        ..result.clone()
    };
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    if on_a_gpu(image, Backend::Metal) {
        let run = run_metal_with_observations(
            given(image, Backend::Metal, mode),
            cut,
            MetalConfig::default(),
            mode,
        )
        .unwrap();
        same(&expected, &run.result, "Metal");
    }
    #[cfg(feature = "cuda")]
    if on_a_gpu(image, Backend::Cuda) {
        let run = run_cuda_with_observations(
            given(image, Backend::Cuda, mode),
            cut,
            CudaConfig::default(),
            mode,
        )
        .unwrap();
        same(&expected, &run.result, "CUDA");
    }
    result
}

/// The same run on every engine with both kinds of observation. Returns the run with full
/// observation, whose choices [`replay`] has checked.
#[track_caller]
fn check(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let [_, full] =
        [ObservationMode::Summary, ObservationMode::Full].map(|mode| everywhere(image, cut, mode));
    replay(image, &full);
    full
}

/// The flows, and two more forms in a build with a GPU, which holds no SACK beside selective RoCE: no
/// flow with SACK, and SACK in place of RoCE. NSCC has only the first, because trimming and marks at
/// departure, with which it stands here, need a RoCE flow.
fn forms(flows: &[String]) -> Vec<Vec<String>> {
    let plain = |f: &String| f.replace("sack = true", "sack = false");
    let sack = |f: &String| match f.split_once("[flow.traffic.roce]") {
        Some((head, _)) => {
            head.replace("\"RoCE\"", "\"TCP\"")
                + "[flow.traffic.tcp]\ncc_algorithm = \"DCTCP\"\nsack = true\n"
        }
        None => f.clone(),
    };
    let mut forms = vec![flows.to_vec()];
    if cfg!(not(any(feature = "metal", feature = "cuda"))) {
        return forms;
    }
    forms.push(flows.iter().map(plain).collect());
    if !flows.iter().any(|f| f.contains("nscc")) {
        forms.push(flows.iter().map(sack).collect());
    }
    forms
}

/// The links that a packet has taken or was sent to, and at most the one after them.
fn route(image: &SimulationImage, run: &RunResult, packet: &PacketDescriptor) -> Vec<LinkId> {
    let spray = image.spray.as_deref().map(|plan| (image.seed, plan));
    observed_route(&image.flows, spray, run, packet).to_vec()
}

/// The number of the switch behind a link, or `None` at a host.
fn switch_behind(image: &SimulationImage, link: LinkId) -> Option<u32> {
    let node = image.nodes[image.links[link.0 as usize].target.0 as usize];
    (node.kind == NodeKind::Switch).then_some(node.state_slot)
}

/// A packet's size at each switch port that it has entered, and the number of links it has left.
#[derive(Default)]
struct Seen {
    sizes: Vec<u64>,
    left: usize,
}

/// Makes every decision again from the rows of a run that starts at time 0: a second model of the
/// loads, which shares only the samples and the candidates with the engines. At one time the
/// arrivals come first, so a packet counts until after the nanosecond of its last bit.
#[track_caller]
fn replay(image: &SimulationImage, run: &RunResult) {
    let plan = image.spray.as_deref().unwrap();
    let packet = |id: PayloadId| {
        let index = run.observed_packets.binary_search_by_key(&id, |p| p.id);
        &run.observed_packets[index.unwrap()]
    };
    let mut states = vec![AdaptiveState::default(); image.switch_states.len()];
    let mut loads = BTreeMap::<LinkId, u64>::new();
    let mut seen = BTreeMap::<PayloadId, Seen>::new();
    let mut left = run.departures.iter().peekable();
    for arrival in &run.arrivals {
        while let Some(d) = left.next_if(|d| d.time_ns < arrival.time_ns) {
            let links = route(image, run, packet(d.payload));
            let row = seen.entry(d.payload).or_default();
            if row.left > 0 {
                *loads.get_mut(&links[row.left]).unwrap() -= row.sizes[row.left - 1];
            }
            row.left += 1;
        }
        let p = packet(arrival.payload);
        let links = route(image, run, p);
        let row = seen.entry(p.id).or_default();
        let hop = row.sizes.len();
        let mut size = row.sizes.last().copied().unwrap_or(p.size_bytes);
        let Some(switch) = switch_behind(image, links[hop]) else {
            continue;
        };
        let out = links[hop + 1];
        let flow = &plan.flows[p.flow.0 as usize];
        let end = flow.slots(!p.kind.travels_forward()).1;
        let hops = next_hops(&plan.fabric, switch, plan.fabric.host_switch[end]);
        if hops.count > 1 {
            let state = &mut states[switch as usize];
            let (i, j) = samples(image.seed, switch, state.decisions, hops.count).unwrap();
            let load = |port: u32| {
                image.switch_states[switch as usize]
                    .queues
                    .iter()
                    .filter_map(|q| q.egress_link)
                    .find(|&link| switch_behind(image, link) == Some(port))
                    .map_or(0, |link| loads.get(&link).copied().unwrap_or(0))
            };
            let mut best = hops.first + i;
            for port in [Some(hops.first + j), state.memory].into_iter().flatten() {
                if load(port) < load(best) {
                    best = port;
                }
            }
            assert_eq!(
                switch_behind(image, out),
                Some(best),
                "decision {} of switch {switch} for {p:?} at {}",
                state.decisions,
                arrival.time_ns
            );
            state.memory = Some(best);
            state.decisions += 1;
        }
        match arrival.disposition {
            ArrivalDisposition::Dropped => continue,
            ArrivalDisposition::Trimmed => size = image.trim_config().unwrap().size_bytes,
            _ => {}
        }
        row.sizes.push(size);
        *loads.entry(out).or_default() += size;
    }
    assert_eq!(run.spray.as_deref().unwrap().switches, states);
}

/// The settings before the flows.
struct Net<'a> {
    seed: u64,
    topology: &'a str,
    delay_ns: u64,
    switch: &'a str,
}

const TREE: &str = "category = \"FatTree\"\n[topology.fat_tree]\nk = 4\nhosts_per_edge = 2";
const FIFO: &str = "discipline = \"FIFO\"\ndrop = \"TailDrop\"\ncapacity = 64\n";

/// `hosts` hosts behind each of two leaf switches, and `spines` switches between them.
fn rail(hosts: u32, spines: u32, uplink_bps: u64, delay_ns: u64) -> String {
    format!(
        r#"category = "SpectrumX"
[topology.spectrum_x]
gpus = {}
gpus_per_server = 1
nics_per_asw = {hosts}
psws = {spines}
gpu_type = "H100"
nic_rate_bps = 8000000000
uplink_rate_bps = {uplink_bps}
nvlink_rate_bps = 2400000000000
link_delay_ns = {delay_ns}
nvlink_delay_ns = 25"#,
        2 * hosts
    )
}

impl Net<'_> {
    fn text(&self, flows: &[String]) -> String {
        let Self {
            seed,
            topology,
            delay_ns,
            switch,
        } = self;
        // A rail fabric has its own rates and delays.
        let (link, rate) = if topology.contains("SpectrumX") {
            (String::new(), "")
        } else {
            (
                format!("[link]\npropagation_ns = {delay_ns}\n"),
                "port_rate = 8000000000\n",
            )
        };
        format!(
            "seed = {seed}\nduration = 20.0\n[topology]\n{topology}\n[routing]\n\
             policy = \"Adaptive\"\n{link}[switch]\n{rate}{switch}{}",
            flows.concat()
        )
    }

    #[track_caller]
    fn image(&self, flows: &[String]) -> SimulationImage {
        lower(&self.text(flows)).unwrap()
    }
}

fn flow(kind: &str, ends: (u32, u32), bytes: u64, start_ns: u64, keys: &str) -> String {
    let mtu = if kind == "PacketDistribution" {
        bytes.min(1000)
    } else {
        1000
    };
    format!(
        r#"
[[flow]]
flow_type = "{kind}"
priority = {}
graph = [[{}, {}]]
[flow.traffic]
initial_delay = 0.{start_ns:09}
size = {bytes}
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {mtu}, high = {mtu} }}
{keys}"#,
        ends.0 % 2,
        ends.0,
        ends.1
    )
}

/// One packet, with the time at which its last bit reaches the leaf switch.
fn packet(ends: (u32, u32), bytes: u64, arrival_ns: u64, delay_ns: u64) -> String {
    let start = arrival_ns - delay_ns - bytes;
    flow("PacketDistribution", ends, bytes, start, "")
}

fn tcp(ends: (u32, u32), bytes: u64, start_ns: u64, control: &str, sack: bool) -> String {
    let keys = format!("[flow.traffic.tcp]\ncc_algorithm = \"{control}\"\nsack = {sack}\n");
    flow("TCP", ends, bytes, start_ns, &keys)
}

fn roce(ends: (u32, u32), bytes: u64, start_ns: u64, control: &str) -> String {
    let mut keys = format!(
        "[flow.traffic.roce]\ncongestion_control = \"{control}\"\nrecovery = \"selective\"\n\
         reorder_packets = 64\nretry_limit = 1000\nretransmit_timeout_ns = 200000\n"
    );
    match control {
        "nscc" => keys += "[flow.traffic.nscc]\nbase_rtt_ns = 20000\n",
        "dcqcn" => keys += "[flow.traffic.dcqcn]\nmax_rate_gbps = 8.0\n",
        _ => {}
    }
    flow("RoCE", ends, bytes, start_ns, &keys)
}
