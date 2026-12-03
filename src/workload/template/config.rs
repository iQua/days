//! Read a native training scenario and resolve its application schedule and logical byte sizes.

use std::fmt::Debug;

use serde::Deserialize;
use toml::de::{DeTable, DeValue};

use crate::{
    scenario::{workload::Transport, workload_transport_mtu},
    topos::{
        config::SpectrumXConfig,
        rail::{RailProfile, RailTopology},
    },
    workload::aicb::{ExpertRouting, Header, ImbalanceParams},
};

pub(super) enum Parsed {
    Training(Config),
    Inference(super::inference::Config),
}

pub(super) struct Config {
    pub header: Header,
    layers: Vec<LayerRange>,
    pub compute: Compute,
    pub routing: ExpertRouting,
    pub rail: RailProfile,
    pub transport: Transport,
    pub mtu: u64,
    pub sizes: Sizes,
    pub activation_bytes: u64,
    pub gradient_bytes: u64,
    pub gradient_sync_profile: GradientSyncProfile,
    pub schedule: ScheduleKind,
}

impl Config {
    // Keep repeated ranges compact. An error in the first fused segment can stop the
    // same schedule traversal that emits valid workloads without materializing later visits.
    pub fn applications(&self) -> impl DoubleEndedIterator<Item = (usize, LayerKind)> + '_ {
        applications(&self.layers)
    }

    pub fn layer_ranges(&self) -> &[LayerRange] {
        &self.layers
    }

    pub fn moe_visits(&self) -> u64 {
        self.layers
            .iter()
            .filter(|layer| layer.kind == LayerKind::Moe)
            .map(|layer| u64::from(layer.count) * u64::from(layer.repeat))
            .sum()
    }
}

pub(super) fn applications(
    layers: &[LayerRange],
) -> impl DoubleEndedIterator<Item = (usize, LayerKind)> + '_ {
    layers.iter().flat_map(|layer| {
        (0..layer.repeat).flat_map(move |_| {
            (layer.first..layer.first + layer.count).map(move |id| (id as usize, layer.kind))
        })
    })
}

/// Whole-collective logical bytes before the planner assigns ranks, channels or chunks.
pub(super) struct Sizes {
    pub activation: u64,
    pub metadata: u64,
    pub expert_tp: u64,
    pub dispatch: u64,
    pub router_probs_tp: u64,
    pub router_probs_ep: u64,
    pub embedding: u64,
    pub loss: u64,
    pub dense_rs: u64,
    pub dense_ag: u64,
    pub expert_rs: u64,
    pub expert_ag: u64,
    pub tp_sum: u64,
    pub tp_average: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum LayerKind {
    Dense,
    Moe,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct LayerRange {
    pub first: u32,
    pub count: u32,
    pub kind: LayerKind,
    #[serde(default = "one")]
    pub repeat: u32,
}

const fn one() -> u32 {
    1
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Durations {
    pub fwd: u64,
    pub ig: u64,
    pub wg: u64,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub(super) enum Compute {
    Constant(u64),
    ByKind {
        dense: Option<Durations>,
        moe: Option<Durations>,
    },
}

impl Default for Compute {
    fn default() -> Self {
        Self::Constant(1)
    }
}

impl Compute {
    pub fn per_record(&self) -> u64 {
        match self {
            Self::Constant(ns) => *ns,
            Self::ByKind { .. } => 0,
        }
    }
    pub fn application(&self, kind: LayerKind) -> Option<Durations> {
        match self {
            Self::Constant(_) => None,
            Self::ByKind { dense, moe } => match kind {
                LayerKind::Dense => *dense,
                LayerKind::Moe => *moe,
            },
        }
    }
}

#[derive(Deserialize)]
struct Scenario {
    topology: Topology,
    workload: WorkloadTable,
}

#[derive(Deserialize)]
pub(super) struct Topology {
    pub category: String,
    pub spectrum_x: SpectrumXConfig,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WorkloadTable {
    template: Template,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum ScheduleKind {
    #[default]
    Serial,
    Overlap,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Template {
    kind: String,
    #[serde(default)]
    schedule: ScheduleKind,
    layers: Vec<LayerRange>,
    distinct_parameters: u64,
    routed_expert_parameters: u64,
    tp_replicas: Replicas,
    hidden: u64,
    vocab: u64,
    experts: u32,
    #[serde(default)]
    shared_experts: u32,
    top_k: u32,
    sequence_length: u64,
    micro_batch: u64,
    global_batch: u64,
    activation_bytes: u64,
    parameter_bytes: u64,
    gradient_bytes: u64,
    parallelism: Parallelism,
    optimizer: Optimizer,
    loss: Loss,
    #[serde(default)]
    compute_ns: Compute,
    expert_routing: Option<String>,
    imbalanced: Option<Imbalance>,
    transport: NativeTransport,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct NativeTransport {
    pub flow_type: String,
    pub priority: u8,
    // The literal-preserving rendering is read from the same parsed document.
    #[serde(rename = "traffic")]
    _traffic: serde::de::IgnoredAny,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Imbalance {
    pub seed: u64,
    pub zipf: u8,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Parallelism {
    tp: u32,
    ep: u32,
    pp: u32,
    dp: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Replicas {
    sum: u64,
    average: u64,
    other: u64,
}

#[derive(Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum GradientSyncProfile {
    #[default]
    MegatronDistributedOptimizer,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Optimizer {
    #[serde(default)]
    profile: GradientSyncProfile,
    model_dtype: String,
    loss_scaling: String,
    clip_grad: f64,
    step: String,
    check_success: bool,
    report_grad_norm: bool,
    log_zeros: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Loss {
    cross_entropy: String,
    per_token_normalization: bool,
}

pub(super) fn require<T: PartialEq + Debug>(
    field: &str,
    actual: T,
    expected: T,
) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!(
            "{field} = {actual:?} is unsupported; expected {expected:?}"
        ))
    }
}

pub(super) fn product(label: &str, factors: &[u64]) -> Result<u64, String> {
    factors
        .iter()
        .try_fold(1_u64, |p, &factor| p.checked_mul(factor))
        .ok_or_else(|| format!("{label} overflows u64"))
}

pub(super) fn quotient(value: u64, divisor: u64, field: &str) -> Result<u64, String> {
    if divisor != 0 && value.is_multiple_of(divisor) {
        Ok(value / divisor)
    } else {
        Err(format!(
            "{field} = {value} does not divide evenly into {divisor} shards"
        ))
    }
}

impl Template {
    fn check_profile(&self) -> Result<(), String> {
        let opt = &self.optimizer;
        require("kind", self.kind.as_str(), "moe_training")?;
        require("shared_experts", self.shared_experts, 0)?;
        require("optimizer.model_dtype", opt.model_dtype.as_str(), "bf16")?;
        require("optimizer.loss_scaling", opt.loss_scaling.as_str(), "none")?;
        require("optimizer.clip_grad", opt.clip_grad, 1.)?;
        require("optimizer.step", opt.step.as_str(), "steady")?;
        require("optimizer.check_success", opt.check_success, true)?;
        require("optimizer.report_grad_norm", opt.report_grad_norm, true)?;
        require("optimizer.log_zeros", opt.log_zeros, false)?;
        require(
            "loss.cross_entropy",
            self.loss.cross_entropy.as_str(),
            "unfused",
        )?;
        require(
            "loss.per_token_normalization",
            self.loss.per_token_normalization,
            false,
        )?;
        require("parameter_bytes", self.parameter_bytes, 2)?;
        if !matches!(self.activation_bytes, 1 | 2) {
            return Err(format!(
                "activation_bytes = {} must be 1 or 2",
                self.activation_bytes
            ));
        }
        if !matches!(self.gradient_bytes, 2 | 4) {
            return Err(format!(
                "gradient_bytes = {} must be 2 or 4",
                self.gradient_bytes
            ));
        }
        Ok(())
    }

    fn header(&self, rail: RailProfile) -> Result<Header, String> {
        let Parallelism { tp, ep, pp, dp } = self.parallelism;
        if self.schedule == ScheduleKind::Overlap && pp > 1 {
            return Err(format!(
                "UnsupportedOverlapPipelineParallelism: schedule = \"overlap\" requires parallelism.pp = 1, got {pp}"
            ));
        }
        require("parallelism.pp", pp, 1)?;
        if tp < 2 {
            return Err(format!("parallelism.tp = {tp} must be >= 2"));
        }
        // Model TP and expert TP use the same contiguous ranks on this profile.
        if !rail.gpus_per_server.is_multiple_of(tp) {
            return Err(format!(
                "UnsupportedCrossServerTemplateTp: TP{tp} groups must fit within each {}-GPU server",
                rail.gpus_per_server
            ));
        }
        if ep == 0 || dp == 0 || !dp.is_multiple_of(ep) {
            return Err(format!(
                "parallelism.ep = {ep} must divide positive parallelism.dp = {dp}"
            ));
        }
        let world = tp
            .checked_mul(dp)
            .ok_or("parallelism.tp × dp exceeds u32")?;
        require("topology.spectrum_x.gpus", rail.gpus, world)?;
        // All supported steps clip gradients. Even a single-channel norm ring must
        // carry at least one byte per rank after the approved forward clamp.
        if u64::from(world) > crate::workload::aicb::FP_CLAMP_BYTES {
            return Err(format!(
                "grad_norm_sum: the clamped control ring floors to zero over {world} ranks"
            ));
        }
        for (name, value) in [
            ("hidden", self.hidden),
            ("vocab", self.vocab),
            ("experts", u64::from(self.experts)),
            ("sequence_length", self.sequence_length),
            ("micro_batch", self.micro_batch),
            ("global_batch", self.global_batch),
            ("distinct_parameters", self.distinct_parameters),
        ] {
            if value == 0 {
                return Err(format!("{name} must be positive"));
            }
        }
        quotient(self.sequence_length, u64::from(tp), "sequence_length")?;
        if self.top_k == 0 || self.top_k > self.experts {
            return Err(format!(
                "top_k = {} must be between 1 and experts = {}",
                self.top_k, self.experts
            ));
        }
        if !self.experts.is_multiple_of(ep) {
            return Err(format!(
                "experts = {} must be divisible by parallelism.ep = {ep}",
                self.experts
            ));
        }
        let global_microbatch = product("micro_batch × dp", &[self.micro_batch, u64::from(dp)])?;
        let ga = quotient(self.global_batch, global_microbatch, "global_batch")?;
        let ga =
            u32::try_from(ga).map_err(|_| "global_batch produces more than u32 microbatches")?;
        let mut visits = 0_u32;
        for layer in &self.layers {
            if layer.count == 0 {
                return Err("layer count must be positive".into());
            }
            if layer.repeat == 0 {
                return Err("layer repeat must be positive".into());
            }
            layer
                .first
                .checked_add(layer.count)
                .ok_or("layer first + count exceeds u32")?;
            let length = layer
                .count
                .checked_mul(layer.repeat)
                .ok_or("layer count × repeat exceeds u32")?;
            visits = visits
                .checked_add(length)
                .ok_or("layer application count exceeds u32")?;
            if matches!(self.compute_ns, Compute::ByKind { .. })
                && self.compute_ns.application(layer.kind).is_none()
            {
                return Err(format!(
                    "compute_ns has no durations for {:?} layers",
                    layer.kind
                ));
            }
        }
        if visits == 0 {
            return Err("layers must contain at least one application".into());
        }
        // Each visited record takes at least one forward and two backward issue ticks.
        // Reject a timeline that cannot fit the executor clock.
        product(
            "layer applications × microbatches × issue ticks",
            &[u64::from(visits), u64::from(ga), 3],
        )?;
        Ok(Header {
            tp,
            ep,
            pp,
            ga,
            vpp: visits,
            all_gpus: world,
            pp_comm_bytes: 0,
        })
    }

    fn check_layer_kinds(&self) -> Result<(), String> {
        check_layer_kinds(&self.layers)
    }

    fn sizes(&self, tokens: u64) -> Result<Sizes, String> {
        let tp = u64::from(self.parallelism.tp);
        let ep = u64::from(self.parallelism.ep);
        let routed = self.routed_expert_parameters;
        let ordinary = self
            .distinct_parameters
            .checked_sub(routed)
            .ok_or("routed_expert_parameters exceeds distinct_parameters")?;
        let replicas = self
            .tp_replicas
            .sum
            .checked_add(self.tp_replicas.average)
            .and_then(|n| n.checked_add(self.tp_replicas.other))
            .ok_or("tp_replicas total exceeds u64")?;
        let sharded = ordinary
            .checked_sub(replicas)
            .ok_or("tp_replicas exceeds non-routed parameters")?;
        let expert = quotient(routed, tp * ep, "routed_expert_parameters")?;
        let dense = quotient(sharded, tp, "non-replicated ordinary parameters")? + replicas;
        let activation = product("activation", &[self.activation_bytes, tokens, self.hidden])?;
        let expert_tp = product("expert TP activation", &[activation, u64::from(self.top_k)])?;
        // Each selected expert receives one BF16 router probability per token copy.
        let router_probs_tp = product(
            "router probability bytes",
            &[2, tokens, u64::from(self.top_k)],
        )?;
        Ok(Sizes {
            activation,
            metadata: product("count metadata", &[8, u64::from(self.experts), tp, ep])?,
            expert_tp,
            dispatch: quotient(expert_tp, tp, "dispatch bytes")?,
            router_probs_tp,
            router_probs_ep: quotient(router_probs_tp, tp, "EP router probability bytes")?,
            embedding: product(
                "embedding weights",
                &[self.parameter_bytes, self.vocab, self.hidden],
            )?,
            loss: product("cross-entropy bytes", &[4, tokens])?,
            dense_rs: product("ordinary gradient bytes", &[self.gradient_bytes, dense])?,
            dense_ag: product("ordinary parameter bytes", &[self.parameter_bytes, dense])?,
            expert_rs: product("expert gradient bytes", &[self.gradient_bytes, expert])?,
            expert_ag: product("expert parameter bytes", &[self.parameter_bytes, expert])?,
            tp_sum: product(
                "TP SUM gradient bytes",
                &[self.gradient_bytes, self.tp_replicas.sum],
            )?,
            tp_average: product(
                "TP AVG gradient bytes",
                &[self.gradient_bytes, self.tp_replicas.average],
            )?,
        })
    }

    fn routing(&self, tokens: u64) -> Result<ExpertRouting, String> {
        match (
            self.expert_routing.as_deref().unwrap_or("uniform"),
            &self.imbalanced,
        ) {
            ("uniform", None) => Ok(ExpertRouting::Uniform),
            ("imbalanced", Some(params)) => {
                if params.zipf > 1 {
                    return Err(format!("imbalanced.zipf = {} must be 0 or 1", params.zipf));
                }
                Ok(ExpertRouting::Imbalanced(ImbalanceParams {
                    seed: params.seed,
                    experts: self.experts,
                    topk: self.top_k,
                    tokens_per_rank: quotient(
                        tokens,
                        u64::from(self.parallelism.tp),
                        "tokens per TP rank",
                    )?,
                    zipf: params.zipf,
                }))
            }
            ("imbalanced", None) => {
                Err("expert_routing = imbalanced requires an imbalanced table".into())
            }
            ("uniform", Some(_)) => {
                Err("an imbalanced table requires expert_routing = imbalanced".into())
            }
            (other, _) => Err(format!("unknown expert_routing = {other}")),
        }
    }
}

pub(super) fn check_layer_kinds(layers: &[LayerRange]) -> Result<(), String> {
    // Check intersections using only the input ranges, even when a range repeats billions
    // of times. The header has already checked the end and the total number of visits.
    let mut ordered: Vec<_> = layers.iter().collect();
    ordered.sort_unstable_by_key(|layer| layer.first);
    let (mut dense_end, mut moe_end) = (0, 0);
    for layer in ordered {
        let (end, other_end) = match layer.kind {
            LayerKind::Dense => (&mut dense_end, moe_end),
            LayerKind::Moe => (&mut moe_end, dense_end),
        };
        if layer.first < other_end {
            return Err(format!("layer {} has conflicting kinds", layer.first));
        }
        *end = (*end).max(layer.first + layer.count);
    }
    Ok(())
}

// Re-root each traffic field as its own TOML assignment. Keep scalar lexemes (including the
// exact decimal) and emit nested values inline, as required by the collective traffic parser.
fn render_value(text: &str, value: &toml::Spanned<DeValue<'_>>, output: &mut String) {
    if let DeValue::Table(table) = value.get_ref() {
        output.push('{');
        for (i, (key, child)) in table.iter().enumerate() {
            if i != 0 {
                output.push_str(", ");
            }
            output.push_str(&text[key.span()]);
            output.push_str(" = ");
            render_value(text, child, output);
        }
        output.push('}');
    } else {
        output.push_str(&text[value.span()]);
    }
}

pub(super) fn parse(text: &str) -> Result<Parsed, String> {
    let doc = DeTable::parse(text).map_err(|err| err.to_string())?;
    let template = doc
        .get_ref()
        .get("workload")
        .ok_or("missing [workload]")?
        .get_ref()
        .get("template")
        .ok_or("missing template template table")?;
    let mut node = template;
    for key in ["transport", "traffic"] {
        node = node
            .get_ref()
            .get(key)
            .ok_or_else(|| format!("missing template {key} table"))?;
    }
    let mut traffic = String::new();
    for (key, val) in node
        .get_ref()
        .as_table()
        .ok_or("transport.traffic must be a table")?
    {
        traffic.push_str(&text[key.span()]);
        traffic.push_str(" = ");
        render_value(text, val, &mut traffic);
        traffic.push('\n');
    }
    if let Some(kind) = template
        .get_ref()
        .get("kind")
        .and_then(|value| match value.get_ref() {
            DeValue::String(kind) => Some(kind.as_ref()),
            _ => None,
        })
    {
        if kind == "moe_inference" {
            return super::inference::parse(doc, traffic).map(Parsed::Inference);
        }
        if kind != "moe_training" {
            return Err(format!(
                "kind = {kind:?} is unsupported; expected \"moe_training\" or \"moe_inference\""
            ));
        }
    }
    let input =
        Scenario::deserialize(toml::de::Deserializer::from(doc)).map_err(|err| err.to_string())?;
    let t = input.workload.template;
    t.check_profile()?;
    require(
        "topology.category",
        input.topology.category.as_str(),
        "SpectrumX",
    )?;
    let rail = RailTopology::new(&input.topology.spectrum_x)
        .map_err(|err| err.to_string())?
        .profile();
    let header = t.header(rail)?;
    let tokens = product(
        "micro_batch × sequence_length",
        &[t.micro_batch, t.sequence_length],
    )?;
    let sizes = t.sizes(tokens)?;
    let routing = t.routing(tokens)?;
    if matches!(routing, ExpertRouting::Uniform)
        && header.ep > 1
        && t.layers.iter().any(|layer| layer.kind == LayerKind::Moe)
    {
        let peers = u64::from(header.ep);
        // The BF16 probabilities count the same copies as the unclamped activations
        // in both directions. Forward activations can also be padded to 4 KiB.
        for (bytes, width) in [
            (sizes.router_probs_ep, 2),
            (
                sizes.dispatch.max(crate::workload::aicb::FP_CLAMP_BYTES),
                t.hidden * t.activation_bytes,
            ),
        ] {
            if !bytes.is_multiple_of(peers) || !(bytes / peers).is_multiple_of(width) {
                return Err(format!(
                    "UnsupportedFractionalUniformEpCopy: {bytes} bytes per source across {peers} EP ranks must split into whole {width}-byte copies"
                ));
            }
        }
    }
    let mtu = workload_transport_mtu(&t.transport.flow_type, t.transport.priority, &traffic)
        .map_err(|err| err.to_string())?;
    t.check_layer_kinds()?;
    Ok(Parsed::Training(Config {
        header,
        layers: t.layers,
        rail,
        sizes,
        routing,
        mtu,
        compute: t.compute_ns,
        transport: Transport {
            flow_type: t.transport.flow_type,
            priority: t.transport.priority,
            traffic,
        },
        activation_bytes: t.activation_bytes,
        gradient_bytes: t.gradient_bytes,
        gradient_sync_profile: t.optimizer.profile,
        schedule: t.schedule,
    }))
}
