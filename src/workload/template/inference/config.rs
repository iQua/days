//! Parse and validate a `kind = "moe_inference"` template scenario from the already-parsed TOML.

use serde::Deserialize;
use toml::de::DeTable;

use crate::{
    scenario::{
        workload::{Operation, Transport},
        workload_transport_mtu,
    },
    topos::rail::RailTopology,
};

use super::super::config::{
    Imbalance, LayerKind, LayerRange, NativeTransport, Topology, applications, check_layer_kinds,
    product, quotient, require,
};

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PhaseCompute {
    #[serde(default)]
    pub dense: u64,
    #[serde(default)]
    pub attention_router: u64,
    #[serde(default)]
    pub expert: u64,
    #[serde(default)]
    pub combine: u64,
    #[serde(default, rename = "final")]
    pub final_ns: u64,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Compute {
    prefill: PhaseCompute,
    decode: Option<PhaseCompute>,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Parallelism {
    tp: u32,
    ep: u32,
}

#[derive(Deserialize)]
struct Scenario {
    topology: Topology,
    workload: WorkloadTable,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WorkloadTable {
    template: Template,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Template {
    kind: String,
    batch: u64,
    prompt_length: u64,
    decode_steps: u64,
    hidden: u64,
    experts: u32,
    top_k: u32,
    activation_bytes: u64,
    parallelism: Parallelism,
    expert_routing: Option<String>,
    imbalanced: Option<Imbalance>,
    layers: Vec<LayerRange>,
    compute_ns: Compute,
    transport: NativeTransport,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Routing {
    Uniform,
    Imbalanced { seed: u64, zipf: u8 },
}

#[derive(Clone, Copy, Debug)]
pub(super) struct PhaseSpec {
    pub tokens_per_rank: u64,
    pub dispatch_bytes: u64,
    pub compute: PhaseCompute,
}

pub(in crate::workload::template) struct Config {
    pub(super) ep: u32,
    pub(super) gpus_per_server: u32,
    pub(super) experts: u32,
    pub(super) top_k: u32,
    pub(super) copy_width: u64,
    pub(super) activation_bytes: u64,
    pub(super) decode_steps: u64,
    pub(super) total_ops: usize,
    layers: Vec<LayerRange>,
    pub(super) prefill: PhaseSpec,
    pub(super) decode: Option<PhaseSpec>,
    pub(super) routing: Routing,
    pub(super) transport: Transport,
}

impl Config {
    pub(super) fn applications(&self) -> impl DoubleEndedIterator<Item = (usize, LayerKind)> + '_ {
        applications(&self.layers)
    }
}

fn check_uniform_whole_copies(
    phase: &str,
    copies: u64,
    bytes: u64,
    ep: u32,
    copy_width: u64,
) -> Result<(), String> {
    let peers = u64::from(ep);
    if !copies.is_multiple_of(peers) {
        return Err(format!(
            "UnsupportedFractionalUniformEpCopy: {phase} routes {copies} copies ({bytes} bytes) per source across {peers} EP ranks, which does not split into whole {copy_width}-byte copies"
        ));
    }
    Ok(())
}

fn phase_sizes(
    phase: &str,
    tokens_per_rank: u64,
    top_k: u32,
    copy_width: u64,
    ep: u32,
) -> Result<(u64, u64), String> {
    let copies = product(
        &format!("{phase} copies per rank"),
        &[tokens_per_rank, u64::from(top_k)],
    )?;
    let dispatch_bytes = product(&format!("{phase} dispatch bytes"), &[copies, copy_width])?;
    product(
        &format!("{phase} logical group bytes"),
        &[dispatch_bytes, u64::from(ep)],
    )?;
    Ok((copies, dispatch_bytes))
}

fn check_phase_compute(
    phase: &str,
    c: PhaseCompute,
    layers: &[LayerRange],
    dense_visits: u64,
    moe_visits: u64,
) -> Result<u64, String> {
    let overflow = || format!("compute_ns.{phase} compute duration overflows u64");
    let dense_total = dense_visits.checked_mul(c.dense).ok_or_else(overflow)?;
    let moe_per_app = c
        .attention_router
        .checked_add(c.expert)
        .and_then(|v| v.checked_add(c.combine))
        .ok_or_else(overflow)?;
    let moe_total = moe_visits.checked_mul(moe_per_app).ok_or_else(overflow)?;
    let phase_total = dense_total
        .checked_add(moe_total)
        .and_then(|v| v.checked_add(c.final_ns))
        .ok_or_else(overflow)?;

    if moe_visits == 0 {
        if phase_total == 0 {
            return Err(format!(
                "compute_ns.{phase} total phase compute duration must be positive"
            ));
        }
        return Ok(phase_total);
    }

    if c.expert == 0 {
        return Err(format!(
            "compute_ns.{phase}.expert must be positive for MoE layers"
        ));
    }
    let mut pending = 0_u64;
    for layer in layers {
        let reps = u64::from(layer.count) * u64::from(layer.repeat);
        match layer.kind {
            LayerKind::Dense => {
                let add = reps.checked_mul(c.dense).ok_or_else(overflow)?;
                pending = pending.checked_add(add).ok_or_else(overflow)?;
            }
            LayerKind::Moe => {
                let first_pre = pending
                    .checked_add(c.attention_router)
                    .ok_or_else(overflow)?;
                if first_pre == 0 {
                    return Err(format!(
                        "compute_ns.{phase} pre-dispatch compute duration must be positive"
                    ));
                }
                if reps > 1 {
                    let adjacent_pre = c
                        .combine
                        .checked_add(c.attention_router)
                        .ok_or_else(overflow)?;
                    if adjacent_pre == 0 {
                        return Err(format!(
                            "compute_ns.{phase} between-layer compute duration must be positive"
                        ));
                    }
                }
                pending = c.combine;
            }
        }
    }
    let final_marker = pending.checked_add(c.final_ns).ok_or_else(overflow)?;
    if final_marker == 0 {
        return Err(format!(
            "compute_ns.{phase} terminal phase marker compute duration must be positive"
        ));
    }
    Ok(phase_total)
}

pub(in crate::workload::template) fn parse(
    doc: toml::Spanned<DeTable<'_>>,
    traffic: String,
) -> Result<Config, String> {
    let input =
        Scenario::deserialize(toml::de::Deserializer::from(doc)).map_err(|err| err.to_string())?;
    let t = input.workload.template;
    require("kind", t.kind.as_str(), "moe_inference")?;
    require(
        "topology.category",
        input.topology.category.as_str(),
        "SpectrumX",
    )?;
    let rail = RailTopology::new(&input.topology.spectrum_x)
        .map_err(|err| err.to_string())?
        .profile();

    let Parallelism { tp, ep } = t.parallelism;
    if tp == 0 {
        return Err("parallelism.tp = 0 is unsupported for moe_inference; expected 1".into());
    }
    if !rail.gpus_per_server.is_multiple_of(tp) {
        return Err(format!(
            "UnsupportedCrossServerTemplateTp: TP{tp} groups must fit within each {}-GPU server",
            rail.gpus_per_server
        ));
    }
    if tp != 1 {
        return Err(format!(
            "parallelism.tp = {tp} is unsupported for moe_inference; expected 1"
        ));
    }
    if ep < 2 {
        return Err(format!(
            "parallelism.ep = {ep} must be >= 2 for moe_inference"
        ));
    }
    require("topology.spectrum_x.gpus", rail.gpus, ep)?;

    for (name, value) in [
        ("batch", t.batch),
        ("prompt_length", t.prompt_length),
        ("hidden", t.hidden),
        ("activation_bytes", t.activation_bytes),
        ("experts", u64::from(t.experts)),
    ] {
        if value == 0 {
            return Err(format!("{name} must be positive"));
        }
    }
    if t.top_k == 0 || t.top_k > t.experts {
        return Err(format!(
            "top_k = {} must be between 1 and experts = {}",
            t.top_k, t.experts
        ));
    }
    if !t.experts.is_multiple_of(ep) {
        return Err(format!(
            "experts = {} must be divisible by parallelism.ep = {ep}",
            t.experts
        ));
    }
    let reqs_per_rank = quotient(t.batch, u64::from(ep), "batch")?;

    let mut visits = 0_u32;
    let mut dense_visits = 0_u64;
    let mut moe_visits = 0_u64;
    for layer in &t.layers {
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
        match layer.kind {
            LayerKind::Dense => dense_visits += u64::from(length),
            LayerKind::Moe => moe_visits += u64::from(length),
        }
    }
    if visits == 0 {
        return Err("layers must contain at least one application".into());
    }
    check_layer_kinds(&t.layers)?;

    let passes = t
        .decode_steps
        .checked_add(1)
        .ok_or("decode_steps + 1 overflows u64")?;
    product("layer applications × phases", &[u64::from(visits), passes])?;
    let exchanges = product("MoE exchanges across phases", &[moe_visits, passes, 2])?;
    if exchanges > u64::from(u32::MAX) {
        return Err(format!(
            "MoE exchanges across phases ({exchanges}) exceed the u32 issue_ordinal limit ({})",
            u32::MAX
        ));
    }
    let ops_per_phase = moe_visits
        .checked_mul(4)
        .and_then(|v| v.checked_add(1))
        .ok_or("workload operations per phase overflows u64")?;
    let total_ops = product(
        "workload operations across phases",
        &[ops_per_phase, passes],
    )?;
    let total_ops_usize = usize::try_from(total_ops).map_err(|_| {
        format!("workload operation count ({total_ops}) exceeds platform index domain")
    })?;
    if total_ops_usize
        .checked_mul(std::mem::size_of::<Operation>())
        .is_none_or(|bytes| bytes > isize::MAX as usize)
    {
        return Err(format!(
            "workload operation count ({total_ops}) exceeds vector capacity bounds"
        ));
    }

    let copy_width = product("hidden × activation_bytes", &[t.hidden, t.activation_bytes])?;
    let prefill_tokens_per_rank =
        product("prefill tokens per rank", &[reqs_per_rank, t.prompt_length])?;
    let (prefill_copies, prefill_dispatch_bytes) =
        phase_sizes("prefill", prefill_tokens_per_rank, t.top_k, copy_width, ep)?;

    let routing = match (
        t.expert_routing.as_deref().unwrap_or("uniform"),
        &t.imbalanced,
    ) {
        ("uniform", None) => Routing::Uniform,
        ("imbalanced", Some(params)) => {
            if params.zipf > 1 {
                return Err(format!("imbalanced.zipf = {} must be 0 or 1", params.zipf));
            }
            Routing::Imbalanced {
                seed: params.seed,
                zipf: params.zipf,
            }
        }
        ("imbalanced", None) => {
            return Err("expert_routing = imbalanced requires an imbalanced table".into());
        }
        ("uniform", Some(_)) => {
            return Err("an imbalanced table requires expert_routing = imbalanced".into());
        }
        (other, _) => return Err(format!("unknown expert_routing = {other}")),
    };

    if matches!(routing, Routing::Uniform) && moe_visits > 0 {
        check_uniform_whole_copies(
            "prefill",
            prefill_copies,
            prefill_dispatch_bytes,
            ep,
            copy_width,
        )?;
    }
    let prefill_total_ns = check_phase_compute(
        "prefill",
        t.compute_ns.prefill,
        &t.layers,
        dense_visits,
        moe_visits,
    )?;

    let decode = if t.decode_steps > 0 {
        let decode_compute = t
            .compute_ns
            .decode
            .ok_or("compute_ns.decode is required when decode_steps > 0")?;
        let (decode_copies, decode_dispatch_bytes) =
            phase_sizes("decode", reqs_per_rank, t.top_k, copy_width, ep)?;
        if matches!(routing, Routing::Uniform) && moe_visits > 0 {
            check_uniform_whole_copies(
                "decode",
                decode_copies,
                decode_dispatch_bytes,
                ep,
                copy_width,
            )?;
        }
        let decode_total_ns = check_phase_compute(
            "decode",
            decode_compute,
            &t.layers,
            dense_visits,
            moe_visits,
        )?;
        let all_decode_ns = decode_total_ns
            .checked_mul(t.decode_steps)
            .ok_or("total decode compute duration overflows u64")?;
        prefill_total_ns
            .checked_add(all_decode_ns)
            .ok_or("total compute duration across phases overflows u64")?;
        Some(PhaseSpec {
            tokens_per_rank: reqs_per_rank,
            dispatch_bytes: decode_dispatch_bytes,
            compute: decode_compute,
        })
    } else {
        None
    };

    workload_transport_mtu(&t.transport.flow_type, t.transport.priority, &traffic)
        .map_err(|err| err.to_string())?;

    Ok(Config {
        ep,
        gpus_per_server: rail.gpus_per_server,
        experts: t.experts,
        top_k: t.top_k,
        copy_width,
        activation_bytes: t.activation_bytes,
        decode_steps: t.decode_steps,
        total_ops: total_ops_usize,
        layers: t.layers,
        prefill: PhaseSpec {
            tokens_per_rank: prefill_tokens_per_rank,
            dispatch_bytes: prefill_dispatch_bytes,
            compute: t.compute_ns.prefill,
        },
        decode,
        routing,
        transport: Transport {
            flow_type: t.transport.flow_type,
            priority: t.transport.priority,
            traffic,
        },
    })
}
