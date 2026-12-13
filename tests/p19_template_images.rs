//! Physical serial oracle. Replay the *parsed AICB columns* with their issue delays, replacing
//! only the documented Megatron differences. Compare the whole compiled image, including routes,
//! fused compute, reverse traffic and dependencies. No native planner data feeds the reference.
#[path = "support/p19_template.rs"]
mod fixture;

use std::fs;
use std::io::{self, BufReader, BufWriter, Read, Seek, Write};

use days::scenario::collective_shapes::{RoutingSkew, SeededAllToAll, simai_ring_channels};
use days::scenario::workload::{Algorithm as Wire, Collective, Operation, OperationKind, Workload};
use days::scenario::{compile_config, compile_config_with_workload};
use days::topos::rail::{RailTopology, ServerLocality};
use days::topos::route::RouteWorkers;
use days::workload::aicb::{
    self, Algorithm, Column, ColumnEntry, Comm, Fidelity, GroupKind, Groups, PreparedScenario,
    Record, Trace,
};

struct Reference {
    ir: Workload,
    groups: Groups,
    world: Vec<u64>,
    locality: ServerLocality,
    mtu: u64,
    delay: u64,
    rank_delay: Vec<u64>,
    receipts: std::collections::BTreeMap<u64, fixture::DispatchReceipts>,
    after: Vec<usize>,
    ordinal: u64,
    routing: aicb::ExpertRouting,
}

impl Reference {
    fn new(header: &aicb::Header, oracle: &PreparedScenario) -> Self {
        let table: toml::Table = toml::from_str(&oracle.text).unwrap();
        let config = table["topology"]["spectrum_x"].clone().try_into().unwrap();
        let rail = RailTopology::new(&config).unwrap().profile();
        Self {
            ir: Workload {
                transports: oracle.workload.transports.clone(),
                ..Workload::default()
            },
            groups: aicb::form_groups(header, Fidelity::Megatron, rail.gpus_per_server).unwrap(),
            world: (0..u64::from(header.all_gpus)).collect(),
            locality: ServerLocality::new(rail),
            mtu: oracle.manifest.mtu_bytes,
            delay: 0,
            rank_delay: Vec::new(),
            receipts: fixture::dispatch_receipts(&oracle.workload, header.all_gpus as usize),
            after: Vec::new(),
            ordinal: 0,
            routing: oracle.manifest.expert_routing,
        }
    }

    fn push(&mut self, ranks: &[u64], kind: OperationKind, after: Vec<usize>) -> usize {
        let group = self
            .ir
            .groups
            .iter()
            .position(|g| g == ranks)
            .unwrap_or_else(|| {
                self.ir.groups.push(ranks.to_vec());
                self.ir.groups.len() - 1
            });
        let id = self.ir.operations.len();
        self.ir.operations.push(Operation {
            group,
            after,
            stream: 0,
            kind,
        });
        id
    }

    fn collective(&mut self, family: &[Vec<u64>], algorithm: Algorithm, bytes: u64, control: bool) {
        self.routed_collective(family, algorithm, bytes, control, None);
    }

    fn routed_collective(
        &mut self,
        family: &[Vec<u64>],
        algorithm: Algorithm,
        bytes: u64,
        control: bool,
        matrix: Option<(u64, bool)>,
    ) {
        let Some(first) = family.first() else { return };
        let n = first.len() as u64;
        let per_server = u64::from(self.locality.profile().gpus_per_server);
        let local = first
            .iter()
            .all(|rank| rank / per_server == first[0] / per_server);
        let ring = algorithm != Algorithm::AllToAll;
        let ordinary_channels = first
            .iter()
            .filter(|r| **r / per_server == first[0] / per_server)
            .count();
        let fallback = control && bytes / n / ordinary_channels as u64 == 0;
        let channels = if ring && !fallback {
            ordinary_channels as u64
        } else {
            1
        };
        let message = bytes / n / channels;
        assert!(message > 0);
        let seeded = matches!(self.routing, aicb::ExpertRouting::Imbalanced(_)) && matrix.is_some();
        if local && !seeded {
            let steps = match algorithm {
                Algorithm::AllReduce => 2 * (n - 1),
                Algorithm::AllToAll => 1,
                _ => n - 1,
            };
            let port_concurrency = if algorithm == Algorithm::AllToAll {
                n - 1
            } else {
                channels
            };
            self.delay += self
                .locality
                .single_server_collective_delay_ns(steps, message, port_concurrency, self.mtu)
                .unwrap();
            return;
        }
        let world = self.world.clone();
        let prior = std::mem::take(&mut self.after);
        assert!(
            self.delay > 0,
            "cross-host operation needs a positive compute predecessor"
        );
        let compute = if self.rank_delay.is_empty() {
            vec![self.push(
                &world,
                OperationKind::Compute {
                    duration_ns: self.delay,
                },
                prior,
            )]
        } else {
            let durations = std::mem::take(&mut self.rank_delay);
            world
                .iter()
                .zip(durations)
                .map(|(&rank, extra)| {
                    let after = prior
                        .iter()
                        .copied()
                        .filter(|&op| self.ir.groups[self.ir.operations[op].group].contains(&rank))
                        .collect();
                    self.push(
                        &[rank],
                        OperationKind::Compute {
                            duration_ns: self.delay + extra,
                        },
                        after,
                    )
                })
                .collect()
        };
        self.delay = 0;
        let wire = match algorithm {
            Algorithm::AllReduce => Wire::AllReduce,
            Algorithm::AllToAll => Wire::AllToAll,
            Algorithm::AllGather => Wire::AllGather,
            Algorithm::ReduceScatter => Wire::ReduceScatter,
        };
        for (index, ranks) in family.iter().enumerate() {
            let seeded = match (self.routing, matrix) {
                (aicb::ExpertRouting::Imbalanced(p), Some((matrix, transpose))) => {
                    Some(SeededAllToAll {
                        seed: p.seed,
                        matrix,
                        group: index as u64,
                        transpose,
                        experts: u64::from(p.experts),
                        topk: u64::from(p.topk),
                        tokens: p.tokens_per_rank,
                        bytes_per_copy: bytes / (p.tokens_per_rank * u64::from(p.topk)),
                        skew: if p.zipf == 0 {
                            RoutingSkew::Uniform
                        } else {
                            RoutingSkew::Zipf1
                        },
                    })
                }
                _ => None,
            };
            let channels = (ring && !fallback)
                .then(|| simai_ring_channels(ranks, |r| r / per_server).unwrap());
            let op = self.push(
                ranks,
                OperationKind::Collective(Collective {
                    algorithm: wire,
                    bytes,
                    transport: 0,
                    channels,
                    uniform_floor: seeded.is_none(),
                    seeded,
                    issue_ordinal: Some(self.ordinal),
                }),
                if compute.len() == 1 {
                    compute.clone()
                } else {
                    ranks.iter().map(|&r| compute[r as usize]).collect()
                },
            );
            self.after.push(op);
        }
        self.ordinal += 1;
    }

    fn family(&self, kind: GroupKind) -> Vec<Vec<u64>> {
        self.groups
            .family(kind)
            .groups()
            .map(|ranks| ranks.iter().copied().map(u64::from).collect())
            .collect()
    }

    // A local uneven TP step sends all locally received copies from this rank's
    // NVLink port, including assignments to experts on the source itself. The final
    // packet is bounded by the largest of the rank's TP-channel chunks.
    fn expert_delay(&mut self, matrix: u64, width: u64) {
        let copies = &self.receipts[&matrix].copies;
        let tp = u64::from(self.groups.tp.group_size());
        let rail = self.locality.profile();
        let serialization = |bytes: u64| (bytes * 8 * 1_000_000_000).div_ceil(rail.nvlink_rate_bps);
        self.rank_delay.resize(copies.len(), 0);
        for (delay, &count) in self.rank_delay.iter_mut().zip(copies) {
            let bytes = count * width;
            if bytes > 0 {
                let final_packet = bytes.div_ceil(tp).min(self.mtu);
                *delay += (tp - 1)
                    * (2 * rail.nvlink_delay_ns
                        + serialization(bytes)
                        + serialization(final_packet));
            }
        }
    }

    // Some(E) replaces the fixture's counting gather and gives CE its actual FP32 vector size.
    fn column(
        &mut self,
        record: &Record,
        column: Column,
        experts: Option<u64>,
        tp_ep: usize,
        matrix: Option<(u64, bool)>,
        expert_visit: Option<u64>,
    ) {
        let entry = record.column(column);
        self.delay += entry.compute_ns;
        if let Some(comm) = entry.comm {
            let mut bytes = entry.size_bytes;
            let count = record.name == "mlp_moelayer" && record.input_gradient.comm.is_none();
            let family = if let Some(e) = experts.filter(|_| count) {
                bytes = 8 * e * tp_ep as u64;
                self.world
                    .chunks_exact(tp_ep)
                    .map(<[u64]>::to_vec)
                    .collect()
            } else {
                if column == Column::Forward
                    && !(experts.is_some() && record.name.starts_with("cross_entropy"))
                {
                    bytes = bytes.max(4096);
                }
                self.family(comm.group)
            };
            if let Some(visit) = expert_visit {
                self.expert_delay(visit, self.receipts[&visit].bytes_per_copy);
            } else {
                self.routed_collective(&family, comm.algorithm, bytes, false, matrix);
            }
            self.delay += record.process_time_ns;
        }
        self.delay += 1;
    }

    fn body(
        &mut self,
        records: &[&Record],
        experts: Option<u64>,
        tp_ep: usize,
        batch: usize,
        ep_probability_bytes: u64,
    ) {
        // Annotate the actual fixture EP dispatch/combine rows with their unchanged seeded
        // routing key. Router probability calls immediately follow activation dispatch and
        // expert-input gather in forward. Their adjoints precede those rows in backward.
        let ep_calls = records
            .iter()
            .filter(|r| {
                r.forward
                    .comm
                    .is_some_and(|c| c.group == GroupKind::Ep && c.algorithm == Algorithm::AllToAll)
            })
            .count();
        assert_eq!(ep_calls % 2, 0);
        let mut ep_index = 0;
        let mut ordered = Vec::new();
        for &r in records {
            let mut matrix = None;
            let mut probability = None;
            if experts.is_some() && r.name == "mlp_moelayer" {
                match r.forward.comm.unwrap().algorithm {
                    Algorithm::AllToAll => {
                        let visit = (batch * (ep_calls / 2) + ep_index / 2) as u64;
                        let combine = ep_index % 2 != 0;
                        matrix = Some((visit, combine));
                        if !combine {
                            probability = Some(GroupKind::Ep);
                        }
                        ep_index += 1;
                    }
                    Algorithm::AllGather if r.input_gradient.comm.is_some() => {
                        probability = Some(GroupKind::Tp);
                    }
                    _ => {}
                }
            }
            let expert_visit = (r.name == "mlp_moelayer"
                && matrix.is_none()
                && r.input_gradient.comm.is_some()
                && !self.receipts.is_empty())
            .then(|| (batch * (ep_calls / 2) + ep_index / 2) as u64);
            ordered.push((r, matrix, probability, expert_visit));
        }
        for forward in [true, false] {
            for index in 0..ordered.len() {
                let (r, matrix, probability, expert_visit) = ordered[if forward {
                    index
                } else {
                    ordered.len() - 1 - index
                }];
                let matrix = matrix
                    .map(|(key, transposed)| (key, if forward { transposed } else { !transposed }));
                let probs = |reference: &mut Self| {
                    if let Some(group) = probability {
                        let (algorithm, bytes, seed) = if group == GroupKind::Ep {
                            (Algorithm::AllToAll, ep_probability_bytes, matrix)
                        } else {
                            (
                                if forward {
                                    Algorithm::AllGather
                                } else {
                                    Algorithm::ReduceScatter
                                },
                                ep_probability_bytes * u64::from(reference.groups.tp.group_size()),
                                None,
                            )
                        };
                        if let Some(visit) = expert_visit {
                            assert_eq!(group, GroupKind::Tp);
                            reference.expert_delay(visit, 2);
                        } else {
                            reference.routed_collective(
                                &reference.family(group),
                                algorithm,
                                bytes,
                                false,
                                seed,
                            );
                        }
                        reference.delay += 101; // zero model compute, one process and issue tick
                    }
                };
                if forward {
                    self.column(r, Column::Forward, experts, tp_ep, matrix, expert_visit);
                    probs(self);
                } else {
                    probs(self);
                    self.column(
                        r,
                        Column::InputGradient,
                        experts,
                        tp_ep,
                        matrix,
                        expert_visit,
                    );
                    assert!(
                        r.weight_gradient.comm.is_none(),
                        "unexpected application WG"
                    );
                    self.column(r, Column::WeightGradient, experts, tp_ep, None, None);
                }
            }
        }
    }
}

// Append the steady update on a single serial stream. Each update collective is a forward-shaped
// control record with zero model compute, the oracle's 100 ns post-collective delay and 1 ns issue.
// Each optimizer child uses one local update tick before it gathers the shared model chunk.
fn expected(trace: &Trace, oracle: &PreparedScenario, config: &str) -> Workload {
    let table: toml::Table = toml::from_str(config).unwrap();
    let t = &table["workload"]["template"];
    let get = |name: &str| u64::try_from(t[name].as_integer().unwrap()).unwrap();
    // For a dense PP2 trace the same stage-local body runs on both TP domains of native PP1.
    let native_header = aicb::Header {
        pp: 1,
        pp_comm_bytes: 0,
        ..trace.header
    };
    let mut r = Reference::new(&native_header, oracle);
    let ce: Vec<_> = trace
        .records
        .iter()
        .filter(|op| op.name.starts_with("cross_entropy"))
        .collect();
    assert_eq!(ce.len(), 3);
    let mut records = Vec::new();
    for op in &trace.records {
        if op.name.contains("grad_norm")
            || op.name.starts_with("optimizer")
            || op.name.starts_with("cross_entropy")
        {
            continue;
        }
        records.push(op);
        if op.name == "embedding_norm" {
            records.extend_from_slice(&ce);
        }
    }
    let h = trace.header;
    let tp = u64::from(h.tp);
    let joint = tp * u64::from(h.ep);
    let probabilities = 2 * get("micro_batch") * get("sequence_length") * get("top_k") / tp;
    // Unlike AICB's full forward pass followed by reverse traversal, native PP1 runs
    // a complete microbatch before beginning the next one.
    let mut batches = 0;
    for (batch, block) in records
        .split_inclusive(|r| r.name == "cross_entropy3")
        .enumerate()
    {
        assert_eq!(block.first().unwrap().name, "embedding_layer");
        assert_eq!(block.last().unwrap().name, "cross_entropy3");
        r.body(
            block,
            Some(get("experts")),
            joint as usize,
            batch,
            probabilities,
        );
        batches += 1;
    }
    assert_eq!(batches, h.ga as usize);
    let replica = &t["tp_replicas"];
    let u = ["sum", "average", "other"]
        .map(|key| u64::try_from(replica[key].as_integer().unwrap()).unwrap());
    let experts = get("routed_expert_parameters");
    let ordinary =
        (get("distinct_parameters") - experts - u.iter().sum::<u64>()) / tp + u.iter().sum::<u64>();
    let buckets = if h.ep == 1 {
        [
            (GroupKind::Dp, ordinary + experts / tp),
            (GroupKind::DpEp, 0),
        ]
    } else {
        [
            (GroupKind::Dp, ordinary),
            (GroupKind::DpEp, experts / joint),
        ]
    };
    let issue = |r: &mut Reference, group: Option<GroupKind>, algorithm, bytes, control| {
        let ranks = group.map_or_else(|| vec![r.world.clone()], |kind| r.family(kind));
        if bytes != 0 && !ranks.is_empty() {
            r.collective(&ranks, algorithm, bytes, control);
            r.delay += 101;
        }
    };
    for (group, elements) in buckets {
        issue(
            &mut r,
            Some(group),
            Algorithm::ReduceScatter,
            elements * get("gradient_bytes"),
            false,
        );
    }
    for elements in &u[..2] {
        issue(
            &mut r,
            Some(GroupKind::Tp),
            Algorithm::AllReduce,
            elements * get("gradient_bytes"),
            false,
        );
    }
    issue(&mut r, None, Algorithm::AllReduce, 4096, true); // rerun vote
    issue(&mut r, None, Algorithm::AllReduce, 4096, true); // norm
    // Each child updates its own weights, then synchronously gathers every
    // bucket on the shared model chunk (Megatron 4753ce86, ChainedOptimizer._step).
    let children = if h.ep > 1 && experts > 0 { 2 } else { 1 };
    for _ in 0..children {
        r.delay += 1;
        for (group, elements) in buckets {
            issue(
                &mut r,
                Some(group),
                Algorithm::AllGather,
                elements * get("parameter_bytes"),
                false,
            );
        }
    }
    for group in [GroupKind::Tp, GroupKind::Tp, GroupKind::Dp] {
        issue(&mut r, Some(group), Algorithm::AllReduce, 4096, true);
    }
    r.ir
}

// Save one image's canonical bytes, release its memory, then compare the other as it is
// formatted. The comparison reads bounded blocks, reports the first mismatching offset,
// and checks EOF. A hash or two simultaneously resident flagship images are unnecessary.
struct CompareBytes {
    expected: BufReader<fs::File>,
    offset: u64,
}

impl Write for CompareBytes {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let mut block = [0u8; 16 * 1024];
        for chunk in bytes.chunks(block.len()) {
            self.expected.read_exact(&mut block[..chunk.len()])?;
            if let Some(i) = chunk.iter().zip(block.iter()).position(|(a, b)| a != b) {
                return Err(io::Error::other(format!(
                    "image mismatch at byte {}",
                    self.offset + i as u64
                )));
            }
            self.offset += chunk.len() as u64;
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn check_prepared_image(
    label: &str,
    scenario_text: String,
    template: &str,
    trace: &Trace,
    oracle: &PreparedScenario,
) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scenario.toml");
    fs::write(&path, scenario_text).unwrap();
    let mut file = tempfile::tempfile().unwrap();
    {
        let native = compile_config(&path).expect("native image");
        let mut writer = BufWriter::new(&mut file);
        write!(writer, "{native:?}").unwrap();
        writer.flush().unwrap();
    }
    file.rewind().unwrap();
    let expected_size = file.metadata().unwrap().len();
    let mut cmp = CompareBytes {
        expected: BufReader::new(file),
        offset: 0,
    };
    fs::write(&path, &oracle.text).unwrap();
    let ir = expected(trace, oracle, template);
    let image =
        compile_config_with_workload(&path, &ir, RouteWorkers::serial()).expect("oracle image");
    let mut writer = BufWriter::new(&mut cmp);
    write!(writer, "{image:?}").unwrap();
    writer.flush().unwrap();
    drop(writer);
    assert_eq!(cmp.offset, expected_size, "native image has trailing bytes");
    println!("record=p19_native_image fixture={label} equal_bytes={expected_size}");
}

fn check_image(fixture_name: &str, template: String) {
    let (trace, oracle) = fixture::reference(fixture_name);
    let scenario_text = fixture::scenario(fixture_name, &template);
    check_prepared_image(fixture_name, scenario_text, &template, &trace, &oracle);
}

#[test]
fn reduced_moe_matches_the_complete_fixture_derived_image() {
    check_image("reduced-moe-simai.toml", fixture::moe_template("reduced"));
}

#[test]
fn reduced_moe_ep4_matches_the_complete_fixture_derived_image() {
    let dir = tempfile::tempdir().unwrap();
    let trace_text = fs::read_to_string(fixture::fixture_path("reduced-moe-w32-tp2-ep8.txt"))
        .unwrap()
        .replacen("ep: 8", "ep: 4", 1);
    fs::write(dir.path().join("ep4.txt"), &trace_text).unwrap();
    fs::copy(
        fixture::fixture_path("SimAI.conf"),
        dir.path().join("SimAI.conf"),
    )
    .unwrap();
    let toml_text = fs::read_to_string(fixture::fixture_path("reduced-moe-simai.toml"))
        .unwrap()
        .replace("reduced-moe-w32-tp2-ep8.txt", "ep4.txt")
        .replace(
            "af3236ebcfffa1003747385a40aef9c7df03fae94f9d29fb2ab8aefd4498047b",
            "5d3413a7eae5cc5c32027330d1780f1f42f0898f7ed4e6e4944bfe6adc154188",
        )
        .replace("fidelity = \"simai\"", "fidelity = \"megatron\"");
    let toml_path = dir.path().join("ep4.toml");
    fs::write(&toml_path, &toml_text).unwrap();
    let oracle = aicb::prepare(&toml_path, &toml_text).unwrap();
    let trace = aicb::parse_trace(&trace_text).unwrap();
    let template = fixture::moe_template("reduced").replace("ep = 8", "ep = 4");
    let scenario_text = fixture::scenario("reduced-moe-simai.toml", &template);
    check_prepared_image(
        "reduced-moe-ep4.toml",
        scenario_text,
        &template,
        &trace,
        &oracle,
    );
}
fn check_seeded_image(name: &str, case: &str) {
    let text = fixture::moe_template(case).replace("[workload.template]", "[workload.template]\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 11, zipf = 1 }");
    check_image(name, text);
}

#[test]
fn reduced_seeded_probabilities_match_the_complete_fixture_derived_image() {
    check_seeded_image("reduced-moe-imbalanced.toml", "reduced");
}

#[test]
#[ignore = "large image: run the full two-microbatch seeded reference in release, alone"]
fn smoke_seeded_expert_delays_match_the_complete_fixture_derived_image() {
    check_seeded_image("smoke-imbalanced.toml", "smoke");
}
#[test]
#[ignore = "large image: run in release, alone"]
fn smoke_matches_the_complete_fixture_derived_image() {
    check_image("smoke-simai.toml", fixture::moe_template("smoke"));
}
#[test]
#[ignore = "large image: run in release, alone with DAYS_AICB_FLAGSHIP"]
fn flagship_matches_the_complete_fixture_derived_image() {
    check_image("flagship-simai.toml", fixture::moe_template("flagship"));
}
#[test]
fn reduced_dense_stage_body_matches_in_the_complete_pp1_image() {
    check_image(
        "reduced-dense-megatron.toml",
        fixture::dense_template("reduced"),
    );
}
#[test]
fn b4_dense_stage_body_matches_in_the_complete_pp1_image() {
    check_image("b4-megatron.toml", fixture::dense_template("b4"));
}

// A cross-host fence on each side makes even a dense, all-local fragment observable. Both
// inputs see the same fences, process times, reverse pass, MTU and transport. This exercises
// the reference itself on unmodified records and the actual AICB planner/lowerer at this commit.
fn check_anchored_application(scenario: &str) {
    use aicb::{ExpertRouting, PlanOptions, PropagationBounds};

    let (mut trace, prepared) = fixture::reference(scenario);
    let begin = trace
        .records
        .iter()
        .position(|op| op.name == "attention_column")
        .unwrap();
    let end = begin
        + 1
        + trace.records[begin + 1..]
            .iter()
            .position(|op| op.name == "attention_column")
            .unwrap();
    trace.records = trace.records[begin..end].to_vec();
    trace.header.pp = 1;
    trace.header.ga = 1;
    trace.header.pp_comm_bytes = 0;
    let entry = ColumnEntry {
        compute_ns: 1,
        size_bytes: 65_536,
        comm: Some(Comm {
            algorithm: Algorithm::AllReduce,
            group: GroupKind::Dp,
        }),
    };
    let fence = Record {
        name: "test_fence".into(),
        line: 1,
        forward: entry,
        input_gradient: entry,
        weight_gradient: ColumnEntry {
            compute_ns: 1,
            comm: None,
            size_bytes: 0,
        },
        process_time_ns: 100,
    };
    trace.records.insert(0, fence.clone());
    trace.records.push(fence);
    let mut r = Reference::new(&trace.header, &prepared);
    let profile = r.locality.profile();
    let plan = aicb::plan_schedule(
        &trace,
        &r.groups,
        &PlanOptions {
            fidelity: Fidelity::Megatron,
            expert_routing: ExpertRouting::Uniform,
            mtu_bytes: r.mtu,
            gpu_type: "A100".to_owned(),
            simai_env: None,
        },
        &PropagationBounds {
            link_delay_ns: profile.link_delay_ns,
            nic_rate_bps: profile.nic_rate_bps,
            nvlink_delay_ns: profile.nvlink_delay_ns,
        },
    )
    .unwrap();
    let actual = aicb::lower_plan(
        &plan,
        &r.groups,
        ExpertRouting::Uniform,
        &r.locality,
        r.mtu,
        r.ir.transports[0].clone(),
    )
    .unwrap();
    r.body(&trace.records.iter().collect::<Vec<_>>(), None, 0, 0, 0);
    // P21 L3 (RC-4, decision 540): flush terminal work after the last communication,
    // omitting only the final 1 ns bookkeeping tick.
    let tail = r.delay.saturating_sub(1);
    if tail > 0 {
        let world = r.world.clone();
        let after = std::mem::take(&mut r.after);
        r.push(&world, OperationKind::Compute { duration_ns: tail }, after);
    }
    assert_eq!(r.ir, actual, "anchored fragment including fused local TP");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("fabric.toml");
    fs::write(&path, &prepared.text).unwrap();
    let lower =
        |ir: &Workload| compile_config_with_workload(&path, ir, RouteWorkers::serial()).unwrap();
    assert!(
        lower(&r.ir) == lower(&actual),
        "anchored fragment images differ"
    );
}

#[test]
fn anchored_reference_matches_existing_moe_and_dense_lowering() {
    check_anchored_application("reduced-moe-simai.toml");
    check_anchored_application("reduced-dense-megatron.toml");
}

#[test]
fn independently_assembled_reduced_reference_is_a_valid_image() {
    let (trace, prepared) = fixture::reference("reduced-moe-simai.toml");
    let ir = expected(&trace, &prepared, &fixture::moe_template("reduced"));
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("fabric.toml");
    fs::write(&path, &prepared.text).unwrap();
    let image = compile_config_with_workload(path, &ir, RouteWorkers::serial()).unwrap();
    assert!(image.flows.len() > image.host_states.len());
}
