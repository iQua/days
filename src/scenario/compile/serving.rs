//! The physical fabric and routing state retained between the decisions of the serving scheduler.

use super::*;
use crate::scenario::workload::{OperationKind, Workload};

/// Declare all ordered same-server lanes within one instance before assigning link IDs.
pub struct Instance {
    pub ranks: Vec<u64>,
    pub min_ep_message_bytes: u64,
}

type Pairs = BTreeMap<(u64, u64), u64>;

pub(super) struct Declarations {
    lanes: Pairs,
    max_frame_bytes: u64,
}

impl Declarations {
    fn new(
        profile: TopologyProfile,
        hosts: &HostAttachments,
        instances: &[Instance],
        max_frame_bytes: u64,
    ) -> Result<Self, CompileError> {
        if max_frame_bytes == 0 {
            return Err(CompileError::Invalid(
                "the maximum frame size must be positive".into(),
            ));
        }
        let mut lanes = Pairs::new();
        for instance in instances {
            for &rank in &instance.ranks {
                if !usize::try_from(rank).is_ok_and(|id| hosts.contains(&id)) {
                    return Err(CompileError::Invalid(format!(
                        "unknown serving rank {rank}"
                    )));
                }
            }
            let TopologyProfile::Rail(rail) = profile else {
                continue;
            };
            let locality = ServerLocality::new(rail);
            let floor = locality
                .nvlink_message_delay_ns(instance.min_ep_message_bytes, 1, max_frame_bytes)
                .ok_or_else(|| CompileError::Invalid("invalid minimum EP message size".into()))?
                - 1;
            for &source in &instance.ranks {
                for &target in &instance.ranks {
                    if source != target
                        && locality.same_server(source, target)
                        && lanes
                            .insert((source, target), floor)
                            .is_some_and(|old| old != floor)
                    {
                        return Err(CompileError::Invalid(format!(
                            "conflicting lane floors for {source} -> {target}"
                        )));
                    }
                }
            }
        }
        Ok(Self {
            lanes,
            max_frame_bytes,
        })
    }

    pub(super) fn add_links(&self, links: &mut BTreeSet<LinkKey>) {
        links.extend(self.lanes.keys().map(|&(source, target)| LinkKey {
            source: PhysicalNodeKey::Host(source),
            target: PhysicalNodeKey::Host(target),
        }));
    }

    // Training can have additional private lanes, fixed during initial lowering.
    pub(super) fn apply(
        &self,
        mut notify: NotifyLowering,
        base: bool,
    ) -> Result<NotifyLowering, CompileError> {
        for (&pair, lane) in &mut notify.lanes {
            match self.lanes.get(&pair) {
                Some(&floor) if *lane >= floor => *lane = floor,
                Some(&floor) => {
                    return Err(CompileError::Invalid(format!(
                        "notify lane {pair:?} of {lane} ns is below the declared floor {floor} ns"
                    )));
                }
                None if !base => {
                    return Err(CompileError::Invalid(format!(
                        "undeclared notify lane {pair:?}"
                    )));
                }
                None => {}
            }
        }
        Ok(notify)
    }

    // For each cable ending at a switch, declare every downstream egress
    // except the port back onto the same cable. No route need exist yet.
    pub(super) fn monitors(
        &self,
        pfc: &PfcLowering,
        links: &[LinkDescriptor],
        nodes: &[NodeDescriptor],
        switches: &[SwitchState],
        paths: &mut BTreeSet<(LinkId, NodeId)>,
        bounds: &mut BTreeMap<(LinkId, usize), u64>,
    ) {
        let mut ports = BTreeMap::<u64, Vec<NodeId>>::new();
        for node in nodes.iter().filter(|n| n.kind == NodeKind::Switch) {
            ports
                .entry(switches[node.state_slot as usize].physical_switch)
                .or_default()
                .push(node.id);
        }
        for link in links {
            let downstream = nodes[link.target.0 as usize];
            if downstream.kind != NodeKind::Switch
                || (!pfc.host_links && nodes[link.source.0 as usize].kind == NodeKind::Host)
            {
                continue;
            }
            let switch = switches[downstream.state_slot as usize].physical_switch;
            for &port in &ports[&switch] {
                if port != link.target {
                    paths.insert((link.id, port));
                }
            }
            for (priority, &xoff) in pfc.xoff.iter().enumerate() {
                if xoff != 0 {
                    bounds.insert((link.id, priority), self.max_frame_bytes);
                }
            }
        }
    }
}

// Only the pristine physical tables, never historical flows or live LP state.
pub(super) struct Tables {
    pub(super) nodes: Vec<NodeDescriptor>,
    pub(super) switches: Vec<SwitchState>,
    pub(super) links: Vec<LinkDescriptor>,
    pub(super) controls: Vec<RemoteChannel>,
    /// The hosts that a PFC control lane can pause. A host with a RoCE sender alone is not one.
    pub(super) pfc_hosts: BTreeSet<usize>,
}

pub(super) struct Emission<'a> {
    pub(super) tables: Option<&'a Tables>,
    pub(super) declarations: &'a Declarations,
    pub(super) ordinals: Pairs,
    pub(super) controls: usize,
}

pub(crate) struct Compiler {
    graph: petgraph::graph::UnGraph<usize, ()>,
    hosts: HostAttachments,
    model: SupportedModel,
    fabric: Fabric,
    tables: Tables,
    declarations: Declarations,
    ordinals: Pairs,
    next_issue: u64,
    pub controls: usize,
    pub next_compute: u64,
    pub next_collective: u64,
}

pub(crate) struct Fragment {
    pub image: SimulationImage,
    pub computes: Vec<Option<u64>>,
    pub next_compute: u64,
    pub next_collective: u64,
    next_issue: u64,
    ordinals: Pairs,
}

fn validated(image: SimulationImage) -> Result<SimulationImage, CompileError> {
    ValidatedImage::new(image, Backend::Scalar)
        .map(ValidatedImage::into_image)
        .map_err(|e| CompileError::Invalid(format!("serving image failed validation: {e}")))
}

fn issue_limit(keys: &[CollectiveKey]) -> u64 {
    keys.iter()
        .map(|k| u64::from(k.issue_order))
        .max()
        .unwrap_or(0)
}

impl Compiler {
    pub fn new(
        path: &Path,
        training: Option<&Workload>,
        instances: &[Instance],
        max_frame_bytes: u64,
    ) -> Result<(Self, SimulationImage), CompileError> {
        let text = read_scenario(path)?;
        let mut model = parse_model(&text, training)?;
        let (graph, hosts, profile) = build_graph_with_profile_from_str(&text)?;
        let declarations = Declarations::new(profile, &hosts, instances, max_frame_bytes)?;
        let next_issue = issue_limit(&model.collectives);
        let next_collective = model.collectives.len() as u64;
        let (fabric, workload) =
            prepare::<false>(&mut model, &graph, &hosts, profile, Some(&declarations))?;
        let next_compute = workload.canonical.computes.len() as u64;
        let mut plan = Emission {
            declarations: &declarations,
            tables: None,
            ordinals: Pairs::new(),
            controls: 0,
        };
        let image = validated(emit::<false, false>(
            &model,
            &graph,
            &fabric,
            workload,
            RouteWorkers::serial(),
            (&mut None, 0),
            Some(&mut plan),
        )?)?;
        let Emission {
            ordinals, controls, ..
        } = plan;
        // Workload fragments bring no SACK senders. Their validation sees
        // only the underlying link controls, before grafting onto the live run.
        let mut switches = image.switch_states.clone();
        for q in switches.iter_mut().flat_map(|s| &mut s.queues) {
            if let Some(SwitchLinkControl::Sack(port)) = &mut q.pfc {
                use SwitchLinkControl as Link;
                q.pfc = match (port.pfc.take(), port.int.take()) {
                    (Some(pfc), Some(int)) => {
                        Some(Link::PfcInt(Box::new(days_executor::PfcIntQueueState {
                            pfc: *pfc,
                            int: *int,
                        })))
                    }
                    (Some(pfc), None) => Some(Link::Pfc(*pfc)),
                    (None, Some(int)) => Some(Link::Int(int)),
                    (None, None) => port.trim.take().map(Link::Trim),
                };
            }
        }
        model.streams.clear();
        Ok((
            Self {
                tables: Tables {
                    nodes: image.nodes.clone(),
                    switches,
                    links: image.links.clone(),
                    controls: image.channels[..controls].to_vec(),
                    pfc_hosts: image.channels[..controls]
                        .iter()
                        .map(|lane| image.nodes[lane.target.0 as usize])
                        .filter(|upstream| upstream.kind == NodeKind::Host)
                        .map(|host| host.state_slot as usize)
                        .collect(),
                },
                graph,
                hosts,
                model,
                fabric,
                declarations,
                ordinals,
                next_issue,
                controls,
                next_compute,
                next_collective,
            },
            image,
        ))
    }

    pub fn preview(&self, workload: &Workload) -> Result<SimulationImage, CompileError> {
        let mut image = self.emit_fragment(workload)?.image;
        if image.switch_states.is_empty() {
            image.switch_states = self.tables.switches.clone();
        }
        validated(image)
    }

    pub fn lower(&mut self, workload: &Workload) -> Result<Fragment, CompileError> {
        let mut fragment = self.emit_fragment(workload)?;
        // A fragment needs the pristine PFC tables for validation alone. Lend them
        // for that pass, then put them back even when validation refuses the graft.
        let image = &mut fragment.image;
        let borrowed = image.switch_states.is_empty();
        if borrowed {
            std::mem::swap(&mut image.switch_states, &mut self.tables.switches);
        }
        let result = days_executor::validate(image, Backend::Scalar);
        if borrowed {
            std::mem::swap(&mut image.switch_states, &mut self.tables.switches);
        }
        result.map_err(|e| {
            CompileError::Invalid(format!("serving fragment failed validation: {e}"))
        })?;
        Ok(fragment)
    }

    fn emit_fragment(&self, workload: &Workload) -> Result<Fragment, CompileError> {
        if workload
            .operations
            .iter()
            .any(|op| op.after.is_empty() && !matches!(op.kind, OperationKind::Compute { .. }))
        {
            return Err(CompileError::Invalid(
                "a serving fragment must have compute roots".into(),
            ));
        }
        let mut streams = BTreeMap::new();
        let mut roce_keys = Vec::new();
        let (mut collectives, computes) = workload_keys(
            workload,
            &mut roce_keys,
            &mut streams,
            self.model.trim.is_some(),
        )?;
        let next_issue = self
            .next_issue
            .checked_add(issue_limit(&collectives))
            .ok_or(CompileError::Id)?;
        for key in &mut collectives {
            if let Some(ordinal) = key.issue_order.checked_sub(1) {
                key.issue_order = issue_ordinal_key(Some(self.next_issue + u64::from(ordinal)))?;
            }
        }
        let next_collective = self
            .next_collective
            .checked_add(collectives.len() as u64)
            .ok_or(CompileError::Id)?;
        let roce_keys = canonical_roce_keys(roce_keys, &mut [], &mut [], &mut collectives);
        let mut canonical = canonical_flows::<false>(
            vec![],
            vec![],
            (collectives, computes, &streams),
            self.fabric.profile,
            (&self.fabric.host_topology_ids, &self.hosts),
            self.model.seed,
            &mut String::new(),
        )?;
        let notify = self.declarations.apply(
            NotifyLowering::plan(&mut canonical.flows, self.fabric.profile)?,
            false,
        )?;
        let next_compute = self
            .next_compute
            .checked_add(canonical.computes.len() as u64)
            .ok_or(CompileError::Id)?;
        // @10 sorts before @2. Use actual normalized group positions for the marker map.
        let mut computes = vec![None; workload.operations.len()];
        for (id, key) in canonical.computes.iter().enumerate() {
            if let Some(op) = key
                .name
                .strip_prefix('@')
                .and_then(|s| s.parse::<usize>().ok())
            {
                computes[op] = Some(self.next_compute + id as u64);
            }
        }
        // Route using a private copy of the per-pair port ordinals. Only `accept` commits
        // the updated ordinals, so previews and rejected grafts consume no ports.
        let mut ordinals = Pairs::new();
        if self.model.routing == RoutingPolicy::SimAiEcmp {
            for flow in &canonical.flows {
                let pair = (flow.source, flow.target);
                if let Some(&ordinal) = self.ordinals.get(&pair) {
                    ordinals.insert(pair, ordinal);
                }
            }
        }
        let mut plan = Emission {
            declarations: &self.declarations,
            tables: Some(&self.tables),
            ordinals,
            controls: 0,
        };
        let image = emit::<false, false>(
            &self.model,
            &self.graph,
            &self.fabric,
            PreparedWorkload {
                canonical,
                notify,
                roce_keys,
                groups_csv: String::new(),
            },
            RouteWorkers::serial(),
            (&mut None, 0),
            Some(&mut plan),
        )?;
        debug_assert_eq!(plan.controls, self.controls);
        Ok(Fragment {
            image,
            computes,
            next_compute,
            next_collective,
            next_issue,
            ordinals: plan.ordinals,
        })
    }

    // Rail routes always progress from NIC to uplink to downlink to NIC, so
    // their union cannot introduce a cyclic pause dependency. A general graph
    // with individually valid routes can still close a cycle across grafts.
    pub fn check_combined_routes(&self) -> bool {
        !matches!(self.fabric.profile, TopologyProfile::Rail(_))
            && self
                .model
                .pfc
                .as_ref()
                .is_some_and(|p| p.xoff.iter().any(|&v| v != 0))
    }

    pub fn accept(&mut self, fragment: Fragment) -> Vec<Option<u64>> {
        self.next_compute = fragment.next_compute;
        self.next_collective = fragment.next_collective;
        self.next_issue = fragment.next_issue;
        self.ordinals.extend(fragment.ordinals);
        fragment.computes
    }
}
