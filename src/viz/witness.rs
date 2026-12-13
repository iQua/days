//! Offline v1 witnesses. A Full trace exposes decisions but lacks a universal
//! host enqueue timestamp. Read gauges from exact Scalar prefixes of the same
//! starting image. Never insert checkpoints into the run supplying the windows.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::mem::size_of;

use days_executor::{
    AqmTransitionAction, CaptureRequest, DiagnosticPlanes, DropMarkPolicy, EcmpTxStartRecord,
    LinkId, MechanismTransitionRecord, NodeId, PayloadId, PfcControlAction, RoundMetrics,
    RunResult, SchedulerKind, SchedulerPacket, SimulationImage, run_scalar,
    run_scalar_with_certificate_capture,
};

use super::wire::{Dict, Sample};

/// Return complete rows in packet-link order, before any group reduction.
pub fn samples(
    image: &SimulationImage,
    dict: &Dict,
    rounds: &[RoundMetrics],
    summary: &RunResult,
    full_event_limit: u128,
) -> Result<Vec<Vec<Sample>>, String> {
    budget(rounds, dict.links.len(), full_event_limit)?;
    let (starts, diagnostics) = capture(image, dict.end, summary)?;
    let mut rows = vec![vec![Sample::default(); dict.links.len()]; rounds.len()];
    let mut last_end = vec![0; dict.links.len()];
    for tx in starts {
        let link = ordinal(dict, tx.egress_link)?;
        service(
            rounds,
            &mut rows,
            link,
            tx.key.time_ns,
            tx.tx_complete_time_ns,
            &mut last_end[link],
        )?;
    }

    for mark in diagnostics.aqm_transitions {
        if mark.action == AqmTransitionAction::Mark {
            let node =
                &image.nodes[usize::try_from(mark.node.0).map_err(|_| "invalid AQM node")?];
            let queue = &image.switch_states[node.state_slot as usize].queues
                [usize::try_from(mark.queue_id).map_err(|_| "invalid AQM queue")?];
            let link = ordinal(
                dict,
                queue
                    .egress_link
                    .ok_or("unsupported mark on terminal queue")?,
            )?;
            let row = &mut rows[interval(rounds, mark.key.time_ns)?][link];
            row.marks = row.marks.checked_add(1).ok_or("mark count overflow")?;
        }
    }
    for event in diagnostics.mechanism_transitions {
        if let MechanismTransitionRecord::PfcThreshold(threshold) = event {
            let Some(action) = threshold.emitted else {
                continue;
            };
            let link = ordinal(dict, threshold.controlled_link)?;
            let row = &mut rows[interval(rounds, threshold.key.time_ns)?][link];
            let count = match action {
                PfcControlAction::Pause => &mut row.xoff,
                PfcControlAction::Resume => &mut row.xon,
            };
            *count = count.checked_add(1).ok_or("PFC count overflow")?;
        }
    }

    for (i, round) in rounds.iter().enumerate() {
        // No events occur between the final horizon and E, even when H < E.
        if i + 1 == rounds.len() {
            gauges(dict, summary, &mut rows[i])?;
        } else {
            let h = u64::try_from(round.exclusive_horizon_ns)
                .map_err(|_| "invalid intermediate horizon")?;
            let prefix =
                run_scalar(image, Some(h)).map_err(|err| format!("Scalar prefix {h}: {err}"))?;
            gauges(dict, &prefix, &mut rows[i])?;
        }
    }
    Ok(rows)
}

// Even ecmp_only records Full scheduler decisions. Bound the variable payload
// per dispatch before running the backend, then charge its actual event count
// before capture. The cap covers additional diagnostic payload.
pub(super) fn full_event_limit(image: &SimulationImage) -> Result<u128, String> {
    const VARIABLE_BYTES: u128 = 128 << 20;
    let mut controllers = BTreeMap::new();
    let mut width = 8; // FIFO paused priorities
    for q in image.switch_states.iter().flat_map(|s| &s.queues) {
        // Both the old and new PFC sets can contain every downstream controller.
        if let Some(pfc) = &q.pfc {
            for ingress in &pfc.ingresses {
                let count = controllers.entry(ingress.controlled_link).or_insert(0u128);
                *count += 1;
                width = width.max(2 * *count * size_of::<NodeId>() as u128);
            }
        }
        let classes = match &q.scheduler {
            SchedulerKind::Fifo | SchedulerKind::StaticPriority { .. } => continue,
            SchedulerKind::WeightedFairQueue(w) => w.weights.len(),
            SchedulerKind::DeficitRoundRobin(d) => d.quanta_bytes.len(),
            SchedulerKind::WeightedRoundRobin(w) => w.weights.len(),
        } as u128;
        let depth = u128::from(q.queue_capacity_packets);
        let unsupported = || {
            format!(
                "unsupported offline export: {} Full diagnostics require a bounded packet queue within the capture budget",
                q.scheduler.label()
            )
        };
        // ECN uses a byte limit and ignores queue_capacity_packets.
        if q.drop_mark != DropMarkPolicy::TailDrop || depth == 0 {
            return Err(unsupported());
        }
        let bytes = if matches!(q.scheduler, SchedulerKind::WeightedFairQueue(_)) {
            // A tag's denominator divides the product of 10^9 * sum(weights)
            // over the nonempty active sets. Four classes give <= 15 factors
            // of <= 96 bits. Allow 1 KiB per tag including limbs and metadata.
            if classes > 4 {
                return Err(
                    "unsupported offline export: WFQ Full diagnostics exceed four classes".into(),
                );
            }
            (depth + classes + 4) * 1024
        } else {
            // DRR and WRR copy the eligible packets and three class arrays.
            depth * size_of::<SchedulerPacket>() as u128 + 3 * classes * size_of::<u64>() as u128
        };
        if bytes > VARIABLE_BYTES {
            return Err(unsupported());
        }
        width = width.max(bytes);
    }
    // One delivery can advance every dependent stage of that flow. Local
    // completions can only consume each dependency edge once.
    let mut successors = BTreeMap::new();
    let mut local_bytes = 0;
    let row = size_of::<MechanismTransitionRecord>() as u128;
    for stage in image
        .host_states
        .iter()
        .flat_map(|h| h.stages.iter().flatten())
    {
        local_bytes += u128::from(stage.dependencies.local.count()) * row;
        for flow in stage.dependencies.inbound.iter(&image.stage_joins) {
            let bytes = successors.entry(flow).or_insert(0u128);
            *bytes += row;
            width = width.max(*bytes);
        }
    }
    let remaining = VARIABLE_BYTES.checked_sub(local_bytes).ok_or(
        "unsupported offline export: Full collective diagnostics exceed the storage budget",
    )?;
    Ok(remaining / width)
}

fn budget(rounds: &[RoundMetrics], links: usize, full_event_limit: u128) -> Result<(), String> {
    if rounds.len() > 4096 || (links as u128) * (rounds.len() as u128) > 1_048_576 {
        return Err(
            "unsupported offline export: exceeds 4096 rounds or 1048576 link samples".into(),
        );
    }
    // One Full capture and one Summary replay per nonfinal horizon.
    let (mut events, mut work) = (0u128, 0u128);
    for r in rounds {
        events += u128::from(r.events_processed);
        work += events;
    }
    if events > 1_000_000 || work > 100_000_000 {
        return Err(
            "unsupported offline export: exceeds 1000000 events or 100000000 prefix events".into(),
        );
    }
    if events > full_event_limit {
        return Err(
            "unsupported offline export: Full diagnostics exceed the variable storage budget"
                .into(),
        );
    }
    Ok(())
}

fn capture(
    image: &SimulationImage,
    end: u128,
    summary: &RunResult,
) -> Result<(Vec<EcmpTxStartRecord>, DiagnosticPlanes), String> {
    let cut = if end == 1u128 << 64 {
        None
    } else {
        Some(u64::try_from(end).map_err(|_| "invalid exclusive end")?)
    };
    let (mut full, trace) =
        run_scalar_with_certificate_capture(image, cut, CaptureRequest::ecmp_only())
            .map_err(|e| format!("unsupported offline witnesses: {e}"))?;
    let diagnostics = full
        .diagnostics
        .take()
        .ok_or("missing Scalar diagnostics")?;
    full.observed_packets.clear();
    full.departures.clear();
    full.arrivals.clear();
    if full != *summary {
        return Err("normalized Scalar Full differs from requested Summary".into());
    }
    Ok((trace.ecmp_tx_starts, diagnostics))
}

fn ordinal(dict: &Dict, link: LinkId) -> Result<usize, String> {
    dict.links
        .binary_search_by_key(&link.0, |l| l.id)
        .map_err(|_| format!("missing packet direction {link:?}"))
}

fn interval(rounds: &[RoundMetrics], time: u64) -> Result<usize, String> {
    let i = rounds.partition_point(|r| r.exclusive_horizon_ns <= u128::from(time));
    if rounds.get(i).is_some_and(|r| r.frontier_ns <= time) {
        Ok(i)
    } else {
        Err(format!("decision at {time} is outside the observed rounds"))
    }
}

fn service(
    rounds: &[RoundMetrics],
    rows: &mut [Vec<Sample>],
    link: usize,
    start: u64,
    end: u64,
    last_end: &mut u64,
) -> Result<(), String> {
    if start >= end || start < *last_end {
        return Err("invalid or overlapping transmission".into());
    }
    *last_end = end;
    let i = interval(rounds, start)?;
    for (r, row) in rounds[i..].iter().zip(&mut rows[i..]) {
        if r.frontier_ns >= end {
            break;
        }
        let left = u128::from(start.max(r.frontier_ns));
        let right = u128::from(end).min(r.exclusive_horizon_ns);
        let busy = u128::from(row[link].busy) + (right - left);
        if busy > r.exclusive_horizon_ns - u128::from(r.frontier_ns) {
            return Err("service exceeds round width".into());
        }
        row[link].busy = u64::try_from(busy).map_err(|_| "busy time overflow")?;
    }
    Ok(())
}

fn mask(controllers: &[BTreeSet<NodeId>; 8]) -> u8 {
    let mut bits = 0;
    for (priority, senders) in controllers.iter().enumerate() {
        if !senders.is_empty() {
            bits |= 1 << priority;
        }
    }
    bits
}

fn gauges(dict: &Dict, state: &RunResult, rows: &mut [Sample]) -> Result<(), String> {
    let mut sample = |id, queue: &VecDeque<PayloadId>, paused| -> Result<(), String> {
        let link = ordinal(dict, id)?;
        let row = &mut rows[link];
        row.paused = paused;
        // Resident packets are in canonical payload order. Look up only the
        // waiting IDs, excluding in-service packets and ledger-only entries.
        for payload in queue {
            let i = state
                .resident_packets
                .binary_search_by_key(payload, |p| p.id)
                .map_err(|_| format!("missing queued packet {payload:?}"))?;
            row.wait = row
                .wait
                .checked_add(state.resident_packets[i].size_bytes)
                .ok_or("waiting bytes overflow")?;
        }
        let desc = &dict.links[link];
        if desc.limit_unit == 2 && row.wait > desc.limit {
            return Err(format!("waiting bytes exceed byte limit on {id:?}"));
        }
        Ok(())
    };
    for host in &state.host_states {
        sample(
            host.egress_link,
            &host.queue,
            host.pfc
                .as_ref()
                .map_or(0, |x| mask(&x.paused_by_controller)),
        )?;
    }
    for queue in state.switch_states.iter().flat_map(|s| &s.queues) {
        if let Some(id) = queue.egress_link {
            sample(
                id,
                &queue.queue,
                queue
                    .pfc
                    .as_ref()
                    .map_or(0, |x| mask(&x.paused_by_controller)),
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use days_executor::{HostPfcState, NodeId, run_scalar_rounds};

    fn smoke() -> SimulationImage {
        days::scenario::compile_config(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/configs/ci/executor_smoke.toml"
        ))
        .unwrap()
    }

    #[test]
    fn bound_full_capture_storage_and_prefix_work_before_replay() {
        let image = smoke();
        let limit = full_event_limit(&image).unwrap();
        let budget = |rounds: &[RoundMetrics], links| budget(rounds, links, limit);
        let run = run_scalar_rounds(&image, None).unwrap();
        assert!(budget(&run.rounds, 8).is_ok());
        assert!(budget(&run.rounds, usize::MAX).is_err());
        let mut first = run.rounds[0].clone();
        first.events_processed = 1_000_000;
        assert!(budget(std::slice::from_ref(&first), 1).is_ok());
        first.events_processed = 3900;
        assert!(budget(&vec![first.clone(); 256], 1).is_err());
        first.events_processed = 1;
        assert!(budget(&vec![first.clone(); 4096], 256).is_ok());
        assert!(budget(&vec![first.clone(); 4097], 1).is_err());
        first.events_processed = u64::MAX;
        assert!(budget(&[first], 1).is_err());
    }

    #[test]
    fn full_admission_accounts_for_class_arrays_queue_copies_and_rational_growth() {
        let mut image = smoke();
        let mut round = run_scalar_rounds(&image, None).unwrap().rounds.remove(0);
        for scheduler in [
            SchedulerKind::deficit_round_robin(vec![1, 2]),
            SchedulerKind::weighted_round_robin(vec![1, 2]),
            SchedulerKind::weighted_fair_queue(vec![1, 2]),
        ] {
            let q = &mut image.switch_states[0].queues[0];
            q.scheduler = scheduler;
            q.queue_capacity_packets = 0;
            assert!(full_event_limit(&image).is_err());
            image.switch_states[0].queues[0].queue_capacity_packets = 100;
            let limit = full_event_limit(&image).unwrap();
            round.events_processed = limit.try_into().unwrap();
            assert!(budget(std::slice::from_ref(&round), 1, limit).is_ok());
            round.events_processed += 1;
            assert!(budget(std::slice::from_ref(&round), 1, limit).is_err());
        }
        image.switch_states[0].queues[0].scheduler = SchedulerKind::weighted_fair_queue(vec![1; 5]);
        assert!(full_event_limit(&image).is_err());
    }

    #[test]
    fn full_admission_charges_both_pfc_controller_lists_and_checks_the_queue_unit() {
        let mut image = days::scenario::compile_config("viz/recorder/pulse.toml").unwrap();
        let mut controller = image
            .switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .find(|q| q.pfc.as_ref().is_some_and(|p| !p.ingresses.is_empty()))
            .unwrap()
            .clone();
        controller.pfc.as_mut().unwrap().ingresses.truncate(1);
        image.switch_states.truncate(1);
        image.switch_states[0].queues = vec![controller; 3];
        assert_eq!(
            full_event_limit(&image).unwrap(),
            (128 << 20) / (2 * 3 * size_of::<NodeId>()) as u128
        );

        // ECN byte capacity takes precedence over the nominal packet capacity.
        image.switch_states[0].queues[0].scheduler = SchedulerKind::weighted_fair_queue(vec![1]);
        assert!(full_event_limit(&image).is_err());
    }

    #[test]
    fn full_admission_charges_each_collective_successor_of_one_arrival() {
        let mut image = days::scenario::compile_config("configs/p16/rail_mini_roce.toml").unwrap();
        let ordinary = full_event_limit(&image).unwrap();
        for stage in image
            .host_states
            .iter_mut()
            .flat_map(|h| h.stages.iter_mut().flatten())
        {
            stage.dependencies.inbound =
                days_executor::StagePredecessors::One(days_executor::FlowId(0));
        }
        assert!(full_event_limit(&image).unwrap() < ordinary);
    }

    #[test]
    fn service_is_clipped_at_horizons_skips_gaps_and_rejects_overlap() {
        let mut rounds = run_scalar_rounds(&smoke(), None).unwrap().rounds;
        rounds.truncate(3);
        for (r, f) in rounds.iter_mut().zip([0, 10, 25]) {
            r.frontier_ns = f;
            r.exclusive_horizon_ns = u128::from(f) + 10;
        }
        let mut rows = vec![vec![Sample::default()]; 3];
        let mut last = 0;
        service(&rounds, &mut rows, 0, 2, 10, &mut last).unwrap();
        service(&rounds, &mut rows, 0, 10, 28, &mut last).unwrap();
        assert_eq!(
            rows.iter().map(|r| r[0].busy).collect::<Vec<_>>(),
            [8, 10, 3]
        );
        assert!(service(&rounds, &mut rows, 0, 27, 28, &mut last).is_err());
        assert!(interval(&rounds, 20).is_err());
        assert!(interval(&rounds, 35).is_err());
    }

    #[test]
    fn full_witnesses_require_a_pristine_image_and_matching_summary() {
        let mut image = smoke();
        let end = u128::from(image.stop_time_ns) + 1;
        let mut summary = run_scalar(&image, None).unwrap();
        capture(&image, end, &summary).unwrap();
        summary.summary.sourced_packets += 1;
        assert!(
            capture(&image, end, &summary)
                .unwrap_err()
                .contains("Summary")
        );
        image.host_states[0].sourced_packets += 1;
        assert!(
            capture(&image, end, &summary)
                .unwrap_err()
                .contains("from-zero")
        );
    }

    #[test]
    fn a_second_controller_holds_the_pause_bit_until_both_resume() {
        let mut pfc = HostPfcState::default();
        pfc.paused_by_controller[3].extend([NodeId(1), NodeId(2)]);
        pfc.paused_by_controller[7].insert(NodeId(1));
        pfc.paused_by_controller[3].remove(&NodeId(1));
        assert_eq!(mask(&pfc.paused_by_controller), 0x88);
        pfc.paused_by_controller[3].remove(&NodeId(2));
        assert_eq!(mask(&pfc.paused_by_controller), 0x80);
    }
}
