//! Offline v1 witnesses. A Full trace exposes decisions but lacks a universal
//! host enqueue timestamp. Read gauges from exact Scalar prefixes of the same
//! starting image. Never insert checkpoints into the run supplying the windows.

use std::collections::{BTreeSet, VecDeque};

use days_executor::{
    AqmTransitionAction, CaptureRequest, DiagnosticPlanes, EcmpTxStartRecord, LinkId,
    MechanismTransitionRecord, NodeId, PayloadId, PfcControlAction, RoundMetrics, RunResult,
    SimulationImage, run_scalar, run_scalar_with_certificate_capture,
};

use super::wire::{Dict, Sample};

/// Return complete rows in packet-link order, before any group reduction.
pub fn samples(
    image: &SimulationImage,
    dict: &Dict,
    rounds: &[RoundMetrics],
    summary: &RunResult,
) -> Result<Vec<Vec<Sample>>, String> {
    budget(rounds, dict.links.len())?;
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

fn budget(rounds: &[RoundMetrics], links: usize) -> Result<(), String> {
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
        let run = run_scalar_rounds(&smoke(), None).unwrap();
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
