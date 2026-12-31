//! Module 16 shares the header, LP tables and flow directory of the HPCC arena.
//! The two modes are disjoint. A zero hop bound identifies SACK. Each directory
//! entry points at seven sender words followed by the three variable-size rings.
#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]
use crate::sack::{Range, RangeRing, SackReceiver, SackSender};
use crate::{
    FlowId, HostState, NodeDescriptor, NodeKind, PayloadId, SackReplies, SackReply,
    SimulationImage, SwitchLinkControl, SwitchState,
};

pub(crate) const ENTRY: usize = 10;

pub(crate) fn live<'a>(
    image: &'a SimulationImage,
    node: &NodeDescriptor,
) -> Option<&'a SackReplies> {
    let i = node.state_slot as usize;
    match node.kind {
        NodeKind::Host => {
            let host = &image.host_states[i];
            match host.falcon() {
                Some(falcon) => Some(&falcon.live),
                None => Some(&host.tcp_receivers.sack()?.live),
            }
        }
        NodeKind::Switch => match image.switch_states[i].queues.first()?.pfc.as_ref()? {
            SwitchLinkControl::Sack(port) => Some(&port.live),
            _ => None,
        },
    }
}

fn endpoints(image: &SimulationImage, id: FlowId) -> Option<(&SackSender, &SackReceiver)> {
    let sender = image.sack_sender(id)?;
    let target = image.flows[id.0 as usize].target;
    let slot = image.nodes[target.0 as usize].state_slot as usize;
    let host = image.host_states[slot].tcp_receivers.sack()?;
    Some((sender, host.receivers.get(&id)?))
}

pub(crate) fn resident(image: &SimulationImage, id: FlowId) -> Option<usize> {
    let (tx, rx) = endpoints(image, id)?;
    Some(tx.ranges.len().max(rx.sorted.len()).max(rx.recent.len()))
}

pub(crate) fn words(cap: usize) -> Option<usize> {
    cap.checked_mul(6)?.checked_add(13)
}

#[cfg(any(
    test,
    feature = "cuda",
    all(feature = "metal", target_vendor = "apple")
))]
pub(crate) fn append(
    image: &SimulationImage,
    start: usize,
    state: &mut Vec<u64>,
    floors: &crate::device_capacity::TcpCapacityFloors,
) {
    for node in &image.nodes {
        let Some(replies) = live(image, node) else {
            continue;
        };
        let row = start + 4 + node.id.0 as usize * 8;
        let offset = state[row + 2] as usize;
        let mask = state[row + 3] as usize - 1;
        for (key, reply) in replies {
            // Occupancy is the nonzero echoed length, or one beside an extended ACK of Falcon, which
            // is never in one image with SACK on a device. All payload IDs are legal.
            let mut i = crate::device_hpcc::hpcc_hash(key.0) as usize & mask;
            while state[offset + i * ENTRY + 1] != 0 {
                i = (i + 1) & mask;
            }
            let p = offset + i * ENTRY;
            state[p] = key.0;
            state[p + 1] = reply.acknowledged_bytes.max(1);
            for (dst, r) in state[p + 2..p + ENTRY]
                .as_chunks_mut::<2>()
                .0
                .iter_mut()
                .zip(reply.ranges)
            {
                dst.copy_from_slice(&[r.start, r.end]);
            }
        }
        state[row + 4] = replies.len() as u64;
    }
    let dir = state[start + 3] as usize;
    let bbr = image.has_bbr();
    for i in 0..image.flows.len() {
        let id = FlowId(i as u64);
        let Some((tx, rx)) = endpoints(image, id) else {
            continue;
        };
        let cap = floors.planned_receiver(id);
        state[dir + i] = state.len() as u64;
        state.extend([
            cap as u64,
            tx.again,
            tx.high_rxt,
            tx.rescue,
            tx.limited,
            tx.by_timer,
            tx.marked,
        ]);
        for ring in [&tx.ranges, &rx.sorted, &rx.recent] {
            state.extend([0, ring.len() as u64]);
            for j in 0..ring.len() {
                let r = ring.get(j);
                state.extend([r.start, r.end]);
            }
            state.resize(state.len() + 2 * (cap - ring.len()), 0);
        }
        if bbr {
            crate::device_bbr::append(image.bbr_sender(id), floors.planned_ledger(id), state);
        }
    }
}

pub(crate) fn decode(
    region: &[u64],
    start: usize,
    image: &SimulationImage,
    hosts: &mut [HostState],
    switches: &mut [SwitchState],
) -> Result<(), &'static str> {
    const BAD: &str = "invalid device SACK region";
    let at = |offset: u64| region.get((offset as usize).checked_sub(start)?..);
    let dir = at(region[3]).ok_or(BAD)?;
    let bitmaps = image.has_falcon();
    for node in &image.nodes {
        let i = node.state_slot as usize;
        let live = match node.kind {
            NodeKind::Host => {
                let host = &mut hosts[i];
                let falcon = host.swift_receivers.as_deref_mut();
                if let Some(host) = falcon.and_then(|swift| swift.falcon.as_mut()) {
                    &mut host.live
                } else if let Some(host) = host.tcp_receivers.sack_mut() {
                    for (&id, tx) in &mut host.senders {
                        let p = at(*dir.get(id.0 as usize).ok_or(BAD)?).ok_or(BAD)?;
                        decode_ring(&mut tx.ranges, p, 0)?;
                        [
                            tx.again,
                            tx.high_rxt,
                            tx.rescue,
                            tx.limited,
                            tx.by_timer,
                            tx.marked,
                        ] = p[1..7].try_into().map_err(|_| BAD)?;
                    }
                    for (&id, tx) in host.bbr.iter_mut().flat_map(|bbr| &mut bbr.senders) {
                        let p = at(*dir.get(id.0 as usize).ok_or(BAD)?).ok_or(BAD)?;
                        let row = words(p[0] as usize).and_then(|n| p.get(n..)).ok_or(BAD)?;
                        crate::device_bbr::decode(tx, row).ok_or("invalid device BBR row")?;
                    }
                    for (&id, rx) in &mut host.receivers {
                        let p = at(*dir.get(id.0 as usize).ok_or(BAD)?).ok_or(BAD)?;
                        decode_ring(&mut rx.sorted, p, 1)?;
                        decode_ring(&mut rx.recent, p, 2)?;
                    }
                    &mut host.live
                } else {
                    continue;
                }
            }
            NodeKind::Switch => {
                let Some(SwitchLinkControl::Sack(port)) =
                    switches[i].queues.first_mut().and_then(|q| q.pfc.as_mut())
                else {
                    continue;
                };
                &mut port.live
            }
        };
        let p = 4 + node.id.0 as usize * 8;
        let row = region.get(p..p + 8).ok_or(BAD)?;
        let table = at(row[2]).ok_or(BAD)?;
        let len = (row[3] as usize).checked_mul(ENTRY).ok_or(BAD)?;
        live.clear();
        for rec in table
            .get(..len)
            .ok_or(BAD)?
            .as_chunks::<ENTRY>()
            .0
            .iter()
            .filter(|r| r[1] != 0)
        {
            let ranges = std::array::from_fn(|j| Range {
                start: rec[2 + 2 * j],
                end: rec[3 + 2 * j],
            });
            live.insert(
                PayloadId(rec[0]),
                SackReply {
                    acknowledged_bytes: if bitmaps { 0 } else { rec[1] },
                    ranges,
                },
            );
        }
        if live.len() as u64 != row[4] {
            return Err(BAD);
        }
    }
    Ok(())
}

fn decode_ring(out: &mut RangeRing, p: &[u64], index: usize) -> Result<(), &'static str> {
    const BAD: &str = "invalid device SACK ring";
    let cap = *p.first().ok_or(BAD)? as usize;
    if words(cap).is_none_or(|n| n > p.len()) {
        return Err(BAD);
    }
    let ring = &p[7 + index * (2 + 2 * cap)..];
    let (head, len) = (ring[0] as usize, ring[1] as usize);
    if head >= cap.max(1) || len > cap {
        return Err(BAD);
    }
    out.clear();
    for j in 0..len {
        let i = 2 + 2 * ((head + j) % cap);
        out.insert(
            j,
            Range {
                start: ring[i],
                end: ring[i + 1],
            },
        );
    }
    Ok(())
}
