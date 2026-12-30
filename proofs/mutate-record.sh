#!/usr/bin/env bash
# Change one shipped record expression at a time. Only the named record proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:|1:totals|1:rows) ;;
  *) echo "usage: $0 [totals|rows]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Queue
record=executor/src/scalar/record.rs
result=executor/src/result.rs
switch=executor/src/scalar/switch.rs

if [[ $selected == all || $selected == totals ]]; then
  mutate count-swap "$record" Record.count_spec \
    'add(packets, 1, node)?;' 'add(packets, size, node)?;' 'unsolved goals'
  mutate sourced-field "$record" Record.sourced_refines \
    '&mut totals.sourced_packets,' '&mut totals.departed_packets,' 'unsolved goals'
  mutate kept-swap "$record" Record.decided_unmarked \
    'ArrivalDisposition::Admitted
    } else {' 'ArrivalDisposition::Dropped
    } else {' 'unsolved goals'
  mutate store-mark "$record" Record.decided_marked_at \
    'resident.descriptor.ecn_marked = true;' 'resident.descriptor.ecn_marked = false;' \
    'unsolved goals'
  mutate record-unmarked "$record" Record.decided_marked_at \
    'Ok(PacketDescriptor {
                ecn_marked: true,
                ..packet
            })' 'Ok(packet)' 'unsolved goals'
  # Also covers the former Dispatch record-cut edit. TrimRecord fails before SwitchSteps.admission_cut.
  mutate trim-original-size "$switch" TrimRecord.record_cut \
    'let size = self.packet(packet.id)?.size_bytes;' 'let size = packet.size_bytes;' 'unsolved goals'
  mutate trim-delivered "$record" TrimRecord.header_refines \
    'ArrivalDisposition::Trimmed => {}' \
    'ArrivalDisposition::Trimmed => count(&mut totals.received_packets, &mut totals.received_bytes, size, node)?,' 'unsolved goals'
fi

if [[ $selected == all || $selected == rows ]]; then
  # The NSCC ACK proof fails first. merge_observed also rejects the lost ECN mark.
  mutate merge-overwrite "$result" Observation.merge_acks \
    'let marked = existing.ecn_marked || incoming.ecn_marked;' \
    'let marked = incoming.ecn_marked;' 'unsolved goals'
  mutate merge-last-copy "$result" Observation.merge_observed \
    '*existing = whole;' '*existing = incoming;' 'unsolved goals'
  # A matching PSN and send time still require the same retransmission bit.
  mutate merge-attempt "$result" Observation.merge_conflict \
    'crate::trim::trimmed_header(data, header.last_hop) != header' \
    'data.psn != header.psn || data.sent_time_ns != header.sent_time_ns' 'unsolved goals'
  mutate drop-enqueues "$record" Record.arrived_spec \
    'if let ArrivalDisposition::Admitted = disposition {' \
    'if let ArrivalDisposition::Dropped = disposition {' 'unsolved goals'
  mutate summary-rows "$record" Record.departure_refines \
    '    if full {
        departed(sink, node, packet, key)?;' '    if !full {
        departed(sink, node, packet, key)?;' 'unsolved goals'
  mutate unmonitored-priority "$record" Record.fifo_spec \
    'None => (0, Vec::new()),' 'None => (1, Vec::new()),' 'unsolved goals'
fi
