// TX_READY has chosen the packet and debited its bytes. The high FIFO
// bypasses the ramp. Observe the new descriptor even at a cut before completion.
if (SERVICE_RING(QUEUE_ROW(node)) == QUEUE_ROW(node) && scheduler_state[scheduler_base + S_AQM_KIND] == AQM_ECN_DEPARTURE) {
    ulong kind = selected[PK_KIND] & PK_KIND_MASK;
    bool capable = kind == DATA_PACKET || kind == TCP_DATA_PACKET || kind == ROCE_DATA_PACKET;
#if DAYS_SWIFT
    capable = capable || kind == SWIFT_DATA_PACKET;
#endif
    ulong behind = queued_bytes - selected[PK_SIZE];
    ulong kmin = scheduler_state[scheduler_base + S_AQM_KMIN];
    ulong record = scheduler_state[scheduler_base + S_AQM_RECORD];
    ulong kmax = scheduler_state[record + AQM_RECORD_KMAX];
    ulong scaled = 0;
    if (capable && behind >= kmin && behind < kmax) {
        ulong draw = splitmix64(scheduler_state[record + AQM_RECORD_QUEUE_KEY] ^ selected[PK_ID]);
        scaled = MARK_MULHI(draw, scheduler_state[record + AQM_RECORD_SPAN]);
    }
    if (mark_leaving(capable, behind, kmin, kmax,
                     scheduler_state[record + AQM_RECORD_PMAX_NUMERATOR], scaled)) {
        selected[PK_KIND] |= PK_ECN_FLAG;
    }
    if (!append_observed(node, selected, error, params, observation_meta, observed)) {
        return false;
    }
}
