// The NSCC suffix of a selective sender, packed by device_mechanism::encode_nscc.
// Keep addresses relative to this sender. A neighboring pair may have no suffix.
#define NSCC_ROW(tx) ((tx) + STX_ACKED + 2ul * (tx)[STX_WORDS])
#define NSCC_PAIR(row) ((row)[G_ROCE_CONGESTION_CONTROL] == 2ul)

NSCC_FN NsccConfig nscc_config(const NSCC_DEVICE ulong *p) {
    return NsccConfig{p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], p[8]};
}

NSCC_FN NsccState nscc_load(const NSCC_DEVICE ulong *p) {
    return NsccState{p[9], p[10], p[11], p[12], p[13], p[14], p[15], p[16],
        p[17], p[18], p[19], p[20], p[21], p[22], p[23], (uint)(p[24] & 1ul), (uint)(p[24] >> 1)};
}

NSCC_FN void nscc_store(NSCC_DEVICE ulong *p, NsccState s) {
    p[9] = s.cwnd;
    p[10] = s.inflight;
    p[11] = s.base_rtt_ns;
    p[12] = s.max_wnd;
    p[13] = s.achieved_bytes;
    p[14] = s.received_bytes;
    p[15] = s.fi_count;
    p[16] = s.qa_end_ns;
    p[17] = s.bytes_to_ignore;
    p[18] = s.bytes_ignored;
    p[19] = s.inc_bytes;
    p[20] = s.last_adjust_ns;
    p[21] = s.last_dec_ns;
    p[22] = s.avg_delay_q16;
    p[23] = s.prev_rcvd_units;
    p[24] = s.trigger_qa | (s.increase_mode << 1);
}

NSCC_FN ulong nscc_waiting(const NSCC_DEVICE ulong *tx, ulong total, ulong mtu) {
    ulong count = tx[STX_REPAIR_COUNT];
    if (count == 0ul) {
        return 0ul;
    }
    ulong words = tx[STX_WORDS];
    ulong packets = sel_total_packets(mtu, total);
    bool last = tx[STX_HIGH_ORD] == packets &&
        sel_ring_test(tx + STX_ACKED + words, words, packets - 1ul);
    return nscc_waiting_bytes(count, last, mtu, sel_size_of_ord(mtu, total, packets - 1ul));
}

NSCC_FN uint nscc_resends(const NSCC_DEVICE ulong *tx, ulong ord) {
    ulong words = tx[STX_WORDS];
    const NSCC_DEVICE ulong *once = NSCC_ROW(tx) + 25;
    return !sel_ring_test(once, words, ord) ? 0u :
        (sel_ring_test(once + words, words, ord) ? 2u : 1u);
}

NSCC_FN void nscc_frame(NSCC_DEVICE ulong *tx, ulong ord, ulong bytes, bool again) {
    ulong words = tx[STX_WORDS];
    NSCC_DEVICE ulong *p = NSCC_ROW(tx);
    NSCC_DEVICE ulong *once = p + 25;
    if (!again) {
        sel_ring_clear(once, words, ord);
        sel_ring_clear(once + words, words, ord);
    } else if (sel_ring_test(once, words, ord)) {
        sel_ring_set(once + words, words, ord);
    } else {
        sel_ring_set(once, words, ord);
    }
    p[10] += bytes;
}

NSCC_FN void nscc_ack(
    NSCC_DEVICE ulong *tx, ulong total, ulong mtu, ulong now, ulong before, uint resends,
    ulong report, ulong stamp
) {
    NSCC_DEVICE ulong *p = NSCC_ROW(tx);
    ulong rtt = nscc_round_trip(resends, (stamp & NSCC_STAMP_RETRANSMISSION) != 0ul,
        now, stamp & NSCC_MAX_TIME_NS);
    NsccState s = nscc_add_inflight(nscc_load(p), before - nscc_waiting(tx, total, mtu));
    nscc_store(p, nscc_on_ack(nscc_config(p), s, now, report >> 32, (stamp & NSCC_STAMP_CE) != 0ul, rtt));
}

NSCC_FN void nscc_nack(
    NSCC_DEVICE ulong *tx, ulong total, ulong mtu, ulong now, ulong ord, ulong sent, ulong meta
) {
    NSCC_DEVICE ulong *p = NSCC_ROW(tx);
    ulong rtt = nscc_round_trip(nscc_resends(tx, ord), (meta & (1ul << 35)) != 0ul, now, sent);
    nscc_store(p, nscc_on_nack(nscc_config(p), nscc_load(p), now, sel_size_of_ord(mtu, total, ord), rtt));
}
