// Packet trimming (R31) for the Metal and the CUDA kernels: the rules of `executor/src/trim.rs` in
// the same order. One text for both, with values only and no address spaces. The file that includes
// it has `uint` and `ulong`, and defines TRIM_FN if its functions need more than `inline`.
#ifndef TRIM_FN
#define TRIM_FN inline
#endif

#if DAYS_TRIM
// What arrives.
#define TRIM_ARRIVES_DATA 0u
#define TRIM_ARRIVES_TRIMMED 1u
#define TRIM_ARRIVES_CONTROL 2u

// What becomes of it: for data the actions of `switch_admission_action`, then those of the class
// `high`.
#define TRIM_QUEUED 0u
#define TRIM_MARKED 1u
#define TRIM_DROPPED 2u
#define TRIM_HIGH 3u
#define TRIM_TRIMMED 4u

#define TRIM_REASON_TRIMMED 1u

struct TrimArrival {
    uint outcome;
    // The size of the packet from now on.
    ulong size_bytes;
    ulong high_bytes;
    ulong trimmed_packets;
};

// `decision` is that of the data queue, 0 to 2. For data that is dropped, `trimmable` says whether
// its flow has selective recovery. The caller moves the packet.
TRIM_FN TrimArrival trim_arrive(
    ulong trim_size_bytes,
    ulong trimmed_capacity_bytes,
    ulong control_capacity_bytes,
    ulong high_bytes,
    ulong trimmed_packets,
    uint arrives,
    uint decision,
    bool trimmable,
    ulong size_bytes
) {
    TrimArrival next;
    next.outcome = TRIM_HIGH;
    next.size_bytes = size_bytes;
    next.high_bytes = high_bytes;
    next.trimmed_packets = trimmed_packets;
    if (arrives == TRIM_ARRIVES_DATA) {
        if (decision != TRIM_DROPPED || !trimmable) {
            next.outcome = decision;
            return next;
        }
        next.outcome = TRIM_TRIMMED;
        // A packet that is already smaller keeps its length.
        next.size_bytes = size_bytes < trim_size_bytes ? size_bytes : trim_size_bytes;
    }
    ulong limit =
        arrives == TRIM_ARRIVES_CONTROL ? control_capacity_bytes : trimmed_capacity_bytes;
    if (next.size_bytes > limit || high_bytes > limit - next.size_bytes) {
        next.outcome = TRIM_DROPPED;
        next.size_bytes = size_bytes;
        return next;
    }
    next.high_bytes = high_bytes + next.size_bytes;
    if (next.outcome == TRIM_TRIMMED) {
        next.trimmed_packets = trimmed_packets + 1ul;
    }
    return next;
}

#define TRIM_ANSWER_INVALID 0u
#define TRIM_ANSWER_SILENT 1u
#define TRIM_ANSWER_NACK 2u

// The receiver's answer to a trimmed packet. The NACK takes over PSN, sent time, mark,
// retransmission and path choice of the packet, and has the size `sel_size_of_ord`.
TRIM_FN uint trim_answer(ulong mtu, ulong total, ulong window, ulong expected, ulong psn) {
    if (mtu == 0ul || psn >= total || psn % mtu != 0ul) {
        return TRIM_ANSWER_INVALID;
    }
    ulong ord = psn / mtu;
    bool outside = ord >= expected ? ord - expected >= window : expected - ord > window;
    return outside ? TRIM_ANSWER_SILENT : TRIM_ANSWER_NACK;
}

// The reason of that NACK.
TRIM_FN uint trim_reason(bool last_hop) {
    return last_hop ? 2u : TRIM_REASON_TRIMMED;
}

// Whether a NACK blocks the path choice that it carries. `acked`: the bit of its packet in the ring
// of acknowledgments, which counts only for a packet that has been sent.
TRIM_FN bool trim_blames_path(
    ulong una_ord,
    ulong high_ord,
    ulong ord,
    bool acked,
    uint reason,
    bool ce_echo
) {
    return ord >= una_ord && ord < high_ord && !acked &&
        (reason == TRIM_REASON_TRIMMED || ce_echo);
}
#endif

#if DAYS_MARK_AT_DEPARTURE
// The mark at departure, `leaving` of `executor/src/mark_point.rs`: whether a packet that leaves
// `behind` waiting bytes gets a mark. `scaled` is the high word of draw * span, as in
// `switch_admission_action`. At arrival this option leaves only the test of the capacity.
TRIM_FN bool mark_leaving(
    bool ecn_capable,
    ulong behind,
    ulong kmin,
    ulong kmax,
    ulong pmax_numerator,
    ulong scaled
) {
    return ecn_capable && behind >= kmin &&
        (behind >= kmax || scaled < pmax_numerator * (behind - kmin));
}
#endif
