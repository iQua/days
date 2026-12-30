// Protective Load Balancing (R29) for the Metal and the CUDA kernels: the rules of
// `executor/src/plb.rs` in the same order. One text for both, with values only and no address
// spaces. The file that includes it has `uint`, `ulong`, `spray_hash2`, `spray_hash4` and
// `SPRAY_TAG_HOP`, and defines PLB_FN if its functions need more than `inline`.
#if DAYS_PLB
#ifndef PLB_FN
#define PLB_FN inline
#endif

#define PLB_TAG_LABEL 0x504c425f4c41424cul
#define PLB_LABEL_COUNT 0x100000ul

struct PlbAck {
    uint acked;
    uint congested;
    uint congested_rounds;
    ulong moves;
    bool moved;
};

// delay * 2^16 > target * multiplier. The right side needs up to 96 bits. The delay is an integer,
// so it is enough to compare it with the whole part of target * multiplier / 2^16.
PLB_FN bool plb_congested(ulong delay_ns, ulong target_ns, uint multiplier_q16) {
    ulong high = (target_ns >> 32) * (ulong)multiplier_q16;
    ulong low = ((target_ns & 0xfffffffful) * (ulong)multiplier_q16) >> 16;
    ulong bound = (high << 16) + low;
    // A bound beyond 64 bits is above each delay.
    return (high >> 48) == 0ul && bound >= low && delay_ns > bound;
}

// One acknowledgment. The packets of a round and of one acknowledgment are below 2^46, so no
// product here needs more than 64 bits.
PLB_FN PlbAck plb_ack(
    uint multiplier_q16,
    uint threshold_q16,
    uint attempts,
    uint acked_before,
    uint congested_before,
    uint congested_rounds,
    ulong moves,
    ulong packets_acked,
    ulong delay_ns,
    ulong target_ns,
    ulong old_window_q16
) {
    ulong acked = (ulong)acked_before + packets_acked;
    ulong congested = (ulong)congested_before;
    if (plb_congested(delay_ns, target_ns, multiplier_q16)) {
        congested += packets_acked;
    }
    PlbAck next;
    next.acked = 0u;
    next.congested = 0u;
    next.congested_rounds = 0u;
    next.moves = moves;
    next.moved = false;
    if ((acked << 16) < old_window_q16) {
        next.acked = (uint)acked;
        next.congested = (uint)congested;
        next.congested_rounds = congested_rounds;
    } else if ((congested << 16) >= acked * (ulong)threshold_q16) {
        if ((ulong)congested_rounds + 1ul >= (ulong)attempts) {
            next.moves = moves + 1ul;
            next.moved = true;
        } else {
            next.congested_rounds = congested_rounds + 1u;
        }
    }
    return next;
}

PLB_FN uint plb_label(ulong seed, ulong data_key, ulong moves) {
    return (uint)(spray_hash2(seed, PLB_TAG_LABEL, data_key, moves) % PLB_LABEL_COUNT);
}

// Rank of the path of a label between two leaf switches. For feedback the caller exchanges the
// switches and passes the key of feedback. The links of a rank are those of a sprayed packet.
PLB_FN uint plb_rank(
    ulong fabric_kind,
    uint param_a,
    uint param_b,
    ulong seed,
    ulong key,
    uint src_sw,
    uint dst_sw,
    uint label
) {
    if (src_sw == dst_sw) {
        return 0u;
    }
    ulong width = (ulong)param_b;
    uint first = (uint)(
        spray_hash4(seed, SPRAY_TAG_HOP, key, (ulong)label, (ulong)src_sw, 0ul) % width);
    if (fabric_kind != 0ul || src_sw / param_b == dst_sw / param_b) {
        return first;
    }
    uint above = param_a + src_sw / param_b * param_b + first;
    uint second = (uint)(
        spray_hash4(seed, SPRAY_TAG_HOP, key, (ulong)label, (ulong)above, 1ul) % width);
    return first * param_b + second;
}
#endif
