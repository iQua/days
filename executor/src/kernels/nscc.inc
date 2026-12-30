// NSCC (R42) for the Metal and the CUDA kernels: the rules of `executor/src/nscc.rs` in the same
// order. One text for both, with values only and no address spaces. The file that includes it has
// `uint` and `ulong`, defines NSCC_MULHI(a, b) as the high 64 bits of a product, and defines NSCC_FN
// if its functions need more than `inline`. `nscc::admits` has bounded each product before the run.
#if DAYS_NSCC
#ifndef NSCC_FN
#define NSCC_FN inline
#endif

#define NSCC_NEAR_ZERO_NS 1000ul
#define NSCC_MAX_TIME_NS 0x1fffffffffful
#define NSCC_STAMP_DEPARTED (1ul << 41)
#define NSCC_STAMP_CE (1ul << 42)
#define NSCC_STAMP_RETRANSMISSION (1ul << 43)
// A round trip that is not known.
#define NSCC_NO_ROUND_TRIP 0xfffffffffffffffful

struct NsccConfig {
    ulong link_bps;
    ulong mtu_bytes;
    ulong base_rtt_ns;
    ulong target_ns;
    ulong qa_threshold_ns;
    ulong bdp_bytes;
    ulong fair_increase;
    ulong proportional_q16;
    ulong eta_bytes;
};

// `inflight` is a number in two's complement.
struct NsccState {
    ulong cwnd;
    ulong inflight;
    ulong base_rtt_ns;
    ulong max_wnd;
    ulong achieved_bytes;
    ulong received_bytes;
    ulong fi_count;
    ulong qa_end_ns;
    ulong bytes_to_ignore;
    ulong bytes_ignored;
    ulong inc_bytes;
    ulong last_adjust_ns;
    ulong last_dec_ns;
    ulong avg_delay_q16;
    ulong prev_rcvd_units;
    uint trigger_qa;
    uint increase_mode;
};

struct NsccAdapted {
    NsccState state;
    bool done;
};

NSCC_FN ulong nscc_max(ulong a, ulong b) {
    return a > b ? a : b;
}

NSCC_FN ulong nscc_min(ulong a, ulong b) {
    return a < b ? a : b;
}

// a - b, and zero if b is larger.
NSCC_FN ulong nscc_less(ulong a, ulong b) {
    return a > b ? a - b : 0ul;
}

NSCC_FN ulong nscc_max_window(ulong link_bps, ulong mtu_bytes, ulong rtt_ns) {
    ulong whole = 3ul * rtt_ns * (link_bps / 1000000000ul);
    ulong rest = 3ul * rtt_ns * (link_bps % 1000000000ul) / 1000000000ul;
    return nscc_max((whole + rest) / 16ul, mtu_bytes);
}

// How often the packet was sent again: 0, 1, 2 for more, or 3 for a packet acknowledged before.
NSCC_FN ulong nscc_round_trip(uint resends, bool retransmission, ulong now_ns, ulong sent_ns) {
    return resends == (retransmission ? 1u : 0u) ? nscc_less(now_ns, sent_ns) : NSCC_NO_ROUND_TRIP;
}

NSCC_FN NsccState nscc_update_base_rtt(NsccConfig c, NsccState s, ulong rtt_ns) {
    if (rtt_ns < s.base_rtt_ns) {
        s.base_rtt_ns = rtt_ns;
        s.max_wnd = nscc_max_window(c.link_bps, c.mtu_bytes, rtt_ns);
    }
    return s;
}

NSCC_FN NsccAdapted nscc_quick_adapt(
    NsccConfig c, NsccState s, ulong now_ns, bool loss, bool marked, ulong delay_ns
) {
    NsccAdapted out;
    out.done = true;
    if (marked && s.bytes_ignored < s.bytes_to_ignore) {
        s.inc_bytes = 0ul;
        s.received_bytes = 0ul;
        out.state = s;
        return out;
    }
    if (now_ns < s.qa_end_ns) {
        out.done = false;
        out.state = s;
        return out;
    }
    out.done = s.qa_end_ns != 0ul
        && (s.trigger_qa != 0u || loss || delay_ns > c.qa_threshold_ns)
        && s.achieved_bytes < s.max_wnd / 8ul;
    if (out.done) {
        s.cwnd = nscc_max(s.achieved_bytes, c.mtu_bytes);
        s.bytes_to_ignore = (s.inflight >> 63) != 0ul ? 0ul : s.inflight;
        s.bytes_ignored = 0ul;
        s.trigger_qa = 0u;
        s.inc_bytes = 0ul;
        s.received_bytes = 0ul;
    }
    s.achieved_bytes = 0ul;
    s.qa_end_ns = now_ns + s.base_rtt_ns + c.target_ns;
    out.state = s;
    return out;
}

NSCC_FN NsccState nscc_proportional_increase(
    NsccConfig c, NsccState s, ulong newly, ulong delay_ns
) {
    if (delay_ns >= NSCC_NEAR_ZERO_NS) {
        s.fi_count = 0ul;
        s.increase_mode = 0u;
    } else {
        s.fi_count += newly;
        if (s.fi_count > s.cwnd || s.increase_mode != 0u) {
            s.cwnd = nscc_min(s.cwnd + newly * c.bdp_bytes / 600000ul, s.max_wnd);
            s.increase_mode = 1u;
        }
    }
    if (s.increase_mode == 0u) {
        ulong slope = c.proportional_q16 * (c.target_ns - delay_ns);
        s.inc_bytes += (NSCC_MULHI(slope, newly) << 48) | ((slope * newly) >> 16);
    }
    return s;
}

NSCC_FN NsccState nscc_multiplicative_decrease(NsccConfig c, NsccState s, ulong now_ns) {
    s.increase_mode = 0u;
    s.fi_count = 0ul;
    ulong average = s.avg_delay_q16 >> 16;
    if (average > c.target_ns && nscc_less(now_ns, s.last_dec_ns) > s.base_rtt_ns) {
        ulong cwnd = 3ul * average >= 8ul * c.target_ns
            ? s.cwnd / 2ul
            : s.cwnd * (average + 4ul * c.target_ns) / (5ul * average);
        s.cwnd = nscc_max(cwnd, c.mtu_bytes);
        s.last_dec_ns = now_ns;
    }
    return s;
}

NSCC_FN NsccState nscc_fulfill(NsccConfig c, NsccState s, ulong now_ns) {
    bool late = nscc_less(now_ns, s.last_adjust_ns) >= c.base_rtt_ns;
    if (late || s.received_bytes > 8ul * c.mtu_bytes) {
        ulong cwnd = s.cwnd + s.inc_bytes / s.cwnd;
        if (late) {
            cwnd += c.eta_bytes;
            s.last_adjust_ns = now_ns;
        }
        s.cwnd = nscc_min(cwnd, s.max_wnd);
        s.inc_bytes = 0ul;
        s.received_bytes = 0ul;
    }
    return s;
}

// `round_trip_ns` is NSCC_NO_ROUND_TRIP if it is not clear which copy was answered.
NSCC_FN NsccState nscc_on_ack(
    NsccConfig c, NsccState s, ulong now_ns, ulong rcvd_units, bool marked, ulong round_trip_ns
) {
    ulong newly = nscc_less(rcvd_units, s.prev_rcvd_units) * 256ul;
    s.prev_rcvd_units = nscc_max(s.prev_rcvd_units, rcvd_units);
    s.inflight -= newly;
    s.bytes_ignored += newly;
    s.received_bytes += newly;
    s.achieved_bytes += newly;
    if (round_trip_ns == NSCC_NO_ROUND_TRIP) {
        return s;
    }
    s = nscc_update_base_rtt(c, s, round_trip_ns);
    ulong delay_ns = round_trip_ns - s.base_rtt_ns;
    s.avg_delay_q16 = (79ul * s.avg_delay_q16 + (delay_ns << 16)) / 80ul;
    NsccAdapted adapted = nscc_quick_adapt(c, s, now_ns, false, marked, delay_ns);
    s = adapted.state;
    if (adapted.done) {
        return s;
    }
    if (delay_ns >= c.target_ns) {
        if (marked) {
            s = nscc_multiplicative_decrease(c, s, now_ns);
        } else {
            s.inc_bytes += c.fair_increase * newly;
        }
    } else if (!marked) {
        s = nscc_proportional_increase(c, s, newly, delay_ns);
    }
    return nscc_fulfill(c, s, now_ns);
}

NSCC_FN NsccState nscc_on_nack(
    NsccConfig c, NsccState s, ulong now_ns, ulong bytes, ulong round_trip_ns
) {
    s.inflight -= bytes;
    if (round_trip_ns != NSCC_NO_ROUND_TRIP) {
        s = nscc_update_base_rtt(c, s, round_trip_ns);
    }
    s.avg_delay_q16 = (79ul * s.avg_delay_q16 + (c.base_rtt_ns << 16)) / 80ul;
    s.bytes_ignored += bytes;
    s.trigger_qa = 1u;
    NsccAdapted adapted = nscc_quick_adapt(c, s, now_ns, true, true, 0ul);
    s = adapted.state;
    if (!adapted.done) {
        s.cwnd = nscc_max(nscc_less(s.cwnd, bytes), c.mtu_bytes);
    }
    return s;
}

NSCC_FN NsccState nscc_on_inferred_loss(NsccConfig c, NsccState s, ulong bytes) {
    s.cwnd = nscc_max(nscc_less(s.cwnd, bytes), c.mtu_bytes);
    s.bytes_ignored += bytes;
    s.inflight -= bytes;
    return s;
}

// A packet leaves, or packets that were taken for lost are acknowledged after all.
NSCC_FN NsccState nscc_add_inflight(NsccState s, ulong bytes) {
    s.inflight += bytes;
    return s;
}

NSCC_FN bool nscc_can_send(NsccConfig c, NsccState s) {
    // Both sides fit in 63 bits, so adding 2^63 to each orders the signed numbers.
    return s.inflight + c.mtu_bytes + (1ul << 63) <= s.cwnd + (1ul << 63);
}

// The bytes of the packets that wait to be sent again. `last_waits` says whether the last packet of
// the flow is one of them; it has `last_bytes`.
NSCC_FN ulong nscc_waiting_bytes(ulong count, bool last_waits, ulong mtu_bytes, ulong last_bytes) {
    return last_waits ? (count - 1ul) * mtu_bytes + last_bytes : count * mtu_bytes;
}

// The third word of the ACK while it waits in its host. `trigger_offset` has 16 bits.
NSCC_FN ulong nscc_stamp(uint trigger_offset, ulong on_way_ns, bool ce_echo, bool retransmission) {
    return ((ulong)(trigger_offset & 0xffffu) << 48) | (on_way_ns & NSCC_MAX_TIME_NS)
        | (ce_echo ? NSCC_STAMP_CE : 0ul) | (retransmission ? NSCC_STAMP_RETRANSMISSION : 0ul);
}

// The ACK leaves its host. Zero, which is no stamp of an ACK that has left, if it has left before
// or if the time does not fit.
NSCC_FN ulong nscc_depart(ulong stamp, ulong now_ns) {
    ulong on_way_ns = stamp & NSCC_MAX_TIME_NS;
    if ((stamp & NSCC_STAMP_DEPARTED) != 0ul || now_ns < on_way_ns
        || now_ns - on_way_ns > NSCC_MAX_TIME_NS) {
        return 0ul;
    }
    return (stamp - on_way_ns + (now_ns - on_way_ns)) | NSCC_STAMP_DEPARTED;
}

// The packet that the ACK answers.
NSCC_FN ulong nscc_trigger_ord(uint expected_ord, ulong stamp) {
    ulong bits = stamp >> 48;
    return bits < 0x8000ul
        ? (ulong)expected_ord + bits
        : nscc_less((ulong)expected_ord, 0x10000ul - bits);
}
#endif
