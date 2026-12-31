// The steps of sack/bbr.rs. In an image with BBR each flow of the directory has a second row behind
// its rings: the number of places for records, a power of two, or 0 for a flow without BBR, then
// the words B_LIMIT to B_END, the state and the records. See device_bbr.rs.
enum BbrWord { B_SLOTS, B_LIMIT, B_SEED, B_KEY, B_RTT, B_TOKEN, B_ARMED, B_FIRST, B_END, B_STATE };
enum BbrInput { B_START, B_FEEDBACK, B_EXPIRY, B_TICK };
#define BBR_ROW(b) ((b) + 13 + 6 * (b)[S_CAP])
#define BBR_FLOW(flow_) (bbr_flow(flow_, params, tcp_state))
#define BBR_STATE_WORDS 56
#define TCP_PACING_TIMER_PACKET 34ul

// In the order of `Bbr`.
#define BBR_WORDS(X) \
    X(delivered) X(delivered_time) X(first_send_time) X(lost) X(inflight) X(app_limited) \
    X(cwnd_limited) X(lifetime_min_rtt) X(next_send) X(pacing_rate) X(send_quantum) X(waiting) \
    X(examined) X(round_count) X(next_round_delivered) X(drain_start_round) X(max_bw) \
    X(bw_previous) X(bw_current) X(bw_shortterm) X(bw) X(min_rtt) X(min_rtt_stamp) \
    X(inflight_longterm) X(inflight_shortterm) X(bw_latest) X(inflight_latest) \
    X(loss_round_delivered) X(loss_events_in_round) X(extra_acked_start) \
    X(extra_acked_delivered) X(extra_acked) X(full_bw) X(bw_probe_up_acked) \
    X(probe_up_acked_per_inc) X(rounds_since_probe_up) X(bw_probe_wait) X(cycle_stamp) X(picks) \
    X(prior_cwnd) X(probe_rtt_done_stamp) X(probe_rtt_cwnd) X(full_bw_count) \
    X(bw_probe_up_rounds) X(phase)
#define BBR_FLAGS(X) \
    X(round_start) X(idle_restart) X(loss_round_start) X(is_loss_in_round) X(full_bw_reached) \
    X(full_bw_now) X(is_bw_probe_stopping) X(check_probe_loss) X(prev_probe_too_high) \
    X(prev_probe_precautionary) X(min_rtt_expired) X(probe_rtt_timed) X(probe_rtt_round_done)

SACK_FN BbrState bbr_load(const SACK_DEV ulong *p) {
    BbrState s;
    for (uint i = 0; i < 10; ++i) s.extra_acked_filter[i] = p[i];
    ulong flags = p[10];
    p += 11;
#define X(name) s.name = *p++;
    BBR_WORDS(X)
#undef X
#define X(name) s.name = flags & 1; flags >>= 1;
    BBR_FLAGS(X)
#undef X
    return s;
}

SACK_FN void bbr_store(SACK_DEV ulong *p, BBR_REF(const BbrState) s) {
    for (uint i = 0; i < 10; ++i) p[i] = s.extra_acked_filter[i];
    ulong flags = 0, bit = 1;
#define X(name) flags |= s.name ? bit : 0; bit <<= 1;
    BBR_FLAGS(X)
#undef X
    p[10] = flags;
    p += 11;
#define X(name) *p++ = s.name;
    BBR_WORDS(X)
#undef X
}

SACK_FN bool bbr_flow(ulong flow, const SACK_DEV ulong *params, const SACK_DEV ulong *tcp_state) {
    if (SACK_FLOW == NONE) return false;
    const SACK_DEV ulong *b = tcp_state + SACK_FLOW;
    return BBR_ROW(b)[B_SLOTS] != 0;
}

SACK_FN ulong bbr_ceil(ulong a, ulong b) { return a / b + (a % b != 0 ? 1 : 0); }

SACK_FN SACK_DEV ulong *bbr_place(SACK_DEV ulong *p, ulong index) {
    return p + B_STATE + BBR_STATE_WORDS + 6 * (index & (p[B_SLOTS] - 1));
}

SACK_FN BbrPacket bbr_packet(const SACK_DEV ulong *q) {
    return {q[0], q[1], q[2], q[3], q[4], q[5]};
}

SACK_FN void bbr_deliver(SACK_DEV ulong *p, BBR_REF(BbrState) s, BBR_REF(const BbrFlow) f,
    BBR_REF(BbrSample) sample, ulong start, ulong stop, ulong now
) {
    ulong end = bbr_ceil(stop, f.smss);
    for (ulong i = bbr_ceil(start, f.smss); i < end; ++i) {
        SACK_DEV ulong *q = bbr_place(p, i);
        BbrPacket packet = bbr_packet(q);
        if (bbr_deliver_packet(s, f, packet, sample, i, now)) q[5] = packet.word;
    }
}

// The packets of the holes that the blocks fill, in ascending order.
SACK_FN void bbr_deliver_reported(SACK_DEV ulong *p, BBR_REF(BbrState) s, BBR_REF(const BbrFlow) f,
    BBR_REF(BbrSample) sample, SackRing r, const SACK_DEV ulong *blocks, ulong count, ulong una,
    ulong nxt, ulong now
) {
    SackRange sorted[4];
    uint n = 0;
    for (uint j = 0; j < count; ++j) {
        SackRange v = {max(blocks[2 + 2*j], una), min(blocks[3 + 2*j], nxt)};
        if (v.end <= v.start) continue;
        uint i = n++;
        for (; i && v.start < sorted[i - 1].start; --i) sorted[i] = sorted[i - 1];
        sorted[i] = v;
    }
    ulong from = 0;
    for (uint j = 0; j < n; ++j) {
        ulong stop = sorted[j].end;
        from = max(from, sorted[j].start);
        while (from < stop) {
            SackRange hole = sack_hole_from(r, from, stop);
            if (hole.start >= hole.end) break;
            // The hole can lie beyond the block.
            from = min(hole.end, stop);
            bbr_deliver(p, s, f, sample, min(hole.start, stop), from, now);
        }
    }
}

// The packets first..end that are in flight are lost, unless `once` and sent again.
SACK_FN void bbr_lose(SACK_DEV ulong *p, BBR_REF(BbrState) s, BBR_REF(const BbrFlow) f,
    ulong first, ulong end, bool once, ulong now
) {
    for (ulong i = first; i < end; ++i) {
        SACK_DEV ulong *q = bbr_place(p, i);
        BbrPacket packet = bbr_packet(q);
        if ((packet.word & (BBR_P_DELIVERED | BBR_P_LOST | (once ? BBR_P_AGAIN : 0))) != 0) continue;
        bbr_lose_packet(s, f, packet, i, now);
        q[5] = packet.word;
    }
}

SACK_FN bool bbr_note_sent(SACK_DEV ulong *p, BBR_REF(BbrState) s, BBR_REF(BbrFlow) f, ulong index,
    bool again, ulong now, ulong flow, SACK_DEV ulong *error, const SACK_DEV ulong *params,
    SACK_DEV ulong *tcp_state
) {
    ulong count = index + 1 - p[B_FIRST];
    // The planner reads the largest number of records where a flow without SACK has it.
    SACK_DEV ulong *most = tcp_state + params[P_TCP_LEDGER_META_OFFSET] +
        flow * TCP_LEDGER_META_WORDS + TCP_LEDGER_META_HIGH_WATER;
    *most = max(*most, min(count, p[B_LIMIT]));
    if (count > p[B_LIMIT]) {
        set_capacity_error(error, ARENA_TCP_SEGMENT_LEDGER, flow, p[B_LIMIT], count);
        return false;
    }
    SACK_DEV ulong *q = bbr_place(p, index);
    BbrPacket packet = bbr_packet(q);
    bbr_send(s, f, packet, index, again, now);
    q[0] = packet.send_time;
    q[1] = packet.first_send_time;
    q[2] = packet.delivered_time;
    q[3] = packet.delivered;
    q[4] = packet.lost;
    q[5] = packet.word;
    p[B_END] = max(p[B_END], index + 1);
    return true;
}

SACK_FN SackNext bbr_mode(const SACK_DEV ulong *g, const SACK_REF ulong *ctl) {
    if (ctl[CTL_PHASE] == TCP_FAST_RECOVERY) return S_RECOVERY;
    return g[G_TCP_HIGHEST_ACK] < ctl[CTL_RECOVERY_HIGH] ? S_AFTER_TIMEOUT : S_WAIT;
}

// Whether NextSeg () names a segment.
SACK_FN bool bbr_has_next(SACK_DEV ulong *b, const SACK_DEV ulong *g, const SACK_REF ulong *ctl) {
    ulong una = g[G_TCP_HIGHEST_ACK], nxt = g[G_TCP_NEXT];
    if (nxt < g[G_TCP_TOTAL]) return true;
    SackNext mode = bbr_mode(g, ctl);
    if (mode == S_WAIT) return false;
    SackRing r = sack_ring(b, 0);
    SackRange hole = sack_hole_from(r, max(una, b[S_HIGH_RXT]), nxt);
    if (mode == S_AFTER_TIMEOUT) return hole.start < hole.end && hole.start < ctl[CTL_RECOVERY_HIGH];
    if (hole.start < hole.end && r.p[1] && hole.start < sack_get(r, r.p[1] - 1).end) return true;
    hole = sack_last_hole(r, una, nxt);
    return b[S_RESCUE] < una && hole.start < hole.end;
}

// When the next packet leaves if no ACK comes before, or NONE.
SACK_FN ulong bbr_due(SACK_DEV ulong *b, const SACK_DEV ulong *g, const SACK_REF ulong *ctl,
    BBR_REF(const BbrState) s, BBR_REF(const BbrFlow) f
) {
    return bbr_has_room(s, f) && bbr_has_next(b, g, ctl) ? bbr_departure(s) : NONE;
}

// `on_ack` up to the packet that may leave. `advanced`: SND.UNA has moved.
SACK_FN bool bbr_ack(
    ulong node, ulong flow, const SACK_REF ulong *event, SACK_REF ulong *ctl,
    SACK_DEV ulong *b, SACK_DEV ulong *p, SACK_DEV ulong *g, BBR_REF(BbrState) s,
    BBR_REF(BbrFlow) f, BBR_REF(bool) advanced, SACK_DEV ulong *error,
    const SACK_DEV ulong *params, SACK_DEV ulong *tcp_state
) {
    ulong now = event[E_TIME], found = s.inflight, recover = ctl[CTL_RECOVERY_HIGH];
    ulong old = g[G_TCP_HIGHEST_ACK], nxt = g[G_TCP_NEXT], una = max(old, min(event[PK_META_0], nxt));
    SackNext before = bbr_mode(g, ctl);
    SackRing r = sack_ring(b, 0);
    bool option = (event[PK_KIND] & PK_KIND_MASK) == TCP_SACK_ACK_PACKET;
    ulong count = option ? event[PK_META_2] : 0;
    SACK_DEV ulong *blocks =
        option ? sack_slot(tcp_state, SACK_ROW(node), event[PK_ID], false) : nullptr;
    if (option && (!blocks || count > 4)) {
        set_semantic_error(error, 96, node);
        return false;
    }
    BbrSample sample = bbr_no_sample();
    bbr_deliver(p, s, f, sample, old, una, now);
    bbr_deliver_reported(p, s, f, sample, r, blocks, count, una, nxt, now);
    ulong rtt = max(sack_sub(now, event[option ? PK_META_1 : PK_META_2]), 1ul);
    bbr_sample_rtt(s, sample, rtt);
    bool fresh = sack_update(b, old, una, nxt, blocks, count, flow, error);
    if (error[L_ERROR]) return false;
    if (option) sack_erase(tcp_state, SACK_ROW(node), blocks);
    advanced = old < una;
    if (advanced) {
        ulong srtt = g[G_TCP_SRTT], var = g[G_TCP_RTTVAR];
        g[G_TCP_RTO] = update_rto(srtt, var, rtt);
        g[G_TCP_SRTT] = srtt;
        g[G_TCP_RTTVAR] = var;
        g[G_TCP_HIGHEST_ACK] = una;
        p[B_FIRST] = bbr_ceil(una, f.smss);
    }
    if (before != S_WAIT && recover <= una) {
        ctl[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
        b[S_AGAIN] = 0;
        f.recovering = false;
        bbr_restore_cwnd(s, f);
    }
    ulong first = max(p[B_FIRST], s.examined), end = first;
    while (end < p[B_END] && sack_is_lost(r, end * f.smss, f.smss)) ++end;
    bbr_lose(p, s, f, first, end, true, now);
    s.examined = max(s.examined, end);
    if (fresh && before != S_RECOVERY && bbr_mode(g, ctl) == S_WAIT && sack_is_lost(r, una, f.smss)) {
        // The packet at SND.UNA is the next one, and the window stays.
        bbr_save_cwnd(s, f);
        SackRange hole = sack_hole_from(r, una, nxt);
        if (hole.start >= hole.end) hole = {una, nxt};
        ctl[CTL_PHASE] = TCP_FAST_RECOVERY;
        ctl[CTL_RECOVERY_HIGH] = nxt;
        b[S_HIGH_RXT] = una;
        b[S_AGAIN] = 0;
        b[S_RESCUE] = hole.start + min(f.smss, hole.end - hole.start);
        f.recovering = true;
    }
    bbr_update_on_ack(s, f, sample, found, now);
    return true;
}

#ifdef __CUDACC__
__device__ __noinline__ bool bbr_step(
#else
[[gnu::noinline]] bool bbr_step(
#endif
    ulong node, ulong flow, const SACK_REF ulong *event, uint input,
    SACK_DEV ulong *error, const SACK_DEV ulong *params, SACK_DEV ulong *node_state,
    SACK_DEV ulong *generators, SACK_DEV ulong *fel_meta, SACK_DEV ulong *fel_records,
    SACK_DEV ulong *queue_meta, SACK_DEV ulong *queue_records, SACK_DEV ulong *remote_meta,
    SACK_DEV ulong *remote_staging, SACK_DEV ulong *stream_state, SACK_DEV ulong *stream_records,
    SACK_DEV ulong *summary, SACK_DEV ulong *observation_meta, SACK_DEV ulong *observed,
    SACK_DEV ulong *tcp_state
) {
    SACK_DEV ulong *g = generators + flow * GENERATOR_WORDS;
    SACK_DEV ulong *b = tcp_state + SACK_FLOW;
    SACK_DEV ulong *p = BBR_ROW(b);
    ulong ctl[12];
    for (uint i = 0; i < 12; ++i) ctl[i] = g[G_CONTROL + i];
    ulong now = event[E_TIME], smss = g[G_TCP_MSS];
    BbrFlow f = {p[B_SEED], p[B_KEY], smss, g[G_TCP_TOTAL], ctl[CTL_CWND], bbr_mode(g, ctl) != S_WAIT};
    BbrState s = input == B_START ? bbr_new(smss, p[B_RTT] != NONE, p[B_RTT], now)
        : bbr_load(p + B_STATE);
    bool restart = false, act = true;
    if (input == B_START) {
        if (g[G_TCP_NEXT] != 0) {
            // The first packet has left with the event that starts the flow.
            if (!bbr_note_sent(p, s, f, 0, false, now, flow, error, params, tcp_state)) return false;
            act = false;
        }
    } else if (input == B_TICK) {
        act = bbr_due(b, g, ctl, s, f) == now;
    } else {
        bbr_check_app_limited(s, f, g[G_TCP_TOTAL] <= g[G_TCP_NEXT]);
        if (input == B_FEEDBACK) {
            if (!bbr_ack(node, flow, event, ctl, b, p, g, s, f, restart, error, params, tcp_state))
                return false;
        } else {
            // All packets in flight are lost, and the one at SND.UNA is the next to leave.
            bbr_lose(p, s, f, p[B_FIRST], p[B_END], false, now);
            bbr_window_of_timeout(s, f);
            f.recovering = true;
            ctl[CTL_PHASE] = TCP_SLOW_START;
            ctl[CTL_RECOVERY_HIGH] = g[G_TCP_NEXT];
            SackRing r = sack_ring(b, 0);
            r.p[0] = r.p[1] = 0;
            b[S_AGAIN] = 0;
            b[S_HIGH_RXT] = g[G_TCP_HIGHEST_ACK];
            g[G_TCP_RTO] = min(saturating_mul_u64(g[G_TCP_RTO], 2), TCP_MAX_RTO);
        }
    }
    ulong una = g[G_TCP_HIGHEST_ACK];
    if (act && bbr_has_room(s, f) && bbr_departure(s) <= now) {
        SackNext mode = bbr_mode(g, ctl);
        SackSegment out = mode == S_WAIT ? sack_send_new(g, smss)
            : sack_next(b, g, mode, ctl[CTL_RECOVERY_HIGH]);
        if (out.size) {
            ulong stop = out.start + out.size, index = (stop - 1) / smss, start = index * smss;
            if (!bbr_note_sent(p, s, f, index, out.again, now, flow, error, params, tcp_state) ||
                !SACK_TCP(tcp_enqueue_attempt)(node, flow, start, stop - start, now, out.again,
                    event, error, params, node_state, generators, queue_meta, queue_records,
                    summary, observation_meta, observed, tcp_state)) return false;
            restart = restart || start == una;
        }
    }
    if (act || input == B_START) bbr_note_full_window(s, f);
    ctl[CTL_CWND] = f.cwnd;
    bbr_store(p + B_STATE, s);
    for (uint i = 0; i < 12; ++i) g[G_CONTROL + i] = ctl[i];
    g[G_TCP_FLIGHT] = g[G_TCP_NEXT] - una;
    g[G_TCP_DUP_ACKS] = ctl[CTL_DUP_ACKS];
    g[G_TCP_RECOVERY_HIGH] = ctl[CTL_RECOVERY_HIGH];
    ulong due = bbr_due(b, g, ctl, s, f);
    if ((restart || g[G_TCP_NEXT] <= una) && g[G_TCP_TIMER_ACTIVE]) {
        if (!heap_remove_timer(node, flow, g[G_TCP_TIMER_ATTEMPT], g[G_TCP_TIMER_DEADLINE],
                error, params, fel_meta, fel_records, stream_state, tcp_state)) return false;
        g[G_TCP_TIMER_ACTIVE] = 0;
    }
    if (!SACK_TCP(prepare_tcp_attempts)(node, flow, event, false, 0, false, false,
            error, params, node_state, generators, fel_meta, fel_records, queue_meta, queue_records,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, tcp_state)) return false;
    if (due == NONE || due == p[B_ARMED]) return true;
    p[B_ARMED] = due;
    ulong token[EVENT_WORDS];
    packet_clear(token);
    token[PK_ID] = p[B_TOKEN];
    token[PK_FLOW] = flow;
    token[PK_KIND] = TCP_PACING_TIMER_PACKET;
    return emit_child(node, event, node, PACING_TIMER, due, token, error, params, node_state,
        fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

#define BBR_STEP(input) \
    bbr_step(node, flow, event, input, error, params, node_state, generators, fel_meta, \
        fel_records, queue_meta, queue_records, remote_meta, remote_staging, stream_state, \
        stream_records, summary, observation_meta, observed, tcp_state)
