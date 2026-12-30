// Mirrors sack.rs. Only the ring handles are local. The producer of a segment
// enqueues it immediately, in the same order as the Rust output vector.
enum SackField { S_CAP, S_AGAIN, S_HIGH_RXT, S_RESCUE, S_LIMITED, S_BY_TIMER, S_MARKED };
enum SackNext { S_WAIT, S_RECOVERY, S_AFTER_TIMEOUT, S_LIMIT };
struct SackSegment { ulong start, size; bool again; };

SACK_FN ulong sack_drop_below(SackRing r, ulong old, ulong una, ulong limit) {
    ulong count = 0, cursor = old, gone = 0;
    while (count < r.p[1]) {
        SackRange v = sack_get(r, count);
        if (v.end > una) break;
        gone += sack_below(cursor, v.start, limit);
        cursor = v.end;
        ++count;
    }
    sack_remove(r, 0, count);
    if (r.p[1]) {
        SackRange v = sack_get(r, 0);
        if (v.start < una) {
            gone += sack_below(cursor, v.start, limit);
            cursor = una;
            sack_set(r, 0, {una, v.end});
        }
    }
    return gone + sack_below(cursor, una, limit);
}

SACK_FN bool sack_update(SACK_DEV ulong *b, ulong old, ulong una, ulong nxt,
    SACK_DEV ulong *blocks, ulong count, ulong flow, SACK_DEV ulong *error
) {
    SackRing r = sack_ring(b, 0);
    if (old < una) {
        ulong gone = sack_drop_below(r, old, una, b[S_HIGH_RXT]);
        b[S_AGAIN] = sack_sub(b[S_AGAIN], gone);
    }
    bool fresh = false;
    for (uint j = 0; j < count; ++j) {
        SackRange v = {max(blocks[2 + 2*j], una), min(blocks[3 + 2*j], nxt)};
        if (v.end <= v.start) continue;
        ulong first = sack_first_ending_at(r, v.start);
        if (first < r.p[1]) {
            SackRange held = sack_get(r, first);
            if (held.start <= v.start && held.end >= v.end) continue;
        }
        ulong added = 0;
        ulong next = sack_absorb(r, first, v, b[S_HIGH_RXT], added);
        b[S_AGAIN] = sack_sub(b[S_AGAIN], added);
        if (!sack_replace(r, first, next, v, flow, error)) return false;
        fresh = true;
    }
    return fresh;
}

SACK_FN bool sack_enough(ulong n, ulong bytes, ulong mss) {
    return n >= 3 || (bytes > mss && bytes - mss > mss);
}

SACK_FN bool sack_is_lost(SackRing r, ulong octet, ulong mss) {
    ulong n = 0, bytes = 0;
    for (ulong i = r.p[1]; i; --i) {
        SackRange v = sack_get(r, i - 1);
        if (v.end <= octet + 1) break;
        bytes += v.end - max(v.start, octet + 1);
        if (sack_enough(++n, bytes, mss)) return true;
    }
    return false;
}

SACK_FN ulong sack_in_flight(SackRing r, ulong una, ulong nxt, ulong mss, ulong presumed) {
    ulong upper = nxt, n = 0, bytes = 0, pipe = 0;
    for (ulong i = r.p[1]; i; --i) {
        SackRange v = sack_get(r, i - 1);
        pipe += sack_sub(upper, max(v.end, presumed));
        bytes += v.end - v.start;
        if (sack_enough(++n, bytes, mss)) return pipe;
        upper = v.start;
    }
    return pipe + sack_sub(upper, max(una, presumed));
}

SACK_FN SackRange sack_hole_from(SackRing r, ulong from, ulong nxt) {
    if (from >= nxt) return {0, 0};
    ulong i = sack_first_ending_at(r, from + 1);
    if (i < r.p[1]) {
        SackRange v = sack_get(r, i);
        if (v.start <= from) {
            from = v.end;
            ++i;
        }
    }
    return {from, i < r.p[1] ? sack_get(r, i).start : nxt};
}

SACK_FN SackRange sack_last_hole(SackRing r, ulong una, ulong nxt) {
    ulong n = r.p[1];
    if (n) {
        SackRange v = sack_get(r, n - 1);
        if (v.end < nxt) return {v.end, nxt};
        nxt = v.start;
        if (n > 1) una = sack_get(r, n - 2).end;
    }
    return {una, nxt};
}

SACK_FN SackSegment sack_resend(SACK_DEV ulong *b, SackRange hole, ulong mss) {
    ulong size = min(mss, hole.end - hole.start);
    b[S_HIGH_RXT] = hole.start + size;
    b[S_AGAIN] += size;
    return {hole.start, size, true};
}

SACK_FN SackSegment sack_send_new(SACK_DEV ulong *g, ulong size) {
    ulong start = g[G_TCP_NEXT];
    size = min(size, g[G_TCP_TOTAL] - start);
    g[G_TCP_NEXT] = start + size;
    return {start, size, false};
}

SACK_FN SackSegment sack_next(SACK_DEV ulong *b, SACK_DEV ulong *g, SackNext next, ulong recover) {
    ulong una = g[G_TCP_HIGHEST_ACK], nxt = g[G_TCP_NEXT], mss = g[G_TCP_MSS];
    if (next == S_LIMIT) {
        SackSegment out = sack_send_new(g, mss);
        b[S_LIMITED] += out.size;
        return out;
    }
    SackRing r = sack_ring(b, 0);
    SackRange hole = sack_hole_from(r, max(una, b[S_HIGH_RXT]), nxt);
    if (next == S_AFTER_TIMEOUT) {
        hole.end = min(hole.end, recover);
        if (hole.start < hole.end) return sack_resend(b, hole, mss);
        return sack_send_new(g, mss);
    }
    bool candidate = hole.start < hole.end && r.p[1] &&
        hole.start < sack_get(r, r.p[1] - 1).end;
    if (candidate && sack_is_lost(r, hole.start, mss)) return sack_resend(b, hole, mss);
    if (nxt < g[G_TCP_TOTAL]) return sack_send_new(g, mss);
    if (candidate) return sack_resend(b, hole, mss);
    // Rescue only the tail of the last hole, once per recovery window.
    hole = sack_last_hole(r, una, nxt);
    if (una <= b[S_RESCUE] || hole.start >= hole.end) return {0, 0, false};
    b[S_RESCUE] = recover;
    ulong size = min(mss, hole.end - hole.start);
    return {hole.end - size, size, true};
}

SACK_FN void sack_advance(SACK_DEV ulong *b, SACK_DEV ulong *g, SACK_REF ulong *ctl,
    ulong edge, ulong now, ulong echo, bool ece
) {
    ulong bytes = edge - g[G_TCP_HIGHEST_ACK], nxt = g[G_TCP_NEXT];
    ulong sample = max(sack_sub(now, echo), 1ul);
    ulong srtt = g[G_TCP_SRTT], var = g[G_TCP_RTTVAR];
    g[G_TCP_RTO] = update_rto(srtt, var, sample);
    g[G_TCP_SRTT] = srtt;
    g[G_TCP_RTTVAR] = var;
    bool fast = ctl[CTL_PHASE] == TCP_FAST_RECOVERY;
    bool dctcp = ctl[CTL_KIND] == 0 && ctl[CTL_DCTCP_ALPHA] != 0;
    if (dctcp && ctl[CTL_DCTCP_WINDOW_END] < edge && (ctl[CTL_DCTCP_BYTES_MARKED] || ece) &&
        !ctl[CTL_RECOVERY_HIGH] && !fast) b[S_MARKED] = nxt;
    ulong window = ctl[CTL_CWND], recover = ctl[CTL_RECOVERY_HIGH];
    if (!dctcp || !dctcp_observe(ctl, bytes, edge, nxt, ece))
        controller_new_ack(ctl, bytes, now, sample, edge);
    if (fast && edge < recover) ctl[CTL_CWND] = window;
    g[G_TCP_HIGHEST_ACK] = edge;
    b[S_LIMITED] = 0;
}

SACK_FN SackSegment sack_enter(SACK_DEV ulong *b, SACK_DEV ulong *g, SACK_REF ulong *ctl) {
    ulong una = g[G_TCP_HIGHEST_ACK], nxt = g[G_TCP_NEXT], mss = g[G_TCP_MSS];
    ulong flight = sack_sub(nxt - una, b[S_LIMITED]);
    if (ctl[CTL_KIND] == 0 && ctl[CTL_DCTCP_ALPHA] && una < b[S_MARKED]) {
        ctl[CTL_PHASE] = TCP_FAST_RECOVERY;
        ctl[CTL_EXTRA_0] = 0;
    } else {
        ulong window = controller_cwnd_bytes(ctl);
        controller_fast_retransmit(ctl, min(flight, window));
        ctl[CTL_CWND] = ctl[CTL_KIND] ? min(ctl[CTL_SSTHRESH], CUBIC_MAX_WINDOW) : ctl[CTL_SSTHRESH];
    }
    ctl[CTL_RECOVERY_HIGH] = nxt;
    SackRange hole = sack_hole_from(sack_ring(b, 0), una, nxt);
    bool empty = hole.start >= hole.end;
    if (empty) hole = {una, nxt};
    b[S_AGAIN] = 0;
    SackSegment first = sack_resend(b, hole, mss);
    if (empty) b[S_AGAIN] = 0;
    b[S_RESCUE] = b[S_HIGH_RXT];
    return first;
}

SACK_FN SackSegment sack_timeout(SACK_DEV ulong *b, SACK_DEV ulong *g, SACK_REF ulong *ctl) {
    ulong una = g[G_TCP_HIGHEST_ACK], nxt = g[G_TCP_NEXT];
    ulong present = ctl[CTL_SSTHRESH];
    bool fast = ctl[CTL_PHASE] == TCP_FAST_RECOVERY;
    bool ordinary = !fast && una >= ctl[CTL_RECOVERY_HIGH];
    if (fast) ctl[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
    controller_timeout(ctl, nxt - una, nxt);
    if (una < b[S_BY_TIMER]) ctl[CTL_SSTHRESH] = present;
    else if (!ordinary) ctl[CTL_SSTHRESH] = min(present, ctl[CTL_SSTHRESH]);
    SackRing r = sack_ring(b, 0);
    r.p[0] = r.p[1] = 0;
    b[S_LIMITED] = b[S_AGAIN] = 0;
    SackSegment out = sack_resend(b, {una, nxt}, g[G_TCP_MSS]);
    b[S_BY_TIMER] = b[S_HIGH_RXT];
    g[G_TCP_RTO] = min(saturating_mul_u64(g[G_TCP_RTO], 2), TCP_MAX_RTO);
    return out;
}

SACK_FN bool sack_step(
    ulong node, ulong flow, const SACK_REF ulong *event, bool expiry, SACK_REF ulong *ctl,
    SACK_DEV ulong *error, const SACK_DEV ulong *params, SACK_DEV ulong *node_state,
    SACK_DEV ulong *generators, SACK_DEV ulong *fel_meta, SACK_DEV ulong *fel_records,
    SACK_DEV ulong *queue_meta, SACK_DEV ulong *queue_records, SACK_DEV ulong *remote_meta,
    SACK_DEV ulong *remote_staging, SACK_DEV ulong *stream_state, SACK_DEV ulong *stream_records,
    SACK_DEV ulong *summary, SACK_DEV ulong *observation_meta, SACK_DEV ulong *observed,
    SACK_DEV ulong *tcp_state
) {
    SACK_DEV ulong *g = generators + flow * GENERATOR_WORDS;
    SACK_DEV ulong *b = tcp_state + SACK_FLOW;
    ulong old = g[G_TCP_HIGHEST_ACK], nxt = g[G_TCP_NEXT], mss = g[G_TCP_MSS];
    ulong recover = ctl[CTL_RECOVERY_HIGH];
    SackRing r = sack_ring(b, 0);
    SackSegment first = {0, 0, false};
    SackNext next = S_WAIT;
    bool fill = false;
    if (expiry) {
        first = sack_timeout(b, g, ctl);
    } else {
        bool fast = ctl[CTL_PHASE] == TCP_FAST_RECOVERY;
        bool option = (event[PK_KIND] & PK_KIND_MASK) == TCP_SACK_ACK_PACKET;
        ulong edge = min(event[PK_META_0], nxt);
        if (old < edge) {
            sack_advance(b, g, ctl, edge, event[E_TIME], event[option ? PK_META_1 : PK_META_2],
                (event[PK_KIND] & PK_ECN_FLAG) != 0);
        }
        SACK_DEV ulong *blocks = option ? sack_slot(tcp_state, SACK_ROW(node), event[PK_ID], false) : nullptr;
        if (option && (!blocks || event[PK_META_2] > 4)) {
            set_semantic_error(error, 96, node);
            return false;
        }
        ulong una = g[G_TCP_HIGHEST_ACK];
        bool fresh = sack_update(b, old, una, nxt, blocks, option ? event[PK_META_2] : 0, flow, error);
        if (error[L_ERROR]) return false;
        if (option) sack_erase(tcp_state, SACK_ROW(node), blocks);
        if (fast) {
            if (una < recover) next = S_RECOVERY;
            else {
                b[S_AGAIN] = 0;
                fill = true;
            }
        } else {
            if (fresh) ctl[CTL_DUP_ACKS] = saturating_add_u64(ctl[CTL_DUP_ACKS], 1);
            recover = ctl[CTL_RECOVERY_HIGH];
            if (una < recover) next = S_AFTER_TIMEOUT;
            else if (fresh && (ctl[CTL_DUP_ACKS] >= 3 || sack_is_lost(r, una, mss))) {
                first = sack_enter(b, g, ctl);
                next = S_RECOVERY;
                recover = nxt;
            } else {
                fill = old < edge;
                if (fresh) next = S_LIMIT;
            }
        }
    }
    // Emit the initial repair, fill on an advance, then send under the pipe bound.
    ulong una = g[G_TCP_HIGHEST_ACK], window = controller_cwnd_bytes(ctl);
    bool restart = old < una;
    ulong room = fill ? sack_sub(window, nxt - una) : 0;
    bool measure_pipe = next != S_WAIT;
    ulong pipe = 0;
    while (true) {
        SackSegment out;
        if (first.size) {
            out = first;
            first.size = 0;
        } else if (room && g[G_TCP_NEXT] < g[G_TCP_TOTAL]) {
            ulong whole = min(mss, g[G_TCP_TOTAL] - g[G_TCP_NEXT]);
            if (ctl[CTL_KIND] && whole > room) {
                room = 0;
                continue;
            }
            out = sack_send_new(g, min(room, whole));
            room -= out.size;
        } else {
            if (next == S_WAIT) break;
            if (measure_pipe) {
                pipe = sack_in_flight(r, una, g[G_TCP_NEXT], mss, next == S_AFTER_TIMEOUT ? recover : 0);
                if (next != S_LIMIT) pipe = saturating_add_u64(pipe, b[S_AGAIN]);
                measure_pipe = false;
            }
            if (window < mss || pipe > window - mss) break;
            out = sack_next(b, g, next, recover);
            if (!out.size) break;
            pipe += out.size;
        }
        if (out.start == una) restart = true;
        if (!SACK_TCP(tcp_enqueue_attempt)(node, flow, out.start, out.size, event[E_TIME],
                out.again, event, error, params, node_state, generators, queue_meta, queue_records,
                summary, observation_meta, observed, tcp_state)) return false;
    }
#ifndef __CUDACC__
    for (uint i = 0; i < 12; ++i) g[G_CONTROL + i] = ctl[i];
#endif
    g[G_TCP_FLIGHT] = g[G_TCP_NEXT] - una;
    g[G_TCP_DUP_ACKS] = ctl[CTL_DUP_ACKS];
    g[G_TCP_RECOVERY_HIGH] = ctl[CTL_RECOVERY_HIGH];
    if ((restart || g[G_TCP_NEXT] <= una) && g[G_TCP_TIMER_ACTIVE]) {
        if (!heap_remove_timer(node, flow, g[G_TCP_TIMER_ATTEMPT], g[G_TCP_TIMER_DEADLINE],
                error, params, fel_meta, fel_records, stream_state, tcp_state)) return false;
        g[G_TCP_TIMER_ACTIVE] = 0;
    }
    return SACK_TCP(prepare_tcp_attempts)(node, flow, event, false, 0, false, g[G_STATUS] == 0,
        error, params, node_state, generators, fel_meta, fel_records, queue_meta, queue_records,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, tcp_state);
}
