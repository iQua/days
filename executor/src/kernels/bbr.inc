// BBR version 3 (R44) for the Metal and the CUDA kernels: the rules of `executor/src/bbr.rs` in the
// same order. One text for both, with values only and no address spaces: a kernel loads the record,
// calls a function and stores what it returns. The file that includes it has `uint`, `ulong`,
// `mulhi`, `u128_div_u64`, `spray_hash2` and BBR_REF(type), a reference to a local variable. It
// defines BBR_FN if its functions need more than `inline`.
#if DAYS_BBR
#ifndef BBR_FN
#define BBR_FN inline
#endif

#define BBR_INF 0xfffffffffffffffful
#define BBR_SECOND 1000000000ul
#define BBR_MILLI 1000000ul
#define BBR_TICK 1024ul
#define BBR_TAG_ROUNDS 0x4242525f524e4453ul
#define BBR_TAG_WAIT 0x4242525f57414954ul

#define BBR_STARTUP 0u
#define BBR_DRAIN 1u
#define BBR_DOWN 2u
#define BBR_CRUISE 3u
#define BBR_REFILL 4u
#define BBR_UP 5u
#define BBR_PROBE_RTT 6u

// The flags of a packet, below P.tx_in_flight.
#define BBR_P_APP_LIMITED 1ul
#define BBR_P_DELIVERED 2ul
#define BBR_P_LOST 4ul
#define BBR_P_AGAIN 8ul

struct BbrFlow {
    ulong seed;
    ulong key;
    ulong smss;
    ulong total;
    ulong cwnd;
    bool recovering;
};

struct BbrPacket {
    ulong send_time;
    ulong first_send_time;
    ulong delivered_time;
    ulong delivered;
    ulong lost;
    ulong word;
};

struct BbrSample {
    bool has_data;
    bool app_limited;
    ulong newly_acked;
    ulong rtt;
    ulong prior_delivered;
    ulong prior_lost;
    ulong tx_in_flight;
    ulong send_elapsed;
    ulong ack_elapsed;
    ulong last_acked_id;
    ulong delivered;
    ulong lost;
    ulong rate;
};

struct BbrState {
    ulong delivered;
    ulong delivered_time;
    ulong first_send_time;
    ulong lost;
    ulong inflight;
    ulong app_limited;
    ulong cwnd_limited;
    ulong lifetime_min_rtt;
    ulong next_send;
    ulong pacing_rate;
    ulong send_quantum;
    ulong waiting;
    ulong examined;
    ulong round_count;
    ulong next_round_delivered;
    ulong drain_start_round;
    ulong max_bw;
    ulong bw_previous;
    ulong bw_current;
    ulong bw_shortterm;
    ulong bw;
    ulong min_rtt;
    ulong min_rtt_stamp;
    ulong inflight_longterm;
    ulong inflight_shortterm;
    ulong bw_latest;
    ulong inflight_latest;
    ulong loss_round_delivered;
    ulong loss_events_in_round;
    ulong extra_acked_start;
    ulong extra_acked_delivered;
    ulong extra_acked;
    ulong extra_acked_filter[10];
    ulong full_bw;
    ulong bw_probe_up_acked;
    ulong probe_up_acked_per_inc;
    ulong rounds_since_probe_up;
    ulong bw_probe_wait;
    ulong cycle_stamp;
    ulong picks;
    ulong prior_cwnd;
    ulong probe_rtt_done_stamp;
    ulong probe_rtt_cwnd;
    uint full_bw_count;
    uint bw_probe_up_rounds;
    uint phase;
    bool round_start;
    bool idle_restart;
    bool loss_round_start;
    bool is_loss_in_round;
    bool full_bw_reached;
    bool full_bw_now;
    bool is_bw_probe_stopping;
    bool check_probe_loss;
    bool prev_probe_too_high;
    bool prev_probe_precautionary;
    bool min_rtt_expired;
    bool probe_rtt_timed;
    bool probe_rtt_round_done;
};

BBR_FN ulong bbr_min(ulong a, ulong b) { return a < b ? a : b; }
BBR_FN ulong bbr_max(ulong a, ulong b) { return a < b ? b : a; }
BBR_FN ulong bbr_less(ulong a, ulong b) { return a > b ? a - b : 0ul; }
BBR_FN ulong bbr_add(ulong a, ulong b) { return a + b < a ? BBR_INF : a + b; }

// (left * right + more) / divisor, at most 2^64 - 1. It is 0 for the divisor 0.
BBR_FN ulong bbr_quotient(ulong left, ulong right, ulong divisor, ulong more) {
    if (divisor == 0ul) {
        return 0ul;
    }
    ulong product = left * right;
    ulong low = product + more;
    ulong high = mulhi(left, right) + (low < product ? 1ul : 0ul);
    if (high == 0ul) {
        return low / divisor;
    }
    if (high >= divisor) {
        return BBR_INF;
    }
    ulong quotient;
    ulong above;
    u128_div_u64(low, high, divisor, quotient, above);
    return quotient;
}

BBR_FN ulong bbr_mul_div(ulong left, ulong right, ulong divisor) {
    return bbr_quotient(left, right, divisor, 0ul);
}

BBR_FN ulong bbr_mul_div_up(ulong left, ulong right, ulong divisor) {
    return bbr_quotient(left, right, divisor, divisor - 1ul);
}

BBR_FN ulong bbr_initial_cwnd(ulong smss) {
    return bbr_min(10ul * smss, bbr_max(2ul * smss, 14600ul));
}

BBR_FN ulong bbr_packet_size(BBR_REF(const BbrFlow) flow, ulong index) {
    return bbr_min(flow.smss, bbr_less(flow.total, index * flow.smss));
}

BBR_FN bool bbr_inflight_too_high(ulong lost, ulong tx_in_flight) {
    return lost > tx_in_flight / 50ul;
}

#define BBR_B BBR_REF(BbrState) b
#define BBR_CB BBR_REF(const BbrState) b
#define BBR_F BBR_REF(BbrFlow) flow
#define BBR_CF BBR_REF(const BbrFlow) flow
#define BBR_CS BBR_REF(const BbrSample) sample

// Volumes of the model.

BBR_FN ulong bbr_pacing_gain(uint phase) {
    switch (phase) {
        case BBR_STARTUP: return 277ul;
        case BBR_DRAIN: return 50ul;
        case BBR_DOWN: return 90ul;
        case BBR_UP: return 125ul;
        default: return 100ul;
    }
}

BBR_FN ulong bbr_cwnd_gain(uint phase) {
    return phase == BBR_UP ? 225ul : phase == BBR_PROBE_RTT ? 50ul : 200ul;
}

BBR_FN bool bbr_in_probe_bw(uint phase) { return phase >= BBR_DOWN && phase <= BBR_UP; }

BBR_FN ulong bbr_bdp_of(BBR_CB, ulong bw) {
    return b.min_rtt == BBR_INF ? 0ul : bbr_mul_div_up(bw, b.min_rtt, BBR_SECOND);
}

BBR_FN ulong bbr_bdp_multiple(BBR_CB, ulong smss, ulong bw, ulong gain) {
    return b.min_rtt == BBR_INF ? bbr_initial_cwnd(smss) : bbr_mul_div(bbr_bdp_of(b, bw), gain, 100ul);
}

BBR_FN ulong bbr_quantization_budget(BBR_CB, ulong smss, ulong cap) {
    ulong budget = bbr_max(bbr_max(cap, 3ul * b.send_quantum), 4ul * smss);
    return b.phase == BBR_UP ? bbr_add(budget, 2ul * smss) : budget;
}

BBR_FN ulong bbr_inflight_for(BBR_CB, ulong smss, ulong bw) {
    return bbr_quantization_budget(b, smss, bbr_bdp_multiple(b, smss, bw, 100ul));
}

BBR_FN ulong bbr_target_inflight(BBR_CB, BBR_CF) {
    return bbr_min(bbr_bdp_of(b, b.bw), flow.cwnd);
}

BBR_FN ulong bbr_inflight_with_headroom(BBR_CB, ulong smss) {
    ulong limit = b.inflight_longterm;
    if (limit == BBR_INF) {
        return BBR_INF;
    }
    ulong headroom = bbr_max(bbr_mul_div(limit, 15ul, 100ul), smss);
    return bbr_max(bbr_less(limit, headroom), 4ul * smss);
}

BBR_FN bool bbr_is_cwnd_limited(BBR_CB) { return b.delivered <= b.cwnd_limited; }

// Application-limited phases and the window.

BBR_FN void bbr_mark_app_limited(BBR_B) { b.app_limited = bbr_max(b.delivered + b.inflight, 1ul); }

BBR_FN void bbr_check_app_limited(BBR_B, BBR_CF, bool all_sent) {
    if (all_sent && b.inflight < flow.cwnd && b.waiting == 0ul) {
        bbr_mark_app_limited(b);
    }
}

BBR_FN void bbr_save_cwnd(BBR_B, BBR_CF) {
    b.prior_cwnd = !flow.recovering && b.phase != BBR_PROBE_RTT
        ? flow.cwnd : bbr_max(b.prior_cwnd, flow.cwnd);
}

BBR_FN void bbr_restore_cwnd(BBR_CB, BBR_F) { flow.cwnd = bbr_max(flow.cwnd, b.prior_cwnd); }

// Rounds, resets and transitions.

BBR_FN void bbr_start_round(BBR_B) { b.next_round_delivered = b.delivered; }

BBR_FN void bbr_reset_full_bw(BBR_B, ulong baseline) {
    b.full_bw = baseline;
    b.full_bw_count = 0u;
    b.full_bw_now = false;
}

BBR_FN void bbr_reset_short_term(BBR_B) {
    b.bw_shortterm = BBR_INF;
    b.inflight_shortterm = BBR_INF;
}

BBR_FN void bbr_start_down(BBR_B, BBR_CF, ulong now) {
    b.is_loss_in_round = false;
    b.loss_events_in_round = 0ul;
    b.bw_latest = 0ul;
    b.inflight_latest = 0ul;
    b.probe_up_acked_per_inc = BBR_INF;
    b.rounds_since_probe_up = spray_hash2(flow.seed, BBR_TAG_ROUNDS, flow.key, b.picks) % 2ul;
    b.bw_probe_wait =
        2ul * BBR_SECOND + spray_hash2(flow.seed, BBR_TAG_WAIT, flow.key, b.picks) % BBR_SECOND;
    b.picks += 1ul;
    b.cycle_stamp = now;
    b.is_bw_probe_stopping = true;
    bbr_start_round(b);
    b.phase = BBR_DOWN;
}

BBR_FN void bbr_start_refill(BBR_B) {
    bbr_reset_short_term(b);
    b.bw_probe_up_rounds = 0u;
    b.bw_probe_up_acked = 0ul;
    b.prev_probe_precautionary = false;
    b.is_bw_probe_stopping = false;
    bbr_start_round(b);
    b.phase = BBR_REFILL;
}

BBR_FN void bbr_raise_slope(BBR_B, BBR_CF) {
    b.probe_up_acked_per_inc = bbr_max(flow.cwnd >> b.bw_probe_up_rounds, flow.smss);
    b.bw_probe_up_rounds = b.bw_probe_up_rounds < 30u ? b.bw_probe_up_rounds + 1u : 30u;
}

// The rate sample.

BBR_FN BbrSample bbr_no_sample() {
    BbrSample sample;
    sample.has_data = false;
    sample.app_limited = false;
    sample.newly_acked = 0ul;
    sample.rtt = 0ul;
    sample.prior_delivered = 0ul;
    sample.prior_lost = 0ul;
    sample.tx_in_flight = 0ul;
    sample.send_elapsed = 0ul;
    sample.ack_elapsed = 0ul;
    sample.last_acked_id = 0ul;
    sample.delivered = 0ul;
    sample.lost = 0ul;
    sample.rate = 0ul;
    return sample;
}

// One packet that an ACK covers: the body of the loop of `Bbr::deliver`. The caller stores
// `packet.word` if this returns true.
BBR_FN bool bbr_deliver_packet(
    BBR_B, BBR_CF, BBR_REF(BbrPacket) packet, BBR_REF(BbrSample) sample, ulong index, ulong now
) {
    ulong word = packet.word;
    if ((word & BBR_P_DELIVERED) != 0ul) {
        return false;
    }
    packet.word = word | BBR_P_DELIVERED;
    ulong size = bbr_packet_size(flow, index);
    ulong stop = index * flow.smss + size;
    sample.newly_acked += size;
    b.delivered += size;
    b.delivered_time = now;
    if ((word & BBR_P_LOST) != 0ul) {
        b.waiting = bbr_less(b.waiting, 1ul);
    } else {
        b.inflight = bbr_less(b.inflight, size);
    }
    if (!sample.has_data || packet.send_time > b.first_send_time ||
        (packet.send_time == b.first_send_time && stop > sample.last_acked_id)) {
        b.first_send_time = packet.send_time;
        sample.has_data = true;
        sample.prior_delivered = packet.delivered;
        sample.prior_lost = packet.lost;
        sample.tx_in_flight = word >> 4;
        sample.app_limited = (word & BBR_P_APP_LIMITED) != 0ul;
        sample.send_elapsed = bbr_less(packet.send_time, packet.first_send_time);
        sample.ack_elapsed = bbr_less(now, packet.delivered_time);
        sample.last_acked_id = stop;
    }
    return true;
}

BBR_FN void bbr_sample_rtt(BBR_B, BBR_REF(BbrSample) sample, ulong rtt) {
    if (sample.has_data) {
        sample.rtt = rtt;
        b.lifetime_min_rtt = bbr_min(b.lifetime_min_rtt, rtt);
    }
}

BBR_FN void bbr_generate_rate_sample(BBR_B, BBR_REF(BbrSample) sample) {
    if (b.app_limited != 0ul && b.delivered > b.app_limited) {
        b.app_limited = 0ul;
    }
    if (!sample.has_data) {
        return;
    }
    ulong interval = bbr_max(sample.send_elapsed, sample.ack_elapsed);
    sample.delivered = bbr_less(b.delivered, sample.prior_delivered);
    sample.lost = bbr_less(b.lost, sample.prior_lost);
    if (interval >= b.lifetime_min_rtt && interval > 0ul) {
        sample.rate = bbr_mul_div(sample.delivered, BBR_SECOND, interval);
    }
}

// Loss. One packet that is lost: `Bbr::lose`. The caller has checked that it is in flight, and that
// it was not sent again if the scoreboard found the loss. It stores `packet.word`.
BBR_FN void bbr_lose_packet(BBR_B, BBR_CF, BBR_REF(BbrPacket) packet, ulong index, ulong now) {
    ulong size = bbr_packet_size(flow, index);
    ulong tx = packet.word >> 4;
    packet.word |= BBR_P_LOST;
    b.waiting += 1ul;
    b.lost += size;
    b.inflight = bbr_less(b.inflight, size);
    if (!b.is_loss_in_round) {
        b.loss_round_delivered = b.delivered;
        bbr_save_cwnd(b, flow);
    }
    b.is_loss_in_round = true;
    b.loss_events_in_round += 1ul;
    ulong lost = bbr_less(b.lost, packet.lost);
    if (!b.check_probe_loss || !bbr_inflight_too_high(lost, tx)) {
        return;
    }
    b.prev_probe_too_high = true;
    b.check_probe_loss = false;
    if ((packet.word & BBR_P_APP_LIMITED) == 0ul) {
        ulong before = bbr_less(bbr_less(tx, size), bbr_less(lost, size));
        b.inflight_longterm = bbr_max(
            bbr_mul_div(before, 100ul, 98ul), bbr_mul_div(bbr_target_inflight(b, flow), 7ul, 10ul));
    }
    if (b.phase == BBR_UP) {
        bbr_start_down(b, flow, now);
    }
}

// The end of `Bbr::on_timeout`, after each packet in flight is lost.
BBR_FN void bbr_window_of_timeout(BBR_B, BBR_F) {
    bbr_save_cwnd(b, flow);
    flow.cwnd = b.inflight + flow.smss;
}

// The steps of UpdateModelAndState.

BBR_FN void bbr_update_signals(BBR_B, BBR_CF, BBR_CS) {
    // UpdateLatestDeliverySignals.
    b.loss_round_start = false;
    b.bw_latest = bbr_max(b.bw_latest, sample.rate);
    b.inflight_latest = bbr_max(b.inflight_latest, sample.delivered);
    if (sample.has_data && sample.prior_delivered >= b.loss_round_delivered) {
        b.loss_round_delivered = b.delivered;
        b.loss_round_start = true;
    }
    // UpdateMaxBw with UpdateRound.
    b.round_start = sample.has_data && sample.prior_delivered >= b.next_round_delivered;
    if (b.round_start) {
        bbr_start_round(b);
        b.round_count += 1ul;
        b.rounds_since_probe_up += 1ul;
    }
    if (sample.rate > 0ul && (sample.rate >= b.max_bw || !sample.app_limited)) {
        b.bw_current = bbr_max(b.bw_current, sample.rate);
        b.max_bw = bbr_max(b.bw_previous, b.bw_current);
    }
    if (!b.loss_round_start) {
        return;
    }
    // AdaptLowerBoundsFromCongestion.
    bool probing = b.phase == BBR_STARTUP || b.phase == BBR_REFILL || b.phase == BBR_UP;
    if (!probing && b.is_loss_in_round) {
        ulong bw = b.bw_shortterm == BBR_INF ? b.max_bw : b.bw_shortterm;
        ulong volume = b.inflight_shortterm == BBR_INF ? flow.cwnd : b.inflight_shortterm;
        b.bw_shortterm = bbr_max(b.bw_latest, bbr_mul_div(bw, 7ul, 10ul));
        b.inflight_shortterm = bbr_max(b.inflight_latest, bbr_mul_div(volume, 7ul, 10ul));
    }
    b.is_loss_in_round = false;
}

BBR_FN void bbr_update_aggregation(BBR_B, BBR_CF, BBR_CS, ulong now) {
    ulong expected = bbr_mul_div(b.bw, bbr_less(now, b.extra_acked_start), BBR_SECOND);
    if (b.extra_acked_delivered <= expected) {
        b.extra_acked_start = now;
        b.extra_acked_delivered = 0ul;
        expected = 0ul;
    }
    b.extra_acked_delivered += sample.newly_acked;
    ulong extra = bbr_min(bbr_less(b.extra_acked_delivered, expected), flow.cwnd);
    uint slot = (uint)(b.round_count % 10ul);
    if (!b.round_start) {
        if (extra > b.extra_acked_filter[slot]) {
            b.extra_acked_filter[slot] = extra;
            b.extra_acked = bbr_max(b.extra_acked, extra);
        }
        return;
    }
    if (!b.full_bw_reached) {
        for (uint i = 0u; i < 10u; ++i) {
            b.extra_acked_filter[i] = 0ul;
        }
    }
    b.extra_acked_filter[slot] = extra;
    ulong largest = 0ul;
    for (uint i = 0u; i < 10u; ++i) {
        largest = bbr_max(b.extra_acked_filter[i], largest);
    }
    b.extra_acked = largest;
}

BBR_FN void bbr_check_full_bw(BBR_B, BBR_CS) {
    if (b.full_bw_now || !b.round_start || sample.app_limited) {
        return;
    }
    ulong quarter = b.full_bw / 4ul + (b.full_bw % 4ul != 0ul ? 1ul : 0ul);
    if (sample.rate >= bbr_add(b.full_bw, quarter)) {
        bbr_reset_full_bw(b, sample.rate);
        return;
    }
    b.full_bw_count += 1u;
    if (b.full_bw_count >= 3u) {
        b.full_bw_now = true;
        b.full_bw_reached = true;
    }
}

BBR_FN void bbr_check_startup_and_drain(BBR_B, BBR_CF, BBR_CS, ulong now) {
    if (!b.full_bw_reached && b.loss_round_start && flow.recovering &&
        b.loss_events_in_round >= 6ul && bbr_inflight_too_high(sample.lost, sample.tx_in_flight)) {
        b.full_bw_reached = true;
        b.inflight_longterm = bbr_max(bbr_bdp_of(b, b.bw), b.inflight_latest);
    }
    if (b.phase == BBR_STARTUP && b.full_bw_reached) {
        b.phase = BBR_DRAIN;
        b.drain_start_round = b.round_count;
    }
    if (b.phase == BBR_DRAIN && (b.inflight <= bbr_inflight_for(b, flow.smss, b.bw) ||
            b.round_count > b.drain_start_round + 3ul)) {
        bbr_start_down(b, flow, now);
    }
}

// AdaptLongTermModel: whether it has decided the next state.
BBR_FN bool bbr_adapt_long_term(BBR_B, BBR_CF, BBR_CS) {
    if (b.is_bw_probe_stopping && b.round_start) {
        b.check_probe_loss = false;
        b.is_bw_probe_stopping = false;
        if (bbr_in_probe_bw(b.phase)) {
            if (!sample.app_limited) {
                b.bw_previous = b.bw_current;
                b.bw_current = 0ul;
            }
            if (b.prev_probe_precautionary && !b.prev_probe_too_high) {
                bbr_start_refill(b);
                return true;
            }
        }
    }
    if (b.inflight_longterm == BBR_INF || bbr_inflight_too_high(sample.lost, sample.tx_in_flight)) {
        return false;
    }
    b.inflight_longterm = bbr_max(b.inflight_longterm, sample.tx_in_flight);
    if (b.phase != BBR_UP || !bbr_is_cwnd_limited(b) || flow.cwnd < b.inflight_longterm) {
        return false;
    }
    // ProbeInflightLongtermUpward.
    b.bw_probe_up_acked += sample.newly_acked;
    if (b.bw_probe_up_acked >= b.probe_up_acked_per_inc) {
        ulong delta = b.bw_probe_up_acked / b.probe_up_acked_per_inc;
        b.bw_probe_up_acked -= delta * b.probe_up_acked_per_inc;
        b.inflight_longterm += delta * flow.smss;
    }
    if (b.round_start) {
        bbr_raise_slope(b, flow);
    }
    return false;
}

BBR_FN bool bbr_time_to_probe_bw(BBR_CB, BBR_CF, ulong now) {
    return now > b.cycle_stamp + b.bw_probe_wait || b.rounds_since_probe_up >= 63ul ||
        b.rounds_since_probe_up * flow.smss >= bbr_target_inflight(b, flow);
}

BBR_FN void bbr_update_cycle(BBR_B, BBR_CF, BBR_CS, ulong found, ulong now) {
    if (!sample.has_data || !b.full_bw_reached || bbr_adapt_long_term(b, flow, sample)) {
        return;
    }
    if (b.phase == BBR_DOWN || b.phase == BBR_CRUISE) {
        if (bbr_time_to_probe_bw(b, flow, now)) {
            bbr_start_refill(b);
        } else if (b.phase == BBR_DOWN &&
            b.inflight <= bbr_inflight_with_headroom(b, flow.smss) &&
            b.inflight <= bbr_inflight_for(b, flow.smss, b.max_bw)) {
            b.phase = BBR_CRUISE;
        }
    } else if (b.phase == BBR_REFILL) {
        if (b.round_start) {
            b.check_probe_loss = true;
            bbr_start_round(b);
            bbr_reset_full_bw(b, sample.rate);
            b.phase = BBR_UP;
            bbr_raise_slope(b, flow);
        }
    } else if (b.phase == BBR_UP) {
        // IsTimeToGoDown.
        bool go = b.full_bw_now;
        if (b.prev_probe_too_high && found + flow.smss > b.inflight_longterm) {
            b.prev_probe_precautionary = true;
            go = true;
        } else if (bbr_is_cwnd_limited(b) && flow.cwnd >= b.inflight_longterm) {
            bbr_reset_full_bw(b, sample.rate);
            go = false;
        }
        if (go) {
            b.prev_probe_too_high = false;
            bbr_start_down(b, flow, now);
        }
    }
}

BBR_FN void bbr_update_min_rtt(BBR_B, BBR_CF, BBR_CS, ulong now) {
    b.min_rtt_expired = now > b.min_rtt_stamp + 10ul * BBR_SECOND;
    if (b.min_rtt_expired) {
        b.probe_rtt_cwnd = bbr_bdp_multiple(b, flow.smss, b.bw, 50ul);
    }
    if (sample.has_data && (sample.rtt < b.min_rtt || b.min_rtt_expired)) {
        b.min_rtt = sample.rtt;
        b.min_rtt_stamp = now;
    }
}

BBR_FN ulong bbr_probe_rtt_cwnd_now(BBR_CB, ulong smss) {
    return bbr_max(bbr_min(bbr_bdp_multiple(b, smss, b.bw, 50ul), b.probe_rtt_cwnd), 4ul * smss);
}

BBR_FN void bbr_check_probe_rtt_done(BBR_B, BBR_F, ulong now) {
    if (!b.probe_rtt_timed || now <= b.probe_rtt_done_stamp) {
        return;
    }
    b.min_rtt_stamp = now;
    bbr_restore_cwnd(b, flow);
    bbr_reset_short_term(b);
    if (b.full_bw_reached) {
        bbr_start_down(b, flow, now);
        b.phase = BBR_CRUISE;
    } else {
        b.phase = BBR_STARTUP;
    }
}

BBR_FN void bbr_check_probe_rtt(BBR_B, BBR_F, BBR_CS, ulong now) {
    if (b.phase != BBR_PROBE_RTT && b.min_rtt_expired && !b.idle_restart) {
        bbr_save_cwnd(b, flow);
        b.phase = BBR_PROBE_RTT;
        b.probe_rtt_timed = false;
        b.is_bw_probe_stopping = true;
        bbr_start_round(b);
    }
    if (b.phase == BBR_PROBE_RTT) {
        // HandleProbeRTT.
        bbr_mark_app_limited(b);
        if (b.probe_rtt_timed) {
            b.probe_rtt_round_done = b.probe_rtt_round_done || b.round_start;
            if (b.probe_rtt_round_done) {
                bbr_check_probe_rtt_done(b, flow, now);
            }
        } else if (b.inflight <= bbr_probe_rtt_cwnd_now(b, flow.smss)) {
            b.probe_rtt_timed = true;
            b.probe_rtt_done_stamp = now + 200ul * BBR_MILLI;
            b.probe_rtt_round_done = false;
            bbr_start_round(b);
        }
    }
    if (sample.delivered > 0ul) {
        b.idle_restart = false;
    }
}

// The control parameters.

BBR_FN void bbr_init_pacing_rate(BBR_B, ulong smss, ulong rtt) {
    b.pacing_rate = bbr_mul_div(277ul * bbr_initial_cwnd(smss), BBR_SECOND, 100ul * rtt);
}

BBR_FN void bbr_set_pacing_rate(BBR_B, ulong gain) {
    ulong rate = bbr_max(bbr_mul_div(b.bw, gain * 99ul, 10000ul), 1ul);
    if (b.full_bw_reached || rate > b.pacing_rate) {
        b.pacing_rate = rate;
    }
}

BBR_FN void bbr_set_send_quantum(BBR_B, ulong smss) {
    b.send_quantum = bbr_max(bbr_min(b.pacing_rate / 1000ul, 65536ul), 2ul * smss);
}

BBR_FN void bbr_set_cwnd(BBR_CB, BBR_F, BBR_CS) {
    ulong smss = flow.smss;
    ulong gained = bbr_bdp_multiple(b, smss, b.bw, bbr_cwnd_gain(b.phase));
    ulong most = bbr_quantization_budget(b, smss, bbr_add(gained, b.extra_acked));
    ulong grown = flow.cwnd + sample.newly_acked;
    if (b.full_bw_reached) {
        flow.cwnd = bbr_min(grown, most);
    } else if (flow.cwnd < most || b.delivered < bbr_initial_cwnd(smss)) {
        flow.cwnd = grown;
    }
    flow.cwnd = bbr_max(flow.cwnd, 4ul * smss);
    if (b.phase == BBR_PROBE_RTT) {
        flow.cwnd = bbr_min(flow.cwnd, bbr_probe_rtt_cwnd_now(b, smss));
    }
    // BoundCwndForModel.
    ulong cap = BBR_INF;
    if (b.phase == BBR_DOWN || b.phase == BBR_REFILL || b.phase == BBR_UP) {
        cap = b.inflight_longterm;
    } else if (b.phase == BBR_CRUISE || b.phase == BBR_PROBE_RTT) {
        cap = bbr_inflight_with_headroom(b, smss);
    }
    flow.cwnd = bbr_min(flow.cwnd, bbr_max(bbr_min(cap, b.inflight_shortterm), 4ul * smss));
}

// UpdateOnACK. `found` is C.inflight before the ACK.
BBR_FN void bbr_update_on_ack(BBR_B, BBR_F, BBR_REF(BbrSample) sample, ulong found, ulong now) {
    bbr_generate_rate_sample(b, sample);
    bool first = b.min_rtt == BBR_INF;
    bbr_update_signals(b, flow, sample);
    bbr_update_aggregation(b, flow, sample, now);
    bbr_check_full_bw(b, sample);
    bbr_check_startup_and_drain(b, flow, sample, now);
    bbr_update_cycle(b, flow, sample, found, now);
    bbr_update_min_rtt(b, flow, sample, now);
    bbr_check_probe_rtt(b, flow, sample, now);
    if (b.loss_round_start) {
        b.bw_latest = sample.rate;
        b.inflight_latest = sample.delivered;
        b.loss_events_in_round = 0ul;
    }
    b.bw = bbr_min(b.max_bw, b.bw_shortterm);
    if (first && sample.has_data) {
        bbr_init_pacing_rate(b, flow.smss, sample.rtt);
    }
    bbr_set_pacing_rate(b, bbr_pacing_gain(b.phase));
    bbr_set_send_quantum(b, flow.smss);
    bbr_set_cwnd(b, flow, sample);
}

// Sending.

BBR_FN bool bbr_has_room(BBR_CB, BBR_CF) { return b.inflight + flow.smss <= flow.cwnd; }

BBR_FN ulong bbr_departure(BBR_CB) {
    return b.next_send / BBR_TICK + (b.next_send % BBR_TICK != 0ul ? 1ul : 0ul);
}

BBR_FN void bbr_note_full_window(BBR_B, BBR_CF) {
    if (!bbr_has_room(b, flow)) {
        b.cwnd_limited = b.delivered + b.inflight;
    }
}

// Packet `index` leaves at `now`. `packet` is its record, whose content counts only if `again`. The
// caller stores it.
BBR_FN void bbr_send(BBR_B, BBR_F, BBR_REF(BbrPacket) packet, ulong index, bool again, ulong now) {
    ulong size = bbr_packet_size(flow, index);
    // HandleRestartFromIdle.
    if (b.inflight == 0ul && b.app_limited != 0ul) {
        b.idle_restart = true;
        b.extra_acked_start = now;
        if (bbr_in_probe_bw(b.phase)) {
            bbr_set_pacing_rate(b, 100ul);
        } else if (b.phase == BBR_PROBE_RTT) {
            bbr_check_probe_rtt_done(b, flow, now);
        }
    }
    ulong from = bbr_departure(b) < now ? now * BBR_TICK : b.next_send;
    b.next_send =
        from + bbr_max(bbr_mul_div_up(size, BBR_SECOND * BBR_TICK, b.pacing_rate), BBR_TICK);
    if (b.inflight == 0ul) {
        b.first_send_time = now;
        b.delivered_time = now;
    }
    ulong state = packet.word & (BBR_P_DELIVERED | BBR_P_LOST);
    if (!again || state != 0ul) {
        b.inflight += size;
    }
    if (again && state == BBR_P_LOST) {
        b.waiting = bbr_less(b.waiting, 1ul);
    }
    packet.send_time = now;
    packet.first_send_time = b.first_send_time;
    packet.delivered_time = b.delivered_time;
    packet.delivered = b.delivered;
    packet.lost = b.lost;
    packet.word = b.inflight << 4 | (b.app_limited != 0ul ? BBR_P_APP_LIMITED : 0ul) |
        (again ? BBR_P_AGAIN : 0ul);
}

BBR_FN BbrState bbr_new(ulong smss, bool known, ulong initial_rtt, ulong now) {
    BbrState b;
    ulong rtt = known ? initial_rtt : BBR_INF;
    b.delivered = b.delivered_time = b.first_send_time = b.lost = b.inflight = 0ul;
    b.app_limited = b.cwnd_limited = b.next_send = b.pacing_rate = b.send_quantum = 0ul;
    b.waiting = b.examined = b.round_count = b.next_round_delivered = b.drain_start_round = 0ul;
    b.max_bw = b.bw_previous = b.bw_current = b.bw = b.bw_latest = b.inflight_latest = 0ul;
    b.lifetime_min_rtt = b.min_rtt = rtt;
    b.min_rtt_stamp = b.extra_acked_start = now;
    b.bw_shortterm = b.inflight_shortterm = b.inflight_longterm = BBR_INF;
    b.probe_up_acked_per_inc = b.probe_rtt_cwnd = BBR_INF;
    b.loss_round_delivered = b.loss_events_in_round = 0ul;
    b.extra_acked_delivered = b.extra_acked = 0ul;
    for (uint i = 0u; i < 10u; ++i) {
        b.extra_acked_filter[i] = 0ul;
    }
    b.full_bw = b.bw_probe_up_acked = b.rounds_since_probe_up = b.bw_probe_wait = 0ul;
    b.cycle_stamp = b.picks = b.prior_cwnd = b.probe_rtt_done_stamp = 0ul;
    b.full_bw_count = b.bw_probe_up_rounds = 0u;
    b.phase = BBR_STARTUP;
    b.round_start = b.idle_restart = b.loss_round_start = b.is_loss_in_round = false;
    b.full_bw_reached = b.full_bw_now = b.is_bw_probe_stopping = b.check_probe_loss = false;
    b.prev_probe_too_high = b.prev_probe_precautionary = b.min_rtt_expired = false;
    b.probe_rtt_timed = b.probe_rtt_round_done = false;
    bbr_init_pacing_rate(b, smss, known ? initial_rtt : BBR_MILLI);
    bbr_set_send_quantum(b, smss);
    return b;
}

#undef BBR_B
#undef BBR_CB
#undef BBR_F
#undef BBR_CF
#undef BBR_CS
#endif
