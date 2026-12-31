// Falcon (R45) for the Metal and the CUDA kernels: the rules of `executor/src/falcon.rs`,
// `falcon_cc.rs` and `falcon_window.rs` in the same order. One text for both.
//
// The file that includes it has `uint` and `ulong` and defines
//   FALCON_STATE  the address space of the records: `device` for Metal, empty for CUDA
//   FALCON_LOCAL  the address space of a result: `thread` for Metal, empty for CUDA
//   FALCON_FN     what a function needs more than `inline`
//   FALCON_MULHI(a, b), FALCON_CTZ(x), FALCON_CLZ(x)  for 64 bits, x not zero.
//
// A sender is one record of words: FS_WORDS words, then with P places (a power of two) and
// W = ceil(P / 64) the bits `open` (W) and `waiting` (W), the repetitions (P, timeouts below early
// ones) and the tree of departures (2 P). A receiver is FR_WORDS words, then two words for each
// entry of the receive buffer. `falcon::check_config` has bounded the parameters before the run.
#if DAYS_FALCON
#ifndef FALCON_FN
#define FALCON_FN inline
#endif

#define FALCON_NONE 0xfffffffffffffffful
#define FALCON_Q16 65536ul
#define FALCON_MAX_TIME_NS 0xfffffffffffffful
#define FALCON_LEVEL_SHIFT 56
#define FALCON_DEPARTED 0x2000000000000000ul
#define FALCON_META_RESERVED 0xc000000000000000ul
#define FALCON_REPEAT_LIMIT 5ul

// Parameters of a sender.
#define FS_PACKETS 0
#define FS_MTU 1
#define FS_TOTAL_BYTES 2
#define FS_TARGET 3        // without flow scaling
#define FS_MIN_CWND 4
#define FS_MAX_CWND 5      // Q16.16
#define FS_AI_BETA 6
#define FS_MAX_CUT_EMA 7
#define FS_MIN_RTO 8
#define FS_OPTIONS 9       // receive target, distance, AR rate, RACK: 8 bits each; window: 32
#define FS_FACTORS 10      // RACK, TLP
#define FS_MIN_TLP 11
#define FS_AR_THRESHOLD 12
#define FS_MAX_REPEATS 13  // timeouts, early ones
#define FS_PLACES 14
// State of a sender.
#define FS_BASE 15
#define FS_NEXT 16
#define FS_UNACKED 17
#define FS_LOST 18
#define FS_REPEATED 19
#define FS_RACK_XMIT 20
#define FS_RACK_LIMIT 21
#define FS_RACK_SENT 22
#define FS_RACK_RTO 23
#define FS_TLP_PTO 24
#define FS_LAST_ACTIVITY 25
#define FS_DEPARTURES 26
#define FS_FLAGS 27
#define FS_FCWND 28
#define FS_NCWND 29
#define FS_FABRIC_MARKER 30
#define FS_NIC_MARKER 31
#define FS_GAP 32
#define FS_LAST_SEND 33
#define FS_SRTT 34
#define FS_SDELAY 35
#define FS_RTO 36
#define FS_WORDS 37

#define FF_PROBED 1ul
#define FF_PROBE 2ul
#define FF_FAILED 4ul
#define FF_SAMPLE 8ul
#define FF_NIC_DECREASE 16ul

// A receiver.
#define FR_PACKETS 0
#define FR_MTU 1
#define FR_TOTAL_BYTES 2
#define FR_EMA_WINDOW 3
#define FR_ACK_TIMEOUT 4
#define FR_RX_PACKETS 5
#define FR_RX_BYTES 6
#define FR_RX_SERVICE 7
#define FR_ENTRIES 8
#define FR_BASE 9
#define FR_T1 10
#define FR_T2 11
#define FR_LABEL_FLAGS 12  // label in the low 32 bits
#define FR_ACK_DUE 13      // FALCON_NONE if no ACK is due
#define FR_USED_BYTES 14
#define FR_PACKETS_EMA 15
#define FR_BYTES_EMA_LOW 16
#define FR_BYTES_EMA_HIGH 17
#define FR_LAST_FINISH 18
#define FR_HEAD_HELD 19
#define FR_ARRIVED 20
#define FR_ACK_TIMER_PAYLOAD 28
#define FR_WORDS 29

#define FR_OWN (1ul << 32)
#define FR_ACK_TIMER_ARMED (1ul << 33)  // set by the caller when it posts the event

#define FALCON_CAUSE_TIMEOUT 0u
#define FALCON_CAUSE_EARLY 1u
#define FALCON_CAUSE_PROBE 2u

#define FALCON_OK 0u
#define FALCON_INVALID 1u
#define FALCON_TIME 2u

#define FALCON_ACCEPT 0u
#define FALCON_DUPLICATE 1u
#define FALCON_OUTSIDE 2u
#define FALCON_NO_ROOM 3u

#define FALCON_ACK 0u
#define FALCON_EACK 1u
#define FALCON_NACK 2u
#define FALCON_NO_REPLY 3u

struct FalconReply {
    uint kind;
    ulong word;
    ulong t1;
    ulong meta;
    ulong low;
    ulong high;
};

struct FalconArrival {
    uint verdict;
    bool completed;
    FalconReply reply;
};

struct FalconFrame {
    ulong bytes;
    ulong psn;
    bool ack_request;
    bool eack_request;
    bool repeated;
};

// The last four numbers are for PLB, if `plb` is set.
struct FalconOutcome {
    ulong acked;
    bool completed;
    bool plb;
    ulong delay;
    ulong target;
    ulong window;
};

/* ---- Numbers ---- */

FALCON_FN ulong falcon_min(ulong a, ulong b) {
    return a < b ? a : b;
}

FALCON_FN ulong falcon_max(ulong a, ulong b) {
    return a > b ? a : b;
}

FALCON_FN ulong falcon_clamp(ulong x, ulong low, ulong high) {
    return falcon_min(high, falcon_max(low, x));
}

FALCON_FN ulong falcon_add(ulong a, ulong b) {
    ulong sum = a + b;
    return sum < a ? FALCON_NONE : sum;
}

// Floor of a quotient of 128 by 64 bits. FALCON_NONE if it does not fit.
FALCON_FN ulong falcon_div(ulong high, ulong low, ulong divisor) {
    if (high >= divisor) {
        return FALCON_NONE;
    }
    if (high == 0ul) {
        return low / divisor;
    }
    ulong quotient = 0ul;
    ulong rest = high;
    for (int bit = 63; bit >= 0; --bit) {
        bool carry = (rest >> 63) != 0ul;
        rest = (rest << 1) | ((low >> bit) & 1ul);
        if (carry || rest >= divisor) {
            rest -= divisor;
            quotient |= 1ul << bit;
        }
    }
    return quotient;
}

// ceil(a b / divisor), or FALCON_NONE. The divisor is not zero.
FALCON_FN ulong falcon_mul_div_ceil(ulong a, ulong b, ulong divisor) {
    ulong low = a * b;
    ulong high = FALCON_MULHI(a, b);
    if ((low | high) == 0ul) {
        return 0ul;
    }
    high -= low == 0ul ? 1ul : 0ul;
    low -= 1ul;
    return falcon_add(falcon_div(high, low, divisor), 1ul);
}

// The weight is at most 2^16.
FALCON_FN ulong falcon_ema(ulong old, ulong sample, ulong weight) {
    ulong rest = FALCON_Q16 - weight;
    ulong a = rest * old;
    ulong low = a + weight * sample;
    ulong high = FALCON_MULHI(rest, old) + FALCON_MULHI(weight, sample) + (low < a ? 1ul : 0ul);
    return (low >> 16) | (high << 48);
}

/* ---- Rings of bits, and the tree of departures ---- */

FALCON_FN bool falcon_bit(const FALCON_STATE ulong *ring, ulong words, ulong at) {
    return ((ring[(at >> 6) % words] >> (at & 63ul)) & 1ul) != 0ul;
}

FALCON_FN void falcon_set(FALCON_STATE ulong *ring, ulong words, ulong at) {
    ring[(at >> 6) % words] |= 1ul << (at & 63ul);
}

FALCON_FN bool falcon_clear(FALCON_STATE ulong *ring, ulong words, ulong at) {
    ulong word = (at >> 6) % words;
    ulong mask = 1ul << (at & 63ul);
    bool was_set = (ring[word] & mask) != 0ul;
    ring[word] &= ~mask;
    return was_set;
}

// The 64 bits from `at` on, as far as they are below `limit`.
FALCON_FN ulong falcon_bits(
    const FALCON_STATE ulong *ring, ulong words, ulong at, ulong limit) {
    if (at >= limit) {
        return 0ul;
    }
    ulong word = (at >> 6) % words;
    ulong bit = at & 63ul;
    ulong left = limit - at;
    ulong bits = ring[word] >> bit;
    if (bit != 0ul && left > 64ul - bit) {
        bits |= ring[word + 1ul == words ? 0ul : word + 1ul] << (64ul - bit);
    }
    return left < 64ul ? bits & ((1ul << left) - 1ul) : bits;
}

FALCON_FN void falcon_tree_set(FALCON_STATE ulong *tree, ulong places, ulong place, ulong value) {
    ulong node = places + place;
    tree[node] = value;
    while (node > 1ul) {
        node >>= 1;
        ulong least = falcon_min(tree[2ul * node], tree[2ul * node + 1ul]);
        if (tree[node] == least) {
            return;
        }
        tree[node] = least;
    }
}

FALCON_FN ulong falcon_tree_first(
    const FALCON_STATE ulong *tree, ulong places, ulong place, ulong bound) {
    ulong node = places + place;
    while (tree[node] > bound) {
        node += 1ul;
        while (node > 1ul && (node & 1ul) == 0ul) {
            node >>= 1;
        }
        if (node == 1ul) {
            return places;
        }
    }
    while (node < places) {
        node *= 2ul;
        if (tree[node] > bound) {
            node += 1ul;
        }
    }
    return node - places;
}

FALCON_FN ulong falcon_tree_least(
    const FALCON_STATE ulong *tree, ulong places, ulong from, ulong to) {
    ulong left = places + from;
    ulong right = places + to;
    ulong least = FALCON_NONE;
    while (left < right) {
        if ((left & 1ul) != 0ul) {
            least = falcon_min(least, tree[left]);
            left += 1ul;
        }
        if ((right & 1ul) != 0ul) {
            right -= 1ul;
            least = falcon_min(least, tree[right]);
        }
        left >>= 1;
        right >>= 1;
    }
    return least;
}

/* ---- The packets of a sender ---- */

FALCON_FN ulong falcon_ring_words(const FALCON_STATE ulong *s) {
    return (s[FS_PLACES] - 1ul) / 64ul + 1ul;
}

FALCON_FN FALCON_STATE ulong *falcon_open(FALCON_STATE ulong *s) {
    return s + FS_WORDS;
}

FALCON_FN FALCON_STATE ulong *falcon_waiting(FALCON_STATE ulong *s) {
    return s + FS_WORDS + falcon_ring_words(s);
}

FALCON_FN FALCON_STATE ulong *falcon_repeats(FALCON_STATE ulong *s) {
    return s + FS_WORDS + 2ul * falcon_ring_words(s);
}

FALCON_FN FALCON_STATE ulong *falcon_tree(FALCON_STATE ulong *s) {
    return falcon_repeats(s) + s[FS_PLACES];
}

FALCON_FN ulong falcon_place(const FALCON_STATE ulong *s, ulong psn) {
    return psn & (s[FS_PLACES] - 1ul);
}

// 1 if the packet was not acknowledged before.
FALCON_FN ulong falcon_acknowledge(FALCON_STATE ulong *s, ulong psn) {
    ulong words = falcon_ring_words(s);
    if (!falcon_clear(falcon_open(s), words, psn)) {
        return 0ul;
    }
    s[FS_UNACKED] -= 1ul;
    if (s[FS_LOST] > 0ul && falcon_clear(falcon_waiting(s), words, psn)) {
        s[FS_LOST] -= 1ul;
        return 1ul;
    }
    ulong place = falcon_place(s, psn);
    if (s[FS_REPEATED] > 0ul && falcon_repeats(s)[place] != 0ul) {
        s[FS_REPEATED] -= 1ul;
    }
    falcon_tree_set(falcon_tree(s), s[FS_PLACES], place, FALCON_NONE);
    return 1ul;
}

FALCON_FN ulong falcon_acknowledge_below(FALCON_STATE ulong *s, ulong base) {
    ulong count = 0ul;
    for (ulong psn = base; psn > s[FS_BASE]; --psn) {
        count += falcon_acknowledge(s, psn - 1ul);
    }
    s[FS_BASE] = base;
    return count;
}

FALCON_FN ulong falcon_acknowledge_bits(FALCON_STATE ulong *s, ulong start, ulong bits) {
    ulong rest = bits & falcon_bits(falcon_open(s), falcon_ring_words(s), start, s[FS_NEXT]);
    ulong count = 0ul;
    while (rest != 0ul) {
        count += falcon_acknowledge(s, start + (ulong)FALCON_CTZ(rest));
        rest &= rest - 1ul;
    }
    return count;
}

// FALCON_NONE if no packet waits.
FALCON_FN ulong falcon_lowest_waiting(FALCON_STATE ulong *s) {
    if (s[FS_LOST] == 0ul) {
        return FALCON_NONE;
    }
    for (ulong at = s[FS_BASE]; at < s[FS_NEXT]; at += 64ul) {
        ulong bits = falcon_bits(falcon_waiting(s), falcon_ring_words(s), at, s[FS_NEXT]);
        if (bits != 0ul) {
            return at + (ulong)FALCON_CTZ(bits);
        }
    }
    return FALCON_NONE;
}

FALCON_FN ulong falcon_departure_below(FALCON_STATE ulong *s, ulong limit) {
    const FALCON_STATE ulong *tree = falcon_tree(s);
    ulong places = s[FS_PLACES];
    if (limit >= s[FS_NEXT]) {
        return tree[1];
    }
    ulong from = falcon_place(s, s[FS_BASE]);
    ulong to = falcon_place(s, limit);
    if (from < to) {
        return falcon_tree_least(tree, places, from, to);
    }
    return falcon_min(
        falcon_tree_least(tree, places, from, places), falcon_tree_least(tree, places, 0ul, to));
}

FALCON_FN ulong falcon_next_departed(FALCON_STATE ulong *s, ulong from, ulong limit, ulong bound) {
    if (from >= limit || from >= s[FS_NEXT]) {
        return FALCON_NONE;
    }
    const FALCON_STATE ulong *tree = falcon_tree(s);
    ulong places = s[FS_PLACES];
    ulong place = falcon_place(s, from);
    ulong found = falcon_tree_first(tree, places, place, bound);
    ulong psn = found < places
        ? from + (found - place)
        : from + (places - place) + falcon_tree_first(tree, places, 0ul, bound);
    return psn < limit && psn < s[FS_NEXT] ? psn : FALCON_NONE;
}

/* ---- The congestion control ---- */

FALCON_FN bool falcon_elapsed(ulong marker, ulong now, ulong rtt) {
    return now >= marker && now - marker >= rtt;
}

FALCON_FN ulong falcon_move_marker(ulong marker, ulong now, ulong rtt) {
    return now >= marker && now - marker > rtt ? now - rtt : marker;
}

FALCON_FN ulong falcon_pace(ulong fcwnd, ulong rtt) {
    return fcwnd >= FALCON_Q16 ? 0ul : falcon_mul_div_ceil(rtt, FALCON_Q16, fcwnd);
}

FALCON_FN ulong falcon_cut(ulong window, ulong cut, ulong least, ulong most) {
    return falcon_clamp((window * (FALCON_Q16 - cut)) >> 16, least, most);
}

FALCON_FN ulong falcon_low(ulong word) {
    return word & 0xfffffffful;
}

// `adder` is the entry of the table of flow scaling for the window before the reply.
FALCON_FN void falcon_control_reply(
    FALCON_STATE ulong *s, ulong adder, bool nack, ulong rtt, ulong delay, ulong level, ulong acked,
    ulong now) {
    ulong ai = falcon_low(s[FS_AI_BETA]);
    ulong beta = s[FS_AI_BETA] >> 32;
    ulong max_cut = falcon_low(s[FS_MAX_CUT_EMA]);
    ulong ema = s[FS_MAX_CUT_EMA] >> 32;
    bool sampled = (s[FS_FLAGS] & FF_SAMPLE) != 0ul;
    ulong srtt = sampled ? falcon_ema(s[FS_SRTT], rtt, ema) : rtt;
    ulong sdelay = sampled ? falcon_ema(s[FS_SDELAY], delay, ema) : delay;
    ulong most = s[FS_MAX_CWND];

    // The fabric window. At most 1024 packets are acknowledged, so the increase has 58 bits.
    ulong least = s[FS_MIN_CWND];
    ulong before = s[FS_FCWND];
    ulong target = s[FS_TARGET] + adder;
    ulong fcwnd = before;
    if (sdelay <= target) {
        fcwnd = before + (before >= FALCON_Q16 ? ((ai * acked) << 16) / before : ai * acked);
    } else if (falcon_elapsed(s[FS_FABRIC_MARKER], now, rtt)) {
        ulong excess = sdelay - target;
        ulong cut = falcon_div(FALCON_MULHI(beta, excess), beta * excess, sdelay);
        fcwnd = (before * (FALCON_Q16 - falcon_min(cut, max_cut))) >> 16;
    }
    fcwnd = falcon_clamp(fcwnd, least, most);
    s[FS_FABRIC_MARKER] = fcwnd < before || fcwnd == least
        ? now
        : falcon_move_marker(s[FS_FABRIC_MARKER], now, rtt);

    // The NIC window. Its least value is one packet.
    ulong old = s[FS_NCWND];
    bool decrease = (s[FS_FLAGS] & FF_NIC_DECREASE) != 0ul;
    bool passed = falcon_elapsed(s[FS_NIC_MARKER], now, rtt);
    ulong ncwnd = old;
    if (nack) {
        if (!decrease || passed) {
            ncwnd = falcon_cut(old, max_cut, FALCON_Q16, most);
            decrease = true;
            s[FS_NIC_MARKER] = now;
        }
    } else {
        ulong goal = s[FS_OPTIONS] & 0xfful;
        if (level < goal) {
            if (decrease || passed) {
                ncwnd = old + ai;
                decrease = false;
            }
        } else if (passed) {
            ulong cut = ((level - goal) << 16) / level;
            ncwnd = (old * (FALCON_Q16 - falcon_min(cut, max_cut))) >> 16;
            decrease = true;
        }
        ncwnd = falcon_clamp(ncwnd, FALCON_Q16, most);
        s[FS_NIC_MARKER] = ncwnd != old || ncwnd == FALCON_Q16 || ncwnd == most
            ? now
            : falcon_move_marker(s[FS_NIC_MARKER], now, rtt);
    }
    s[FS_FCWND] = fcwnd;
    s[FS_NCWND] = ncwnd;
    s[FS_GAP] = falcon_pace(fcwnd, rtt);
    s[FS_SRTT] = srtt;
    s[FS_SDELAY] = sdelay;
    s[FS_FLAGS] = (s[FS_FLAGS] & ~FF_NIC_DECREASE) | FF_SAMPLE | (decrease ? FF_NIC_DECREASE : 0ul);
}

FALCON_FN void falcon_control_repeat(FALCON_STATE ulong *s, ulong count, ulong now) {
    ulong least = s[FS_MIN_CWND];
    ulong guard = (s[FS_FLAGS] & FF_SAMPLE) != 0ul ? s[FS_SRTT] : s[FS_RTO];
    if (count == 1ul && falcon_elapsed(s[FS_FABRIC_MARKER], now, guard)) {
        s[FS_FCWND] =
            falcon_cut(s[FS_FCWND], falcon_low(s[FS_MAX_CUT_EMA]), least, s[FS_MAX_CWND]);
        s[FS_FABRIC_MARKER] = now;
    } else if (count >= FALCON_REPEAT_LIMIT) {
        s[FS_FCWND] = least;
        s[FS_FABRIC_MARKER] = now;
    }
    s[FS_GAP] = falcon_pace(s[FS_FCWND], s[FS_SRTT]);
    s[FS_RTO] = falcon_max(2ul * s[FS_SRTT], s[FS_MIN_RTO]);
}

/* ---- The sender ---- */

FALCON_FN ulong falcon_allowed(ulong window) {
    return falcon_max(window >> 16, 1ul);
}

// The packet that may leave now, or FALCON_NONE. It is a new one if it is s[FS_NEXT].
FALCON_FN ulong falcon_choice(FALCON_STATE ulong *s) {
    ulong fcwnd = falcon_allowed(s[FS_FCWND]);
    ulong ncwnd = falcon_allowed(s[FS_NCWND]);
    ulong psn = falcon_lowest_waiting(s);
    if (psn != FALCON_NONE) {
        return psn < s[FS_BASE] + fcwnd && s[FS_REPEATED] < ncwnd ? psn : FALCON_NONE;
    }
    ulong next = s[FS_NEXT];
    ulong most = falcon_min(fcwnd, s[FS_OPTIONS] >> 32);
    return next < s[FS_PACKETS] && next < s[FS_BASE] + most && s[FS_UNACKED] < ncwnd
        ? next
        : FALCON_NONE;
}

FALCON_FN uint falcon_on_frame(
    FALCON_STATE ulong *s, ulong now, FALCON_LOCAL FalconFrame &frame) {
    if (now > FALCON_MAX_TIME_NS) {
        return FALCON_TIME;
    }
    ulong psn = falcon_choice(s);
    if (psn == FALCON_NONE) {
        return FALCON_INVALID;
    }
    bool repeated = psn != s[FS_NEXT];
    bool probe = repeated && (s[FS_FLAGS] & FF_PROBE) != 0ul && psn == s[FS_BASE];
    ulong rate = (s[FS_OPTIONS] >> 16) & 0xfful;
    frame.psn = psn;
    frame.bytes = falcon_min(s[FS_MTU], s[FS_TOTAL_BYTES] - psn * s[FS_MTU]);
    frame.ack_request = probe || psn + 1ul == s[FS_PACKETS] ||
        s[FS_FCWND] <= s[FS_AR_THRESHOLD] ||
        ((s[FS_DEPARTURES] + 1ul) & ((1ul << rate) - 1ul)) == 0ul;
    frame.eack_request = probe;
    frame.repeated = repeated;
    ulong place = falcon_place(s, psn);
    if (repeated) {
        falcon_clear(falcon_waiting(s), falcon_ring_words(s), psn);
        s[FS_LOST] -= 1ul;
        s[FS_REPEATED] += 1ul;
        if (probe) {
            s[FS_FLAGS] &= ~FF_PROBE;
        }
    } else {
        falcon_repeats(s)[place] = 0ul;
        falcon_set(falcon_open(s), falcon_ring_words(s), psn);
        s[FS_UNACKED] += 1ul;
        s[FS_NEXT] += 1ul;
    }
    falcon_tree_set(falcon_tree(s), s[FS_PLACES], place, now);
    s[FS_LAST_ACTIVITY] = now;
    s[FS_FLAGS] &= ~FF_PROBED;
    s[FS_DEPARTURES] += 1ul;
    s[FS_LAST_SEND] = now;
    return FALCON_OK;
}

FALCON_FN void falcon_lose(FALCON_STATE ulong *s, uint cause, ulong limit, ulong bound, ulong now) {
    FALCON_STATE ulong *repeats = falcon_repeats(s);
    FALCON_STATE ulong *tree = falcon_tree(s);
    if ((s[FS_FLAGS] & FF_FAILED) != 0ul || tree[1] > bound) {
        return;
    }
    uint shift = cause == FALCON_CAUSE_TIMEOUT ? 0u : 32u;
    ulong most = falcon_low(s[FS_MAX_REPEATS] >> shift);
    ulong psn = falcon_next_departed(s, s[FS_BASE], limit, bound);
    while (psn != FALCON_NONE) {
        if (most <= falcon_low(repeats[falcon_place(s, psn)] >> shift)) {
            s[FS_FLAGS] |= FF_FAILED;
            return;
        }
        psn = falcon_next_departed(s, psn + 1ul, limit, bound);
    }
    psn = falcon_next_departed(s, s[FS_BASE], limit, bound);
    while (psn != FALCON_NONE) {
        ulong place = falcon_place(s, psn);
        ulong after = repeats[place] + (1ul << shift);
        ulong count = falcon_low(after) + (after >> 32);
        repeats[place] = after;
        falcon_tree_set(tree, s[FS_PLACES], place, FALCON_NONE);
        falcon_set(falcon_waiting(s), falcon_ring_words(s), psn);
        s[FS_LOST] += 1ul;
        if (count > 1ul) {
            s[FS_REPEATED] -= 1ul;
        }
        if (cause == FALCON_CAUSE_PROBE) {
            s[FS_FLAGS] |= FF_PROBE;
        }
        falcon_control_repeat(s, count, now);
        psn = falcon_next_departed(s, psn + 1ul, limit, bound);
    }
}

FALCON_FN void falcon_lose_overdue(
    FALCON_STATE ulong *s, uint cause, ulong limit, ulong sent, ulong wait, ulong now) {
    if (wait <= now) {
        falcon_lose(s, cause, limit, falcon_min(sent, now - wait), now);
    }
}

FALCON_FN ulong falcon_times_rtt(ulong rtt, ulong factor) {
    return falcon_mul_div_ceil(rtt, factor, FALCON_Q16);
}

FALCON_FN void falcon_search(
    FALCON_STATE ulong *s, FalconReply reply, ulong rtt, ulong now) {
    ulong base = s[FS_BASE];
    if (((s[FS_OPTIONS] >> 24) & 0xfful) != 0ul) {
        ulong wait =
            falcon_add(rtt, falcon_times_rtt(s[FS_SRTT], falcon_low(s[FS_FACTORS])));
        ulong sent = s[FS_RACK_XMIT];
        falcon_lose_overdue(s, FALCON_CAUSE_EARLY, base + 128ul, sent, wait, now);
        s[FS_RACK_LIMIT] = base + 128ul;
        s[FS_RACK_SENT] = sent;
        s[FS_RACK_RTO] = wait;
        return;
    }
    ulong limit = base;
    if ((reply.word >> 32) != 0ul) {
        limit = s[FS_NEXT];
    } else if ((reply.low | reply.high) != 0ul) {
        ulong highest = reply.high != 0ul
            ? base + 127ul - (ulong)FALCON_CLZ(reply.high)
            : base + 63ul - (ulong)FALCON_CLZ(reply.low);
        ulong distance = (s[FS_OPTIONS] >> 8) & 0xfful;
        limit = highest > distance ? highest - distance : 0ul;
    }
    falcon_lose(s, FALCON_CAUSE_EARLY, limit, now - rtt, now);
}

// `with_plb` asks for the numbers of PLB. `adder` as in `falcon_control_reply`.
FALCON_FN uint falcon_on_reply(
    FALCON_STATE ulong *s, ulong adder, FalconReply reply, ulong now, bool with_plb,
    FALCON_LOCAL FalconOutcome &outcome) {
    outcome.acked = 0ul;
    outcome.completed = false;
    outcome.plb = false;
    outcome.delay = 0ul;
    outcome.target = 0ul;
    outcome.window = 0ul;
    if (now > FALCON_MAX_TIME_NS) {
        return FALCON_TIME;
    }
    ulong base = falcon_low(reply.word);
    bool extended = reply.kind == FALCON_EACK;
    bool nack = reply.kind == FALCON_NACK;
    ulong next = s[FS_NEXT];
    if ((reply.meta & FALCON_META_RESERVED) != 0ul || (reply.meta & FALCON_DEPARTED) == 0ul ||
        reply.t1 > now) {
        return FALCON_INVALID;
    }
    ulong rtt = now - reply.t1;
    ulong turnaround = reply.meta & FALCON_MAX_TIME_NS;
    if (turnaround > rtt || base > next) {
        return FALCON_INVALID;
    }
    ulong sent = next - base;
    if (extended &&
        ((sent < 64ul && ((reply.low >> sent) != 0ul || reply.high != 0ul)) ||
         (sent >= 64ul && sent < 128ul && (reply.high >> (sent - 64ul)) != 0ul))) {
        return FALCON_INVALID;
    }
    if ((s[FS_FLAGS] & FF_FAILED) != 0ul || s[FS_PACKETS] <= s[FS_BASE]) {
        return FALCON_OK;
    }
    s[FS_LAST_ACTIVITY] = now;
    s[FS_FLAGS] &= ~FF_PROBED;
    if (base < s[FS_BASE]) {
        return FALCON_OK;
    }
    if (base > s[FS_BASE]) {
        outcome.acked = falcon_acknowledge_below(s, base);
        s[FS_FLAGS] &= ~FF_PROBE;
    }
    if (extended) {
        outcome.acked += falcon_acknowledge_bits(s, base, reply.low);
        outcome.acked += falcon_acknowledge_bits(s, base + 64ul, reply.high);
    }
    if (s[FS_PACKETS] <= base) {
        outcome.completed = true;
        return FALCON_OK;
    }
    if (with_plb && !nack) {
        outcome.plb = true;
        outcome.target = s[FS_TARGET] + adder;
        outcome.window = falcon_min(s[FS_FCWND], s[FS_NCWND]);
    }
    falcon_control_reply(
        s, adder, nack, rtt, rtt - turnaround, (reply.meta >> FALCON_LEVEL_SHIFT) & 31ul,
        outcome.acked, now);
    if (outcome.plb) {
        outcome.delay = s[FS_SDELAY];
    }
    s[FS_RACK_XMIT] = falcon_max(s[FS_RACK_XMIT], reply.t1);
    s[FS_TLP_PTO] =
        falcon_max(falcon_times_rtt(s[FS_SRTT], s[FS_FACTORS] >> 32), s[FS_MIN_TLP]);
    if (extended) {
        falcon_search(s, reply, rtt, now);
    }
    return FALCON_OK;
}

// FALCON_NONE if there is no probe. Its own time is never that late.
FALCON_FN ulong falcon_probe_due(const FALCON_STATE ulong *s) {
    bool probes = ((s[FS_OPTIONS] >> 24) & 0xfful) != 0ul &&
        (s[FS_FLAGS] & (FF_SAMPLE | FF_PROBED)) == FF_SAMPLE && s[FS_BASE] < s[FS_NEXT];
    return probes ? falcon_add(s[FS_LAST_ACTIVITY], s[FS_TLP_PTO]) : FALCON_NONE;
}

// When `falcon_on_timer` must run next, or FALCON_NONE.
FALCON_FN ulong falcon_due(FALCON_STATE ulong *s) {
    if ((s[FS_FLAGS] & FF_FAILED) != 0ul) {
        return FALCON_NONE;
    }
    ulong due = FALCON_NONE;
    ulong earliest = falcon_tree(s)[1];
    if (earliest != FALCON_NONE) {
        due = falcon_add(earliest, s[FS_RTO]);
        if (s[FS_BASE] < s[FS_RACK_LIMIT] && earliest <= s[FS_RACK_SENT]) {
            ulong covered = falcon_departure_below(s, s[FS_RACK_LIMIT]);
            if (covered <= s[FS_RACK_SENT]) {
                due = falcon_min(due, falcon_add(covered, s[FS_RACK_RTO]));
            }
        }
    }
    return falcon_min(due, falcon_probe_due(s));
}

FALCON_FN void falcon_on_timer(FALCON_STATE ulong *s, ulong now) {
    if (now > FALCON_MAX_TIME_NS) {
        return;
    }
    ulong rto = s[FS_RTO];
    bool probe_is_due = falcon_probe_due(s) <= now;
    falcon_lose_overdue(
        s, FALCON_CAUSE_EARLY, s[FS_RACK_LIMIT], s[FS_RACK_SENT], s[FS_RACK_RTO], now);
    falcon_lose_overdue(s, FALCON_CAUSE_TIMEOUT, s[FS_NEXT], now, rto, now);
    if (probe_is_due) {
        falcon_lose(s, FALCON_CAUSE_PROBE, s[FS_BASE] + 1ul, now, now);
        s[FS_FLAGS] |= FF_PROBED;
    }
}

/* ---- The receiver ---- */

FALCON_FN void falcon_average_pool(FALCON_STATE ulong *r) {
    ulong weight = falcon_low(r[FR_EMA_WINDOW]);
    ulong rest = FALCON_Q16 - weight;
    r[FR_PACKETS_EMA] =
        falcon_ema(r[FR_PACKETS_EMA], (r[FR_HEAD_HELD] >> 32) << 16, weight);
    // The bytes have 64 + 16 bits, so the sum below has 96.
    ulong old_low = r[FR_BYTES_EMA_LOW];
    ulong new_low = r[FR_USED_BYTES] << 16;
    ulong a = rest * old_low;
    ulong low = a + weight * new_low;
    ulong high = FALCON_MULHI(rest, old_low) + rest * r[FR_BYTES_EMA_HIGH] +
        FALCON_MULHI(weight, new_low) + weight * (r[FR_USED_BYTES] >> 48) + (low < a ? 1ul : 0ul);
    r[FR_BYTES_EMA_LOW] = (low >> 16) | (high << 48);
    r[FR_BYTES_EMA_HIGH] = high >> 16;
}

FALCON_FN void falcon_drain_before(FALCON_STATE ulong *r, ulong now) {
    FALCON_STATE ulong *ring = r + FR_WORDS;
    while ((r[FR_HEAD_HELD] >> 32) > 0ul && ring[2ul * falcon_low(r[FR_HEAD_HELD])] < now) {
        ulong head = falcon_low(r[FR_HEAD_HELD]);
        ulong held = r[FR_HEAD_HELD] >> 32;
        r[FR_USED_BYTES] -= ring[2ul * head + 1ul];
        ring[2ul * head] = 0ul;
        ring[2ul * head + 1ul] = 0ul;
        r[FR_HEAD_HELD] = (head + 1ul == r[FR_ENTRIES] ? 0ul : head + 1ul) | ((held - 1ul) << 32);
        falcon_average_pool(r);
    }
}

// min(average / (2048 capacity), 31)
FALCON_FN ulong falcon_level_of(ulong low, ulong high, ulong capacity) {
    ulong average = (low >> 11) | (high << 53);
    return falcon_min(falcon_div(high >> 11, average, capacity), 31ul);
}

FALCON_FN ulong falcon_level(const FALCON_STATE ulong *r) {
    return falcon_max(
        falcon_level_of(r[FR_PACKETS_EMA], 0ul, r[FR_RX_PACKETS]),
        falcon_level_of(r[FR_BYTES_EMA_LOW], r[FR_BYTES_EMA_HIGH], r[FR_RX_BYTES]));
}

FALCON_FN FalconReply falcon_reply(const FALCON_STATE ulong *r, uint kind, ulong detail) {
    FalconReply reply;
    reply.kind = kind;
    reply.word = r[FR_BASE] | (detail << 32);
    reply.t1 = r[FR_T1];
    reply.meta = r[FR_T2] | (falcon_level(r) << FALCON_LEVEL_SHIFT);
    reply.low = 0ul;
    reply.high = 0ul;
    return reply;
}

FALCON_FN FalconReply falcon_ack(FALCON_STATE ulong *r, bool eack_request) {
    FALCON_STATE ulong *arrived = r + FR_ARRIVED;
    ulong own = (r[FR_LABEL_FLAGS] & FR_OWN) >> 32;
    ulong any = 0ul;
    for (uint word = 0u; word < 8u; ++word) {
        any |= arrived[word];
    }
    FalconReply reply;
    if (eack_request || own != 0ul || any != 0ul) {
        reply = falcon_reply(r, FALCON_EACK, own);
        ulong base = r[FR_BASE];
        ulong limit = base + (r[FR_EMA_WINDOW] >> 32);
        reply.low = falcon_bits(arrived, 8ul, base, limit);
        reply.high = falcon_bits(arrived, 8ul, base + 64ul, limit);
    } else {
        reply = falcon_reply(r, FALCON_ACK, 0ul);
    }
    r[FR_LABEL_FLAGS] &= ~FR_OWN;
    r[FR_ACK_DUE] = FALCON_NONE;
    return reply;
}

FALCON_FN uint falcon_on_data(
    FALCON_STATE ulong *r, ulong now, ulong bytes, ulong psn, bool ack_request, bool eack_request,
    ulong t1, ulong label, FALCON_LOCAL FalconArrival &arrival) {
    FALCON_STATE ulong *arrived = r + FR_ARRIVED;
    arrival.verdict = FALCON_ACCEPT;
    arrival.completed = false;
    arrival.reply.kind = FALCON_NO_REPLY;
    if (now > FALCON_MAX_TIME_NS) {
        return FALCON_TIME;
    }
    if (psn >= r[FR_PACKETS] || t1 > now ||
        bytes != falcon_min(r[FR_MTU], r[FR_TOTAL_BYTES] - psn * r[FR_MTU])) {
        return FALCON_INVALID;
    }
    falcon_drain_before(r, now);
    r[FR_T1] = t1;
    r[FR_T2] = now;
    r[FR_LABEL_FLAGS] = (r[FR_LABEL_FLAGS] & ~0xfffffffful) | label;
    ulong base = r[FR_BASE];
    ulong limit = base + (r[FR_EMA_WINDOW] >> 32);
    ulong held = r[FR_HEAD_HELD] >> 32;
    ulong used = r[FR_USED_BYTES] + bytes;
    bool at_once = eack_request;
    if (psn >= limit) {
        arrival.verdict = FALCON_OUTSIDE;
        r[FR_LABEL_FLAGS] |= FR_OWN;
    } else if (psn < base || falcon_bit(arrived, 8ul, psn)) {
        arrival.verdict = FALCON_DUPLICATE;
    } else if (held >= r[FR_RX_PACKETS] || used < bytes || used > r[FR_RX_BYTES]) {
        arrival.verdict = FALCON_NO_ROOM;
        arrival.reply = falcon_reply(r, FALCON_NACK, psn);
        return FALCON_OK;
    } else {
        ulong head = falcon_low(r[FR_HEAD_HELD]);
        ulong tail = head + held >= r[FR_ENTRIES] ? head + held - r[FR_ENTRIES] : head + held;
        ulong finish = falcon_max(now, r[FR_LAST_FINISH]) +
            falcon_mul_div_ceil(bytes * 8ul, 1000000000ul, r[FR_RX_SERVICE]);
        r[FR_WORDS + 2ul * tail] = finish;
        r[FR_WORDS + 2ul * tail + 1ul] = bytes;
        r[FR_HEAD_HELD] = head | ((held + 1ul) << 32);
        r[FR_USED_BYTES] = used;
        r[FR_LAST_FINISH] = finish;
        falcon_average_pool(r);
        falcon_set(arrived, 8ul, psn);
        while (base < limit && falcon_clear(arrived, 8ul, base)) {
            base += 1ul;
        }
        r[FR_BASE] = base;
        at_once = ack_request || eack_request;
        arrival.completed = base == r[FR_PACKETS];
    }
    if (at_once) {
        arrival.reply = falcon_ack(r, eack_request);
    } else if (r[FR_ACK_DUE] == FALCON_NONE) {
        r[FR_ACK_DUE] = falcon_add(now, r[FR_ACK_TIMEOUT]);
    }
    return FALCON_OK;
}

FALCON_FN FalconReply falcon_on_ack_timer(FALCON_STATE ulong *r, ulong now) {
    r[FR_LABEL_FLAGS] &= ~FR_ACK_TIMER_ARMED;
    if (r[FR_ACK_DUE] != FALCON_NONE && r[FR_ACK_DUE] <= now) {
        falcon_drain_before(r, now);
        return falcon_ack(r, false);
    }
    FalconReply none;
    none.kind = FALCON_NO_REPLY;
    none.word = 0ul;
    none.t1 = 0ul;
    none.meta = 0ul;
    none.low = 0ul;
    none.high = 0ul;
    return none;
}
#endif
