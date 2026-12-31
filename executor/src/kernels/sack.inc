#if DAYS_SACK || DAYS_FALCON
// Module 16 only. Word layout in device_sack.rs. Sender and receiver touch
// disjoint rings. An LP owns each live option until it hands it off at TX.
#if DAYS_FALCON
// Module 17 uses the table, up to `sack_merge`, for the bitmaps of Falcon's extended ACKs.
#endif
#ifdef __CUDACC__
#define SACK_FN __device__ __forceinline__
#define SACK_DEV
#define SACK_REF
#define SACK_TCP(name) name<true>
#else
#define SACK_FN inline
#define SACK_DEV device
#define SACK_REF thread
#define SACK_TCP(name) name
#endif
#define TCP_SACK_ACK_PACKET 27ul
#define SACK_BASE (params[P_SPRAY_OFFSET + 1])
#define SACK_FLOW (tcp_state[tcp_state[SACK_BASE + 3] + flow])
#define SACK_ROW(lp) (tcp_state + SACK_BASE + 4 + 8 * (lp))

// The nonzero echoed data length marks an occupied slot, including payload NONE.
SACK_FN ulong sack_hash(ulong key) {
    ulong x = key * 0x9e3779b97f4a7c15ul;
    return x ^ (x >> 32);
}

SACK_FN SACK_DEV ulong *sack_slot(
    SACK_DEV ulong *state, SACK_DEV ulong *row, ulong key, bool insert
) {
    ulong mask = row[3] - 1;
    ulong i = sack_hash(key) & mask;
    for (ulong j = 0; j < row[3]; ++j) {
        SACK_DEV ulong *slot = state + row[2] + 10 * i;
        if (!slot[1]) {
            if (!insert || row[4] + 1 >= row[3]) return nullptr;
            slot[0] = key;
            row[4]++;
            return slot;
        }
        if (slot[0] == key) return insert ? nullptr : slot;
        i = (i + 1) & mask;
    }
    return nullptr;
}

// Close the gap in the probe chain, leaving no tombstones.
SACK_FN void sack_erase(SACK_DEV ulong *state, SACK_DEV ulong *row, SACK_DEV ulong *slot) {
    SACK_DEV ulong *table = state + row[2];
    ulong mask = row[3] - 1;
    ulong hole = (slot - table) / 10;
    for (ulong j = (hole + 1) & mask; table[j * 10 + 1]; j = (j + 1) & mask) {
        ulong home = sack_hash(table[j * 10]) & mask;
        if (((hole - home) & mask) < ((j - home) & mask)) {
            for (uint k = 0; k < 10; ++k) table[10 * hole + k] = table[10 * j + k];
            hole = j;
        }
    }
    table[hole * 10 + 1] = 0;
    row[4]--;
}

SACK_FN bool sack_forward(SACK_DEV ulong *state, SACK_DEV ulong *row, ulong key, ulong target) {
    SACK_DEV ulong *slot = sack_slot(state, row, key, false);
    if (!slot) return false;
    if (target != NONE) {
        if (row[7] >= row[6]) return false;
        SACK_DEV ulong *out = state + row[5] + 11 * row[7]++;
        out[0] = target;
        for (uint k = 0; k < 10; ++k) out[k + 1] = slot[k];
    }
    sack_erase(state, row, slot);
    return true;
}

SACK_FN bool sack_merge(
    ulong target, const SACK_DEV ulong *params, const SACK_DEV ulong *inbound_meta,
    const SACK_DEV ulong *inbound_producers, SACK_DEV ulong *tcp_state
) {
    SACK_DEV ulong *row = SACK_ROW(target);
    if (row[3] == 0) return true;
    ulong base = target * INBOUND_META_WORDS;
    for (ulong j = 0; j < inbound_meta[base + 1]; ++j) {
        SACK_DEV ulong *producer = SACK_ROW(inbound_producers[inbound_meta[base] + j]);
        for (ulong k = 0; k < producer[7]; ++k) {
            SACK_DEV ulong *src = tcp_state + producer[5] + 11 * k;
            if (src[0] != target) continue;
            SACK_DEV ulong *dst = sack_slot(tcp_state, row, src[1], true);
            if (!dst) return false;
            for (uint w = 1; w < 10; ++w) dst[w] = src[w + 1];
        }
    }
    return true;
}

#if DAYS_FALCON
#else
struct SackRange { ulong start, end; };
struct SackRing { SACK_DEV ulong *p; ulong cap; };

SACK_FN SackRing sack_ring(SACK_DEV ulong *board, uint index) {
    return { board + 7 + index * (2 + 2 * board[0]), board[0] };
}

SACK_FN ulong sack_index(SackRing r, ulong i) {
    i += r.p[0];
    return 2 + 2 * (i >= r.cap ? i - r.cap : i);
}

SACK_FN SackRange sack_get(SackRing r, ulong i) {
    ulong j = sack_index(r, i);
    return {r.p[j], r.p[j + 1]};
}

SACK_FN void sack_set(SackRing r, ulong i, SackRange v) {
    ulong j = sack_index(r, i);
    r.p[j] = v.start;
    r.p[j + 1] = v.end;
}

SACK_FN void sack_remove(SackRing r, ulong i, ulong n) {
    if (n == 0) return;
    r.p[1] -= n;
    if (i < r.p[1] - i) {
        for (ulong j = i; j; --j) sack_set(r, j - 1 + n, sack_get(r, j - 1));
        ulong head = r.p[0] + n;
        r.p[0] = head >= r.cap ? head - r.cap : head;
    } else {
        for (; i < r.p[1]; ++i) sack_set(r, i, sack_get(r, i + n));
    }
}

SACK_FN bool sack_replace(SackRing r, ulong first, ulong next, SackRange v,
    ulong flow, SACK_DEV ulong *error
) {
    if (first == next) {
        if (r.p[1] == r.cap) {
            set_capacity_error(error, ARENA_TCP_RECEIVER, flow, r.cap, r.cap + 1);
            return false;
        }
        if (first < r.p[1] - first) {
            r.p[0] = (r.p[0] == 0 ? r.cap : r.p[0]) - 1;
            for (ulong i = 0; i < first; ++i) sack_set(r, i, sack_get(r, i + 1));
        } else {
            for (ulong i = r.p[1]; i > first; --i) sack_set(r, i, sack_get(r, i - 1));
        }
        ++r.p[1];
    } else {
        sack_remove(r, first + 1, next - first - 1);
    }
    sack_set(r, first, v);
    return true;
}

SACK_FN ulong sack_first_ending_at(SackRing r, ulong start) {
    ulong lo = 0, hi = r.p[1];
    while (lo < hi) {
        ulong mid = (hi + lo) / 2;
        if (sack_get(r, mid).end < start) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

SACK_FN ulong sack_sub(ulong a, ulong b) { return a > b ? a - b : 0; }
SACK_FN ulong sack_below(ulong a, ulong b, ulong limit) { return sack_sub(min(b, limit), a); }

SACK_FN ulong sack_absorb(SackRing r, ulong first, SACK_REF SackRange &v, ulong limit,
    SACK_REF ulong &fresh
) {
    ulong next = first, cursor = v.start, stop = v.end;
    while (next < r.p[1]) {
        SackRange old = sack_get(r, next);
        if (stop < old.start) break;
        fresh += sack_below(cursor, old.start, limit);
        cursor = old.end;
        v.start = min(v.start, old.start);
        v.end = max(v.end, old.end);
        ++next;
    }
    fresh += sack_below(cursor, stop, limit);
    return next;
}

SACK_FN bool sack_receive(SACK_DEV ulong *board, SACK_DEV ulong *frontier,
    ulong start, ulong stop, ulong flow, SACK_DEV ulong *error
) {
    if (stop <= start || stop <= *frontier) return true;
    SackRing sorted = sack_ring(board, 1), recent = sack_ring(board, 2);
    SackRange v = {start, stop};
    ulong first = sack_first_ending_at(sorted, start), ignored = 0;
    ulong next = sack_absorb(sorted, first, v, 0, ignored);
    for (ulong i = first; i < next; ++i) {
        ulong key = sack_get(sorted, i).start, j = 0;
        while (j < recent.p[1] && sack_get(recent, j).start != key) ++j;
        if (j == recent.p[1]) {
            set_semantic_error(error, 96, NONE);
            return false;
        }
        sack_remove(recent, j, 1);
    }
    if (start <= *frontier) {
        *frontier = v.end;
        sack_remove(sorted, first, next - first);
        return true;
    }
    return sack_replace(sorted, first, next, v, flow, error) &&
        sack_replace(recent, 0, 0, v, flow, error);
}

SACK_FN bool sack_blocks(SACK_DEV ulong *tcp_state, SACK_DEV ulong *row,
    SACK_DEV ulong *board, SACK_REF ulong *ack
) {
    SackRing recent = sack_ring(board, 2);
    ulong n = min(recent.p[1], 4ul);
    if (!n) return true;
    SACK_DEV ulong *slot = sack_slot(tcp_state, row, ack[PK_ID], true);
    if (!slot) return false;
    slot[1] = ack[PK_META_1];
    for (uint j = 0; j < 4; ++j) {
        SackRange v = {0, 0};
        if (j < n) v = sack_get(recent, j);
        slot[2 + 2*j] = v.start;
        slot[3 + 2*j] = v.end;
    }
    ack[PK_SIZE] += 4 + n * 8;
    ack[PK_KIND] = (ack[PK_KIND] & ~PK_KIND_MASK) | TCP_SACK_ACK_PACKET;
    ack[PK_META_1] = ack[PK_META_2];
    ack[PK_META_2] = n;
    return true;
}
#endif
#endif
