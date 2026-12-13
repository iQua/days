// Read-only ownership transfer at the existing serial dispatch boundary.
// Fold into the tentative slot before control advances. The host consumes
// exactly the slots below C_ROUNDS, so even a failed final sweep is invisible.
inline void viz_finalize(device ulong *lp_state, const device ulong *params,
                         const device ulong *control, const device ulong *scheduler,
                         uint lane, threadgroup ulong2 *partial) {
    device ulong *base = viz_base(lp_state, 0, params);
    device ulong *slot = viz_slot(base, control[C_ROUNDS]);
    const device VizOwner *owners = (const device VizOwner *)(base + 3);
    ulong n = params[P_NODE_COUNT];
    if (lane < 32) {
        ulong2 total = 0;
        bool invalid = false;
        for (ulong i = lane; i < n; i += 32) {
            ulong events = lp_state[i * LP_STATE_WORDS + L_TRANSITIONS] - owners[i].transitions;
            ulong2 count = ulong2(events, owners[i].messages);
            invalid |= owners[i].invalid != 0 || any(total > ulong2(NONE) - count);
            total += count;
        }
        partial[lane] = invalid ? ulong2(NONE) : total;
    }
    const device ulong *ranges = base + base[1];
    for (ulong row = lane; row < base[0]; row += 1024) {
        ulong busy = 0, waiting = 0, marks = 0, xoff = 0, xon = 0, paused = 0;
        for (ulong i = ranges[row]; i < ranges[row + 1]; ++i) {
            ulong id = base[i];
            if (id < n) {
                const device VizOwner &v = owners[id];
                busy = max(busy, v.busy);
                waiting = max(waiting, v.waiting);
                marks += v.marks;
                if (v.waiting > v.limit) paused |= 256;
                ulong pfc = pfc_queue_row(id, params, scheduler);
                if (pfc != NONE) paused |= pfc_paused_mask(pfc, scheduler);
            } else {
                // One private (pause,resume) pair per emitting ingress monitor.
                xoff += base[id];
                xon += base[id + 1];
            }
        }
        device ulong *out = slot + 6 + row * 4;
        out[0] = busy;
        out[1] = waiting;
        out[2] = marks | (xoff << 32);
        out[3] = xon | (paused << 32);
        if ((marks | xoff | xon) > 0xfffffffful) out[3] = NONE;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (lane == 0) {
        ulong2 total = 0;
        bool invalid = false;
        for (uint j = 0; j < 32; ++j) {
            invalid |= any(total > ulong2(NONE) - partial[j]) || all(partial[j] == ulong2(NONE));
            total += partial[j];
        }
        slot[4] = invalid ? 0 : total.x;
        slot[5] = total.y;
    }
}
