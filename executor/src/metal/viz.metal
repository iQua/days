// Only the observed library includes this file. The first N * LP_STATE_WORDS
// words still have the original ABI. An LP's error pointer addresses its own
// row in that prefix. No extra argument has to travel through dispatch_event.
struct VizOwner {
    ulong completion;
    ulong busy;
    ulong waiting;
    ulong limit;
    ulong horizon;
    ulong marks;
    ulong messages;
    ulong transitions;
    ulong commands;
    ulong commands_end;
    ulong invalid;
};

inline device ulong *viz_base(device ulong *lp, ulong node, const device ulong *params) {
    return lp + (params[P_NODE_COUNT] - node) * LP_STATE_WORDS;
}

inline device VizOwner &viz_owner(device ulong *lp, ulong node, const device ulong *params) {
    return ((device VizOwner *)(viz_base(lp, node, params) + 3))[node];
}

inline device ulong *viz_slot(device ulong *base, ulong round) {
    return base + base[2] + (round % 64) * (6 + 4 * base[0]);
}

inline void viz_reset(device ulong *lp_state, ulong node, const device ulong *params,
                      const device ulong *control) {
    device ulong *base = viz_base(lp_state, 0, params);
    device ulong *lp = lp_state + node * LP_STATE_WORDS;
    device VizOwner &v = viz_owner(lp, node, params);
    ulong f = control[C_FRONTIER];
    v.horizon = control[C_HORIZON_HI] != 0 ? NONE : control[C_HORIZON_LO];
    v.busy = min(v.horizon, max(f, v.completion)) - f;
    v.marks = 0;
    v.messages = 0;
    v.transitions = lp[L_TRANSITIONS];
    for (ulong word = v.commands; word < v.commands_end; ++word) {
        base[word] = 0;
    }
    if (node == 0) {
        device ulong *slot = viz_slot(base, control[C_ROUNDS]);
        slot[0] = control[C_ROUNDS];
        slot[1] = f;
        slot[2] = control[C_HORIZON_LO];
        slot[3] = control[C_HORIZON_HI];
    }
}

inline void viz_enqueue(device VizOwner &v, ulong bytes) {
    v.invalid |= ulong(bytes > NONE - v.waiting);
    v.waiting += bytes;
}

inline void viz_service(device VizOwner &v, ulong start, ulong end, ulong bytes) {
    if (start < v.completion || end <= start || bytes > v.waiting) {
        v.invalid = 1;
        return;
    }
    v.busy += min(end, v.horizon) - start;
    v.completion = end;
    v.waiting -= bytes;
}

inline void viz_command(device ulong *lp, ulong node, const device ulong *params,
                        const device ulong *scheduler, ulong ingress, ulong pause) {
    device VizOwner &v = viz_owner(lp, node, params);
    ulong row = scheduler[params[P_PFC_OFFSET] + node];
    ulong index = (ingress - scheduler[row + 4]) / PFC_INGRESS_WORDS;
    ulong offset = v.commands + 2 * index + (pause == 0);
    device ulong *base = viz_base(lp, node, params);
    if (offset >= v.commands_end || base[offset] == 0xfffffffful) {
        v.invalid = 1;
    } else {
        base[offset] += 1;
    }
}
