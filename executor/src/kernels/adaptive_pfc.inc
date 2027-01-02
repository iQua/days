// Adaptive switches own several ports. The PFC directory of a switch gives
// their first device row, their count, then the PFC row of each port or NONE.
ADAPTIVE_FN ulong adaptive_pfc_row(
    ulong node, ulong port,
    const ADAPTIVE_DEVICE ulong *params,
    const ADAPTIVE_DEVICE ulong *scheduler_state
) {
    ulong row = pfc_queue_row(node, params, scheduler_state);
    if (row == NONE || port == node) {
        return row;
    }
    return scheduler_state[row + 2 + port - scheduler_state[row]];
}

// Called only on a crossing, after the monitor on this port has changed.
// All rows read here have the same owner as the issuing monitor.
ADAPTIVE_FN bool other_port_asks(
    ulong node, ulong ingress, ulong priority,
    const ADAPTIVE_DEVICE ulong *params,
    const ADAPTIVE_DEVICE ulong *scheduler_state
) {
    ulong directory = pfc_queue_row(node, params, scheduler_state);
    ulong count = scheduler_state[directory + 1];
    ulong link = scheduler_state[ingress + PI_LINK];
    for (ulong i = 0; i < count; ++i) {
        ulong row = scheduler_state[directory + 2 + i];
        if (row != NONE) {
            ulong other = pfc_enabled_ingress(row, link, priority, scheduler_state);
            if (other != NONE && other != ingress &&
                scheduler_state[other + PI_ASSERTED + priority] != 0) {
                return true;
            }
        }
    }
    return false;
}
