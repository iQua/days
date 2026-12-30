// Resolve the data queue decision before choosing the ring. Count the bytes we
// actually keep, but record the incoming packet while its data is still intact.
if (params[P_SPRAY_OFFSET + 1] != 0) {
    ulong kind = event[PK_KIND] & PK_KIND_MASK;
    uint arrives = kind == ROCE_TRIMMED_PACKET ? TRIM_ARRIVES_TRIMMED :
        (kind == DATA_PACKET || kind == TCP_DATA_PACKET || kind == ROCE_DATA_PACKET)
            ? TRIM_ARRIVES_DATA : TRIM_ARRIVES_CONTROL;
    ulong high = node + params[P_NODE_COUNT];
    bool selective = kind == ROCE_DATA_PACKET &&
        roce_selective_tx_offset(event[PK_FLOW], params, tcp_state) != NONE;
    TrimArrival next = trim_arrive(
        params[P_SPRAY_OFFSET + 1], params[P_SPRAY_OFFSET + 2], params[P_SPRAY_OFFSET + 3],
        queue_meta[high * QUEUE_META_WORDS + 4], node_state[node_base + N_NEXT_PAYLOAD],
        arrives, (uint)admission, selective, event[PK_SIZE]);
    admission = next.outcome;
    if (admission == TRIM_TRIMMED) {
        if (!record_arrival(
                node, event, 4, error, params, summary, observation_meta, observed, arrivals)) {
            return false;
        }
        node_state[node_base + N_NEXT_PAYLOAD] = next.trimmed_packets;
        event[PK_KIND] = (event[PK_KIND] & ~PK_KIND_MASK) | ROCE_TRIMMED_PACKET;
        event[PK_SIZE] = next.size_bytes;
        if (links[egress * LINK_WORDS + 1] == flows[event[PK_FLOW] * FLOW_WORDS + 1]) {
            event[PK_META_2] |= 2ul;
        }
    }
    if (admission == TRIM_HIGH || admission == TRIM_TRIMMED) {
        ring = high;
    }
}
