// A packet arrives at a switch under adaptive routing. If several shortest ways lead on, the switch
// chooses one here, before admission, and the choice becomes a digit of the rank of the packet's
// path. The query for the port then reads the rank. `device_spray` describes the words.
#if DAYS_ADAPTIVE
// The row of the port that sends on `link`.
ADAPTIVE_FN ulong adaptive_port(
    ulong link, const ADAPTIVE_DEVICE ulong *params, const ADAPTIVE_DEVICE ulong *tcp_state
) {
    return tcp_state[tcp_state[params[P_SPRAY_OFFSET] + SP_PORT_ROWS_OFF] + link];
}

// The bytes at a port: those of all classes that wait and the whole packet in service.
ADAPTIVE_FN ulong adaptive_load(
    ulong port,
    const ADAPTIVE_DEVICE ulong *params,
    const ADAPTIVE_DEVICE ulong *node_state,
    const ADAPTIVE_DEVICE ulong *queue_meta,
    const ADAPTIVE_DEVICE ulong *in_service,
    const ADAPTIVE_DEVICE ulong *tcp_state
) {
    ulong bytes = queue_meta[port * QUEUE_META_WORDS + 4];
#if DAYS_TRIM
    if (params[P_SPRAY_OFFSET + 1] != 0) {
        bytes += queue_meta[(port + HIGH_ROWS) * QUEUE_META_WORDS + 4];
    }
#endif
    if (node_state[port * NODE_WORDS + N_SERVICE_VALID] != 0) {
        bytes += in_service[port * EVENT_WORDS + PK_SIZE];
    }
    return bytes;
}

ADAPTIVE_FN bool adaptive_arrive(
    ulong node,
    ADAPTIVE_LOCAL ulong *event,
    const ADAPTIVE_DEVICE ulong *params,
    const ADAPTIVE_DEVICE ulong *node_state,
    const ADAPTIVE_DEVICE ulong *queue_meta,
    const ADAPTIVE_DEVICE ulong *in_service,
    ADAPTIVE_DEVICE ulong *tcp_state
) {
    if (!pk_has_spray(event[PK_KIND])) {
        return false;
    }
    ulong base = params[P_SPRAY_OFFSET];
    ulong pk = event[PK_KIND] & PK_KIND_MASK;
    const ADAPTIVE_DEVICE ulong *row =
        tcp_state + tcp_state[base + SP_FLOW_TABLE_OFF] + event[PK_FLOW] * SPRAY_FLOW_WORDS;
    // Data goes to the target of its flow, every reply to the source.
    bool data = pk == DATA_PACKET || pk == TCP_DATA_PACKET || pk == ROCE_DATA_PACKET;
#if DAYS_TRIM
    data = data || pk == ROCE_TRIMMED_PACKET;
#endif
    uint host = (uint)row[data ? SF_DST_SLOT : SF_SRC_SLOT];
    uint leaf = (uint)tcp_state[tcp_state[base + SP_HOST_SWITCH_OFF] + host];
    ulong kind = tcp_state[base + SP_FABRIC_KIND];
    uint leaves = (uint)tcp_state[base + SP_PARAM_A];
    uint width = (uint)tcp_state[base + SP_PARAM_B];
    uint sw = (uint)node_state[node * NODE_WORDS + N_EGRESS];
    ADAPTIVE_DEVICE ulong *state = tcp_state + tcp_state[base + SP_SWITCHES_OFF] + (ulong)sw * 2;
    AdaptiveRoute way = adaptive_route(
        kind, leaves, width, tcp_state[base + SP_SEED], sw, state[1], host, leaf);
    if (way.kind != ADAPTIVE_COMPARE) {
        return way.kind != ADAPTIVE_INVALID;
    }
    // The uplinks of a switch are one row of a link table, in the order of the next switches.
    ulong links = sw < leaves
        ? tcp_state[base + SP_LINK_A_OFF] + (ulong)sw * width
        : tcp_state[base + SP_LINK_C_OFF] + (ulong)(sw - leaves) * width;
    uint first = sw < leaves ? leaves : 2u * leaves;
    uint seen[3] = {(uint)way.first, way.second, state[0] == 0 ? 0u : (uint)(state[0] - 1)};
    ulong bytes[3] = {0, 0, 0};
    for (uint i = 0; i < (state[0] == 0 ? 2u : 3u); ++i) {
        ulong port = adaptive_port(tcp_state[links + (seen[i] - first) % width], params, tcp_state);
        bytes[i] = adaptive_load(port, params, node_state, queue_meta, in_service, tcp_state);
    }
    AdaptiveChoice choice = adaptive_choose(
        state[1], state[0] != 0, seen[2], seen[0], seen[1], bytes[0], bytes[1], bytes[2]);
    if (!choice.valid) {
        return false;
    }
    // `adaptive::refine`.
    uint rank = (choice.port - first) % width;
    if (sw >= leaves) {
        rank += pk_spray_val(event[PK_KIND]) / width * width;
    } else if (kind == 0 && sw / width != leaf / width) {
        rank *= width;
    }
    event[PK_KIND] = pk_with_spray(event[PK_KIND] & ~(PK_SPRAY_VALID | PK_SPRAY_MASK), rank);
    state[0] = (ulong)choice.port + 1;
    state[1] = choice.decisions;
    return true;
}
#endif
