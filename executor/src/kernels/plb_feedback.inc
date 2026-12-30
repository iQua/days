// Swift has already returned for stale and final feedback. Only this sender writes its block.
if (fb_kind != SWIFT_RESOURCE_NACK_PACKET) {
    ulong base = params[P_SPRAY_OFFSET];
    ulong pos = tcp_state[base + SP_FLOW_TABLE_OFF] + flow * SPRAY_FLOW_WORDS;
    if (tcp_state[pos + SF_ROUTED] == SF_PLB) {
        ulong off = tcp_state[pos + SF_PLB_OFF];
        ulong config = tcp_state[off];
        PlbAck next = plb_ack(
            (uint)config, (uint)(config >> 32), (uint)tcp_state[off + 1u],
            (uint)tcp_state[off + 2u], (uint)tcp_state[off + 3u], (uint)tcp_state[off + 4u],
            tcp_state[off + 5u], num_acked, sdelay, target, min(fprev, nprev));
        tcp_state[off + 2u] = next.acked;
        tcp_state[off + 3u] = next.congested;
        tcp_state[off + 4u] = next.congested_rounds;
        tcp_state[off + 5u] = next.moves;
    }
}
