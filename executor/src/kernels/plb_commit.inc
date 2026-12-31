// Only the source reads the move counter. The value on the packet fixes all later hops.
#if DAYS_FALCON
if (pk == SWIFT_DATA_PACKET || pk == FALCON_DATA_PACKET) {
#else
if (pk == SWIFT_DATA_PACKET) {
#endif
    ulong pos = tcp_state[base + SP_FLOW_TABLE_OFF] + flow * SPRAY_FLOW_WORDS;
    if (tcp_state[pos + SF_ROUTED] != SF_PLB) {
        return kind_word;
    }
    ulong moves = tcp_state[tcp_state[pos + SF_PLB_OFF] + 5u];
    return pk_with_spray(kind_word,
        plb_label(tcp_state[base + SP_SEED], tcp_state[pos + SF_KEY], moves));
}
