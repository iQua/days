// A header triggers selective repair without changing the receive window.
if (trimmed) {
    if (!is_sel) {
        set_semantic_error(error, 86, node);
        return false;
    }
    ulong rx_off = receiver_row[1];
    ulong total = tcp_state[rx_off + SRX_TOTAL];
    ulong mtu = tcp_state[rx_off + SRX_MTU];
    ulong psn = event[PK_META_0];
    uint answer = trim_answer(mtu, total, tcp_state[rx_off + SRX_REORDER],
        tcp_state[rx_off + SRX_EXPECTED_ORD], psn);
    if (answer == TRIM_ANSWER_INVALID) {
        set_semantic_error(error, 86, node);
        return false;
    }
    if (answer == TRIM_ANSWER_NACK) {
        feedback = true;
        reply_size = tcp_state[rx_off + SRX_ACK_SIZE];
        reply_kind = ROCE_SELECTIVE_NACK_PACKET;
        reply_m0 = psn;
        reply_m1 = event[PK_META_1];
        ulong ce = (event[PK_KIND] & PK_ECN_FLAG) != 0;
        ulong reason = trim_reason((event[PK_META_2] & 2ul) != 0);
        reply_m2 = sel_size_of_ord(mtu, total, psn / mtu) | (ce << 32) |
            (reason << 33) | ((event[PK_META_2] & 1ul) << 35);
    }
} else
