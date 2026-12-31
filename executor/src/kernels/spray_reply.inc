// The entropy hashes use the data endpoints. Reverse only the decoded trip.
bool reply = pk != DATA_PACKET && pk != TCP_DATA_PACKET && pk != ROCE_DATA_PACKET;
#if DAYS_PLB
reply = reply && pk != SWIFT_DATA_PACKET;
#endif
#if DAYS_FALCON
reply = reply && pk != FALCON_DATA_PACKET;
#endif
#if DAYS_TRIM
reply = reply && pk != ROCE_TRIMMED_PACKET;
#endif
if (reply) {
    uint slot = src_slot;
    src_slot = dst_slot;
    dst_slot = slot;
    uint sw = src_sw;
    src_sw = dst_sw;
    dst_sw = sw;
}
#if DAYS_PLB
if (row[SF_ROUTED] == SF_PLB) {
    rank = plb_rank(fabric_kind, param_a, param_b, tcp_state[base + SP_SEED],
        row[reply ? SF_REPLY_KEY : SF_KEY], src_sw, dst_sw, choice);
}
#endif
