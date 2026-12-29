// The entropy hashes use the data endpoints. Reverse only the decoded trip.
bool reply = pk != DATA_PACKET && pk != TCP_DATA_PACKET && pk != ROCE_DATA_PACKET;
if (reply) {
    uint slot = src_slot;
    src_slot = dst_slot;
    dst_slot = slot;
    uint sw = src_sw;
    src_sw = dst_sw;
    dst_sw = sw;
}
