#if DAYS_FALCON
// The steps of a Falcon queue pair at its two hosts, as in `scalar/host/falcon.rs`. One text for
// both kernels. The rules of the two ends are in falcon.inc, the words in device_falcon.rs. The
// file that includes this one also defines
//   FALCON_STEP          what a function of its own needs
//   FALCON_SOURCE(flow), FALCON_TARGET(flow)  the rows of a flow at its two ends
//   FALCON_ENQUEUE(packet)  puts a packet into the source queue of `node`.
#define FALCON_ACK_BYTES 94ul  // with the lower layers
#define FALCON_EACK_BYTES 134ul
#define FALCON_NACK_BYTES 102ul
#define FALCON_EXHAUSTED 2ul
#define FALCON_SENDS 1ul
#define FALCON_RESTS 0ul
#define FALCON_EMIT_PARAMS \
    FALCON_STATE ulong *error, const FALCON_STATE ulong *params, FALCON_STATE ulong *node_state, \
    FALCON_STATE ulong *fel_meta, FALCON_STATE ulong *fel_records, \
    FALCON_STATE ulong *remote_meta, FALCON_STATE ulong *remote_staging, \
    FALCON_STATE ulong *stream_state, FALCON_STATE ulong *stream_records, \
    FALCON_STATE ulong *tcp_state
#define FALCON_EMIT error, params, node_state, fel_meta, fel_records, remote_meta, \
    remote_staging, stream_state, stream_records, tcp_state
#define FALCON_QUEUE_PARAMS \
    FALCON_STATE ulong *queue_meta, FALCON_STATE ulong *queue_records, \
    FALCON_STATE ulong *summary, FALCON_STATE ulong *observation_meta, \
    FALCON_STATE ulong *observed
#define FALCON_QUEUE queue_meta, queue_records, summary, observation_meta, observed

FALCON_FN FALCON_STATE ulong *falcon_receiver_row(
    ulong flow, const FALCON_STATE ulong *params, FALCON_STATE ulong *tcp_state) {
    return tcp_state + params[P_TCP_RECEIVER_OFFSET] + FALCON_TARGET(flow) * TCP_RECEIVER_WORDS;
}

FALCON_FN FALCON_STATE ulong *falcon_sender(
    ulong flow, const FALCON_STATE ulong *params, FALCON_STATE ulong *tcp_state) {
    return tcp_state + falcon_receiver_row(flow, params, tcp_state)[2];
}

// The receiver of a flow at this host, or null.
FALCON_FN FALCON_STATE ulong *falcon_receiver(
    ulong node, ulong flow, const FALCON_STATE ulong *params, const FALCON_STATE ulong *flows,
    FALCON_STATE ulong *tcp_state) {
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS + 1] != node) {
        return nullptr;
    }
    FALCON_STATE ulong *row = falcon_receiver_row(flow, params, tcp_state);
    return row[0] == FALCON_RECEIVER_MARKER ? tcp_state + row[1] : nullptr;
}

// The bytes below the first packet that has not arrived.
FALCON_FN ulong falcon_frontier(const FALCON_STATE ulong *r) {
    return min(r[FR_BASE] * r[FR_MTU], r[FR_TOTAL_BYTES]);
}

// The first half of `falcon::settle`: writes what the card reads into the row of the sender, and
// replaces the pending timeout if the first timer is due at another time.
FALCON_FN bool falcon_before_card(
    ulong node, ulong flow, ulong now, FALCON_STATE ulong *row, FALCON_LOCAL bool &emit_timeout,
    FALCON_STATE ulong *error, const FALCON_STATE ulong *params, FALCON_STATE ulong *fel_meta,
    FALCON_STATE ulong *fel_records, FALCON_STATE ulong *stream_state,
    FALCON_STATE ulong *tcp_state) {
    FALCON_STATE ulong *s = falcon_sender(flow, params, tcp_state);
    row[G_ROCE_SND_UNA] = min(s[FS_BASE] * s[FS_MTU], s[FS_TOTAL_BYTES]);
    row[G_RATE_FIRST] = s[FS_LAST_SEND];
    row[G_RATE_INTERVAL] = s[FS_GAP];
    row[G_FALCON_NEED] = (s[FS_FLAGS] & FF_FAILED) != 0ul ? FALCON_EXHAUSTED
        : falcon_choice(s) != FALCON_NONE ? FALCON_SENDS : FALCON_RESTS;
    ulong due = falcon_due(s);
    if (due != FALCON_NONE) {
        due = max(due, now);
        if (due > params[P_STOP_TIME]) {
            due = FALCON_NONE;
        }
    }
    ulong old = row[G_ROCE_RTO_DEADLINE];
    if (due == old) {
        return true;
    }
    row[G_ROCE_RTO_DEADLINE] = due;
    emit_timeout = due != FALCON_NONE;
    return old == FALCON_NONE || heap_remove_timer(
        node, flow, row[G_PAYLOAD], old, error, params, fel_meta, fel_records, stream_state,
        tcp_state);
}

// The card has chosen the sender.
FALCON_FN bool falcon_frame(
    ulong flow, ulong now, ulong payload, FALCON_STATE ulong *row, FALCON_LOCAL ulong *data,
    const FALCON_STATE ulong *params, FALCON_STATE ulong *tcp_state) {
    FalconFrame frame;
    if (falcon_on_frame(falcon_sender(flow, params, tcp_state), now, frame) != FALCON_OK) {
        return false;
    }
    if (!frame.repeated) {
        row[G_PACKETS] += 1ul;
        row[G_BYTES] += frame.bytes;
    }
    row[G_STATUS] = 1ul;
    packet_clear(data);
    data[E_TIME] = now;
    data[E_PHASE] = 1ul;
    data[PK_ID] = payload;
    data[PK_FLOW] = flow;
    data[PK_SIZE] = frame.bytes;
    data[PK_KIND] = FALCON_DATA_PACKET;
    data[PK_META_0] = frame.psn;
    data[PK_META_1] = now;
    data[PK_META_2] = (frame.ack_request ? 1ul : 0ul) | (frame.eack_request ? 2ul : 0ul);
    return true;
}

// Swift's round of PLB with the numbers of a Falcon reply.
FALCON_FN void falcon_plb(
    ulong flow, FalconOutcome outcome, const FALCON_STATE ulong *params,
    FALCON_STATE ulong *tcp_state) {
    ulong base = params[P_SPRAY_OFFSET];
    FALCON_STATE ulong *row =
        tcp_state + tcp_state[base + SP_FLOW_TABLE_OFF] + flow * SPRAY_FLOW_WORDS;
    if (row[SF_ROUTED] != SF_PLB) {
        return;
    }
    FALCON_STATE ulong *p = tcp_state + row[SF_PLB_OFF];
    PlbAck next = plb_ack(
        (uint)p[0], (uint)(p[0] >> 32), (uint)p[1], (uint)p[2], (uint)p[3], (uint)p[4], p[5],
        outcome.acked, outcome.delay, outcome.target, outcome.window);
    p[2] = next.acked;
    p[3] = next.congested;
    p[4] = next.congested_rounds;
    p[5] = next.moves;
}

// An ACK, extended ACK or NACK arrives at the sender. `sender_next` follows.
FALCON_STEP bool falcon_reply_arrival(
    ulong node, const FALCON_LOCAL ulong *event, FALCON_STATE ulong *error,
    const FALCON_STATE ulong *params, FALCON_STATE ulong *generators,
    const FALCON_STATE ulong *flows, FALCON_STATE ulong *summary,
    FALCON_STATE ulong *observation_meta, FALCON_STATE ulong *observed,
    FALCON_STATE ulong *arrivals, FALCON_STATE ulong *tcp_state, FALCON_LOCAL CardStep &step) {
    ulong flow = event[PK_FLOW];
    FALCON_STATE ulong *row = generators + FALCON_SOURCE(flow) * GENERATOR_WORDS;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS] != node ||
        row[G_VALID] == 0ul || row[G_OWNER] != node || row[G_KIND] != GENERATOR_KIND_FALCON ||
        row[G_FEEDBACK] == NONE) {
        set_semantic_error(error, 83, node);
        return false;
    }
    FalconReply reply;
    reply.kind = (uint)((event[PK_KIND] & PK_KIND_MASK) - FALCON_ACK_PACKET);
    reply.word = event[PK_META_0];
    reply.t1 = event[PK_META_1];
    reply.meta = event[PK_META_2];
    reply.low = 0ul;
    reply.high = 0ul;
    if (reply.kind == FALCON_EACK) {
        FALCON_STATE ulong *live = SACK_ROW(node);
        FALCON_STATE ulong *slot = sack_slot(tcp_state, live, event[PK_ID], false);
        if (!slot) {
            set_semantic_error(error, 96, node);
            return false;
        }
        reply.low = slot[2];
        reply.high = slot[3];
        sack_erase(tcp_state, live, slot);
    }
    if (!record_arrival(
            node, event, 3, error, params, summary, observation_meta, observed, arrivals)) {
        return false;
    }
    row[G_FEEDBACK] += 1ul;
    step.sender = true;
    step.waited = card_waits(row);
    FALCON_STATE ulong *s = falcon_sender(flow, params, tcp_state);
    ulong scale = row[G_SWIFT_SCALE_OFFSET];
    ulong adder = scale == NONE ? 0ul
        : tcp_state[scale + swift_scale_bin(s[FS_FCWND], s[FS_MIN_CWND], s[FS_MAX_CWND])];
    FalconOutcome outcome;
    if (falcon_on_reply(
            s, adder, reply, event[E_TIME], params[P_SPRAY_OFFSET] != NONE, outcome) !=
        FALCON_OK) {
        set_semantic_error(error, 84, node);
        return false;
    }
    if (outcome.plb) {
        falcon_plb(flow, outcome, params, tcp_state);
    }
    return true;
}

// The pending timeout of a sender comes. `sender_next` follows.
FALCON_STEP bool falcon_timeout(
    ulong node, const FALCON_LOCAL ulong *event, ulong popped_timer_owner,
    FALCON_STATE ulong *error, const FALCON_STATE ulong *params, FALCON_STATE ulong *generators,
    FALCON_STATE ulong *tcp_state, FALCON_LOCAL CardStep &step) {
    ulong flow = event[PK_FLOW];
    FALCON_STATE ulong *row = generators + FALCON_SOURCE(flow) * GENERATOR_WORDS;
    bool armed = row[G_OWNER] == node && row[G_ROCE_RTO_DEADLINE] == event[E_TIME] &&
        row[G_PAYLOAD] == event[E_PAYLOAD];
    if (armed != (popped_timer_owner != NONE && popped_timer_owner == flow)) {
        set_semantic_error(error, 61, node);
        return false;
    }
    if (!armed) {
        return true;
    }
    row[G_ROCE_RTO_DEADLINE] = NONE;
    step.sender = true;
    step.waited = card_waits(row);
    falcon_on_timer(falcon_sender(flow, params, tcp_state), event[E_TIME]);
    return true;
}

// Sends a reply of the receiver. The bitmap of an extended ACK waits beside it at the host.
FALCON_FN bool falcon_answer(
    ulong node, const FALCON_LOCAL ulong *event, ulong flow, FalconReply reply, ulong label,
    FALCON_QUEUE_PARAMS, FALCON_EMIT_PARAMS) {
    if (reply.kind == FALCON_NO_REPLY) {
        return true;
    }
    ulong node_base = node * NODE_WORDS;
    ulong payload = 0ul;
    if (!allocate_tcp_payload(node, node_state, params, payload) ||
        node_state[node_base + N_COUNTER_0] == NONE) {
        set_semantic_error(error, 87, node);
        return false;
    }
    node_state[node_base + N_COUNTER_0] += 1ul;
    if (reply.kind == FALCON_EACK) {
        FALCON_STATE ulong *slot = sack_slot(tcp_state, SACK_ROW(node), payload, true);
        if (!slot) {
            set_semantic_error(error, 96, node);
            return false;
        }
        slot[1] = 1ul;
        slot[2] = reply.low;
        slot[3] = reply.high;
    }
    FALCON_LOCAL ulong packet[EVENT_WORDS];
    packet_clear(packet);
    packet[E_TIME] = event[E_TIME];
    packet[E_PHASE] = 1ul;
    packet[PK_ID] = payload;
    packet[PK_FLOW] = flow;
    packet[PK_SIZE] = reply.kind == FALCON_ACK ? FALCON_ACK_BYTES
        : reply.kind == FALCON_EACK ? FALCON_EACK_BYTES : FALCON_NACK_BYTES;
    packet[PK_KIND] = FALCON_ACK_PACKET + (ulong)reply.kind;
    packet[PK_META_0] = reply.word;
    packet[PK_META_1] = reply.t1;
    packet[PK_META_2] = reply.meta;
    ulong base = params[P_SPRAY_OFFSET];
    if (base != NONE &&
        tcp_state[tcp_state[base + SP_FLOW_TABLE_OFF] + flow * SPRAY_FLOW_WORDS + SF_ROUTED] ==
            SF_PLB) {
        packet[PK_KIND] = pk_with_spray(packet[PK_KIND], (uint)label);
    }
    if (!FALCON_ENQUEUE(packet) ||
        !record_sourced(node, packet, error, params, summary, observation_meta, observed)) {
        return false;
    }
    if (node_state[node_base + N_SERVICE_VALID] != 0ul ||
        node_state[node_base + N_READY_PENDING] != 0ul) {
        return true;
    }
    node_state[node_base + N_READY_PENDING] = 1ul;
    return emit_child(node, event, node, TX_READY, event[E_TIME], packet, FALCON_EMIT);
}

// Sets the timer of a receiver that holds an ACK back, unless its last one is still to come.
FALCON_FN bool falcon_ack_timer(
    ulong node, const FALCON_LOCAL ulong *event, ulong flow, FALCON_STATE ulong *r,
    FALCON_EMIT_PARAMS) {
    ulong due = r[FR_ACK_DUE];
    if (due == FALCON_NONE || (r[FR_LABEL_FLAGS] & FR_ACK_TIMER_ARMED) != 0ul ||
        due > params[P_STOP_TIME]) {
        return true;
    }
    r[FR_LABEL_FLAGS] |= FR_ACK_TIMER_ARMED;
    FALCON_LOCAL ulong token[EVENT_WORDS];
    swift_token_packet(r[FR_ACK_TIMER_PAYLOAD], flow, FALCON_ACK_TIMER_PACKET, token);
    return emit_child(node, event, node, PACING_TIMER, due, token, FALCON_EMIT);
}

// A data packet arrives at the receiver.
FALCON_STEP bool falcon_data_arrival(
    ulong node, const FALCON_LOCAL ulong *event, const FALCON_STATE ulong *flows,
    FALCON_STATE ulong *arrivals, FALCON_QUEUE_PARAMS, FALCON_EMIT_PARAMS) {
    ulong flow = event[PK_FLOW];
    FALCON_STATE ulong *r = falcon_receiver(node, flow, params, flows, tcp_state);
    ulong received = node * NODE_WORDS + N_COUNTER_2;
    ulong flags = event[PK_META_2];
    ulong label =
        pk_has_spray(event[PK_KIND]) ? (ulong)pk_spray_val(event[PK_KIND]) : 0ul;
    FalconArrival arrival;
    if (!r || node_state[received] == NONE || falcon_on_data(
            r, event[E_TIME], event[PK_SIZE], event[PK_META_0], (flags & 1ul) != 0ul,
            (flags & 2ul) != 0ul, event[PK_META_1], label, arrival) != FALCON_OK) {
        set_semantic_error(error, 86, node);
        return false;
    }
    node_state[received] += 1ul;
    return record_arrival(
            node, event, 2, error, params, summary, observation_meta, observed, arrivals) &&
        falcon_answer(node, event, flow, arrival.reply, label, FALCON_QUEUE, FALCON_EMIT) &&
        falcon_ack_timer(node, event, flow, r, FALCON_EMIT);
}

// The timer of a receiver comes: it sends the ACK that it has held back. After an ACK in between,
// the timer can come too early. Then it is set again.
FALCON_STEP bool falcon_ack_tick(
    ulong node, const FALCON_LOCAL ulong *event, const FALCON_STATE ulong *flows,
    FALCON_QUEUE_PARAMS, FALCON_EMIT_PARAMS) {
    ulong flow = event[PK_FLOW];
    FALCON_STATE ulong *r = falcon_receiver(node, flow, params, flows, tcp_state);
    if (!r || (r[FR_LABEL_FLAGS] & FR_ACK_TIMER_ARMED) == 0ul ||
        r[FR_ACK_TIMER_PAYLOAD] != event[E_PAYLOAD]) {
        set_semantic_error(error, 86, node);
        return false;
    }
    FalconReply reply = falcon_on_ack_timer(r, event[E_TIME]);
    ulong label = falcon_low(r[FR_LABEL_FLAGS]);
    return falcon_answer(node, event, flow, reply, label, FALCON_QUEUE, FALCON_EMIT) &&
        falcon_ack_timer(node, event, flow, r, FALCON_EMIT);
}
#endif
