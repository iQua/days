    // Within a power-of-two subgroup, adjoining lanes handle adjoining channels.
    ulong target = ulong(blockIdx.x) * blockDim.y + threadIdx.y;
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_MERGE] == 0 ||
        target >= OWNED_LP_COUNT
    ) {
        return;
    }
#if DAYS_ROUND_MODULE == 2
    ulong owned_index = target;
    target = OWNED_LP(target);
#endif
    uint width = blockDim.x;
    uint part = threadIdx.x;
    uint lane = (threadIdx.y * width + part) % 32;
    uint mask = (0xffffffffu >> (32 - width)) << (lane - part);
#if DAYS_SACK || DAYS_FALCON
    bool failed = part == 0 && !sack_merge(target, params, inbound_meta, inbound_producers, tcp_state);
    if (failed) set_semantic_error(lp_state + target * LP_STATE_WORDS, 96, target);
    if (__any_sync(mask, failed)) return;
#endif
#if DAYS_HPCC
    bool failed = part == 0 && !hpcc_exchange_merge_node(
        target, lp_state + target * LP_STATE_WORDS, params, inbound_meta,
        inbound_producers, tcp_state);
    if (__any_sync(mask, failed)) {
        return;
    }
#endif
    // Only a streams plan with a clipped ring selects the tracked entry.
    if (TRACK_CHANNEL_HIGH_WATER || params[P_STREAMS_ENABLED] != 0) {
        // Local pushes, pops and timer removals maintain the active list. For each inbound
        // channel, publish the producer's batch by increasing the count. Append its head
        // only when the channel was empty and the batch makes it nonempty.
        //
        // The inbound prefix ends at the service stream. The list has one slot per owned
        // stream, including generators, plus one for the heap. Restore the heap to index zero
        // when present. Other entries can appear in any order because the next event is the
        // unique minimum over the list.
        ulong meta =
            params[P_LP_STREAM_META_OFFSET] +
            ulong(target) * LP_STREAM_META_WORDS;
        ulong declared = stream_state[meta];
        // The packed prefixes end at the next LP's start, then at the active lists.
        ulong end = ulong(target) + 1 < params[P_NODE_COUNT]
            ? stream_state[meta + LP_STREAM_META_WORDS] : params[P_LP_ACTIVE_IDS_OFFSET];
        ulong active = stream_state[meta + 2];
        ulong active_count = stream_state[meta + 3];
#ifdef DAYS_MERGE_AUDIT
        if (part == 0) {
            RECORD_MERGE(params, stream_state, target, MA_INVOCATIONS, 1);
            for (ulong i = declared; i < end; ++i) {
                ulong id = stream_state[i] & ~CHANNEL_READY;
                if (id < params[P_SERVICE_STREAM_BASE]) {
                    visibility_audit(target, id, params, stream_state, stream_records);
                }
            }
        }
        __syncwarp(mask);
#endif
        if (
            part == 0 && active_count > 1 &&
            fel_meta[ulong(target) * META_WORDS + 3] != 0 &&
            stream_state[active] != NONE
        ) {
            for (ulong index = 1; index < active_count; ++index) {
                ulong entry = active + index * ACTIVE_STREAM_ENTRY_WORDS;
                if (stream_state[entry] == NONE) {
                    for (uint word = 0; word < ACTIVE_STREAM_ENTRY_WORDS; ++word) {
                        ulong value = stream_state[active + word];
                        stream_state[active + word] = stream_state[entry + word];
                        stream_state[entry + word] = value;
                    }
                    break;
                }
            }
        }
        // Append in inbound order. The rank counts marked, previously empty channels
        // in earlier lanes of this receiver's row. A partial final row still votes.
        ulong original_count = active_count;
        for (ulong base = declared; base < end; base += width) {
            ulong slot = base + part;
#ifdef DAYS_MERGE_AUDIT
            if (part == 0) {
                RECORD_MERGE(params, stream_state, target, MA_STREAMS_READ, min(ulong(width), end - base));
            }
#endif
            ulong marked = slot < end ? stream_state[slot] : 0;
            ulong stream = marked & ~CHANNEL_READY;
            bool append = false;
            if (marked != stream) {
                stream_state[slot] = stream;
                ulong written = stream_state[params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS];
                ulong stream_base = stream * META_WORDS;
                ulong count = stream_state[stream_base + 3];
                stream_state[stream_base + 3] = count + written;
                if constexpr (TRACK_CHANNEL_HIGH_WATER) {
                    record_channel_high_water(
                        params[P_CHANNEL_HIGH_WATER_OFFSET], stream_state, stream, count + written
                    );
                }
                append = count == 0;
            }
            uint heads = __ballot_sync(mask, append) & mask;
            if (append) {
                ulong rank = __popc(heads & ((1u << lane) - 1));
                ulong entry = active + (active_count + rank) * ACTIVE_STREAM_ENTRY_WORDS;
                stream_state[entry] = stream;
                ulong head = stream_state[stream * META_WORDS + 2];
                ulong record = stream_record_offset(stream, head, params, stream_state);
                for (uint word = 0; word < 4; ++word) {
                    stream_state[entry + 1 + word] = stream_records[record + word];
                }
            }
            active_count += __popc(heads);
        }
        // All participating lanes must consume the old count before the leader publishes it.
        __syncwarp(mask);
        if (part != 0) {
            return;
        }
        if (active_count != original_count) {
            stream_state[meta + 3] = active_count;
        }
#ifdef DAYS_MERGE_AUDIT
        RECORD_MERGE(params, stream_state, target, MA_APPENDED, active_count - original_count);
        merge_audit(
            target,
            params,
            fel_meta,
            fel_records,
            stream_state,
            stream_records
#if DAYS_ROUND_MODULE == 2
            ,
            partition,
            remote_meta,
            owned_index
#endif
        );
#endif
        return;
    }
    // The heap cursor walk still has one owner per receiver.
    if (part != 0) {
        return;
    }
    ulong inbound_base = ulong(target) * INBOUND_META_WORDS;
    ulong edge_start = inbound_meta[inbound_base];
    ulong edge_count = inbound_meta[inbound_base + 1];
    for (ulong edge = edge_start; edge < edge_start + edge_count; ++edge) {
        merge_cursors[edge] = 0;
    }

    ulong *error = lp_state + ulong(target) * LP_STATE_WORDS;
    while (true) {
        ulong best_edge = NONE;
        ulong best_slot = 0;
        for (ulong edge = edge_start; edge < edge_start + edge_count; ++edge) {
            ulong producer = inbound_producers[edge];
            ulong producer_base = producer * META_WORDS;
            ulong count = remote_meta[producer_base + 3];
            ulong cursor = merge_cursors[edge];
            while (cursor < count) {
                ulong slot = remote_meta[producer_base + 2] + cursor;
                if (outbox[slot * EVENT_WORDS + E_TARGET] == target) {
                    break;
                }
                cursor += 1;
            }
            merge_cursors[edge] = cursor;
            if (cursor == count) {
                continue;
            }
            ulong slot = remote_meta[producer_base + 2] + cursor;
            if (
                best_edge == NONE ||
                stored_key_less(outbox, slot, best_slot)
            ) {
                best_edge = edge;
                best_slot = slot;
            }
        }
        if (best_edge == NONE) {
            break;
        }
        ulong event[EVENT_WORDS];
        copy_device_to_thread(outbox, best_slot, event);
        if (before_horizon(event[E_TIME], control)) {
            set_semantic_error(error, 28, target);
            return;
        }
        if (!heap_push(
            target,
            event,
            error,
            params,
            fel_meta,
            fel_records,
            tcp_state
        )) {
            return;
        }
        merge_cursors[best_edge] += 1;
    }
