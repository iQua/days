    uint target = blockIdx.x * blockDim.x + threadIdx.x;
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2 ||
        target >= OWNED_LP_COUNT
    ) {
        return;
    }
#if DAYS_ROUND_MODULE == 2
    ulong owned_index = target;
    target = uint(OWNED_LP(target));
#endif
#if DAYS_HPCC
    if (!hpcc_exchange_merge_node(
            ulong(target), lp_state + ulong(target) * LP_STATE_WORDS, params, inbound_meta,
            inbound_producers, tcp_state)) {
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
        RECORD_MERGE(params, stream_state, target, MA_INVOCATIONS, 1);
        if (
            active_count > 1 &&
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
        // Read up to 32 bytes of adjacent IDs and their independent counts before publishing.
        constexpr uint GROUP = 32 / sizeof(ulong);
        for (ulong first = declared; first < end; first += GROUP) {
            ulong ids[GROUP], writes[GROUP];
            uint ready = 0;
#pragma unroll
            for (uint i = 0; i < GROUP; ++i) {
                ulong stream = first + i < end ? stream_state[first + i] : NONE;
                ids[i] = stream;
                writes[i] = stream < params[P_SERVICE_STREAM_BASE]
                    ? stream_state[params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS]
                    : 0;
                ready |= uint(writes[i] != 0) << i;
#ifdef DAYS_MERGE_AUDIT
                RECORD_MERGE(params, stream_state, target, MA_STREAMS_READ, stream != NONE);
                if (stream < params[P_SERVICE_STREAM_BASE]) {
                    visibility_audit(target, stream, params, stream_state, stream_records);
                }
#endif
            }
            while (ready != 0) {
                uint selected = __ffs(ready) - 1;
                ready &= ready - 1;
                // Fixed indices keep both arrays in registers.
                ulong stream = 0, written = 0;
#pragma unroll
                for (uint i = 0; i < GROUP; ++i) {
                    if (i == selected) {
                        stream = ids[i];
                        written = writes[i];
                    }
                }
                ulong stream_base = stream * META_WORDS;
                ulong count = stream_state[stream_base + 3];
                stream_state[stream_base + 3] = count + written;
                if constexpr (TRACK_CHANNEL_HIGH_WATER) {
                    record_channel_high_water(
                        params[P_CHANNEL_HIGH_WATER_OFFSET], stream_state, stream, count + written
                    );
                }
                if (count == 0) {
                    ulong entry = active + active_count * ACTIVE_STREAM_ENTRY_WORDS;
                    active_count += 1;
                    RECORD_MERGE(params, stream_state, target, MA_APPENDED, 1);
                    stream_state[entry] = stream;
                    ulong capacity = stream_state[stream_base + 1];
                    ulong physical = stream_state[stream_base + 2] % max(capacity, 1ul);
                    ulong record = stream_record_offset(
                        stream,
                        physical,
                        params,
                        stream_state
                    );
                    for (uint word = 0; word < 4; ++word) {
                        stream_state[entry + 1 + word] = stream_records[record + word];
                    }
                }
            }
        }
        stream_state[meta + 3] = active_count;
#ifdef DAYS_MERGE_AUDIT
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
