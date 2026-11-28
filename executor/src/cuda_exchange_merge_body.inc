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
    // Only a streams plan with a clipped ring selects the tracked entry.
    if (TRACK_CHANNEL_HIGH_WATER || params[P_STREAMS_ENABLED] != 0) {
        // P17 merge (`days-gpu/evidence/P17/merge/design.md`): processing keeps the LP's active
        // list exact for every local push, pop and timer removal; only remote delivery leaves a
        // channel that went from empty to non-empty without an entry. So the merge keeps the
        // maintained list and appends exactly those channels.
        //
        // P18 ring writes: this is also where remote delivery happens. Each inbound channel's
        // producer wrote its `b` records at the ring's tail during processing (`append_remote`)
        // and counted them in the channel's batch word; the publish is `count += b`, the step that
        // makes them visible. A channel with `b != 0` that was empty before it is exactly a
        // channel without an entry. The LP's stream list holds its inbound channels, ascending,
        // then its service stream; `stream_state[meta + 1]` counts every stream the LP owns,
        // generators included.
        //
        // The list's order is not canonical: every reader is order-independent (event keys are
        // unique; `fel_peek` takes a strict minimum, the continuation predicate is universal),
        // and the list is device scratch, never read back. The heap entry is moved back to index
        // 0, where every merge left it before P17, so `active_find(NONE)` costs what it did.
        //
        // No capacity check: the list holds at most one entry per stream the LP owns plus the
        // heap entry, and its region holds `stream_state[meta + 1] + 1` entries.
        ulong meta =
            params[P_LP_STREAM_META_OFFSET] +
            ulong(target) * LP_STREAM_META_WORDS;
        ulong declared = stream_state[meta];
        ulong declared_count = stream_state[meta + 1];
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
        for (ulong index = 0; index < declared_count; ++index) {
            ulong stream = stream_state[declared + index];
            RECORD_MERGE(params, stream_state, target, MA_STREAMS_READ, 1);
            if (stream >= params[P_SERVICE_STREAM_BASE]) {
                break;
            }
#ifdef DAYS_MERGE_AUDIT
            visibility_audit(target, stream, params, stream_state, stream_records);
#endif
            ulong written = stream_state[
                params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS
            ];
            if (written == 0) {
                continue;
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
