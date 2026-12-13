#include <metal_stdlib>
using namespace metal;

// Standalone Summary finalize for coarse Metal window sampling. Reuses all
// other ordinary pipelines unchanged, adding only round-boundary frontier
// capture and inter-LP message totals into four trailing control words.
constant uint LP_STATE_WORDS = 7, CHANNEL_BATCH_WORDS = 4;
constant ulong CONTROL_SWEEP_BLOCKS = 128, ROUND_SCRATCH_PARTIAL_WORDS = 8;
constant ulong NONE = 0xfffffffffffffffful;
constant uint C_ERROR = 0, C_DONE = 4, C_ROUNDS = 9, C_OUTBOX = 11, C_FRONTIER = 16,
              C_CONTINUATION = 17, C_VIZ_TARGET = 22, C_VIZ_FRONTIER = 23,
              C_VIZ_MESSAGES_LO = 24, C_VIZ_MESSAGES_HI = 25;
constant uint P_NODE_COUNT = 0, P_STREAMS_ENABLED = 14, P_CHANNEL_COUNT = 16,
              P_CHANNEL_BATCH_OFFSET = 24, P_ROUND_SCRATCH_OFFSET = 31;

kernel void days_round_finalize(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *lp_state [[buffer(18)]],
    const device ulong *stream_state [[buffer(25)]],
    uint lane [[thread_index_in_threadgroup]]
) {
    threadgroup ulong values[1024];
    if (control[C_ERROR] != 0 || control[C_DONE] != 0 || control[C_CONTINUATION] != 2) {
        return;
    }
    ulong messages = 0;
    if (params[P_STREAMS_ENABLED] != 0) {
        ulong base = params[P_CHANNEL_BATCH_OFFSET], sum = 0;
        for (ulong c = lane; c < params[P_CHANNEL_COUNT]; c += 1024) {
            sum += stream_state[base + c * CHANNEL_BATCH_WORDS];
        }
        values[lane] = sum;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint s = 512; s != 0; s >>= 1) {
            if (lane < s) values[lane] += values[lane + s];
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
        messages = values[0];
    } else {
        ulong first_error = NONE;
        ulong partials = params[P_ROUND_SCRATCH_OFFSET] + params[P_NODE_COUNT] * 2;
        for (ulong block = lane; block < CONTROL_SWEEP_BLOCKS; block += 1024) {
            first_error = min(first_error, stream_state[partials + block * ROUND_SCRATCH_PARTIAL_WORDS]);
        }
        values[lane] = first_error;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint s = 512; s != 0; s >>= 1) {
            if (lane < s) values[lane] = min(values[lane], values[lane + s]);
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
        if (values[0] != NONE) {
            if (lane == 0) {
                ulong st = values[0] * LP_STATE_WORDS;
                control[0] = lp_state[st + 2];
                control[1] = lp_state[st + 3];
                control[2] = lp_state[st + 4];
                control[3] = lp_state[st + 5];
                control[19] = lp_state[st + 6];
            }
            return;
        }
        messages = control[C_OUTBOX];
    }
    if (lane == 0) {
        if (control[C_ROUNDS] == control[C_VIZ_TARGET]) {
            control[C_VIZ_FRONTIER] = control[C_FRONTIER];
        }
        ulong prev = control[C_VIZ_MESSAGES_LO];
        ulong next = prev + messages;
        control[C_VIZ_MESSAGES_LO] = next;
        if (next < prev) control[C_VIZ_MESSAGES_HI] += 1;
        control[C_CONTINUATION] = 0;
        control[C_ROUNDS] += 1;
    }
}
