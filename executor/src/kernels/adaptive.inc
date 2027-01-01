// DRILL(2, 1). The enclosing kernel provides uint, ulong and spray_hash2.
// CUDA defines ADAPTIVE_FN as __device__ __forceinline__.
#if DAYS_ADAPTIVE
#ifndef ADAPTIVE_FN
#define ADAPTIVE_FN inline
#endif

#define ADAPTIVE_INVALID 0u
#define ADAPTIVE_HOST 1u
#define ADAPTIVE_SWITCH 2u
#define ADAPTIVE_COMPARE 3u

struct AdaptiveHops {
    uint first;
    uint count;
};

struct AdaptiveRoute {
    uint kind;
    ulong first;
    uint second;
};

struct AdaptiveChoice {
    uint port;
    ulong decisions;
    bool valid;
};

// The same ascending ranges as adaptive::next_hops. Fabric kind 0 is FatTree.
ADAPTIVE_FN AdaptiveHops adaptive_next_hops(
    ulong kind, uint leaves, uint width, uint sw, uint leaf
) {
    ulong nodes = kind == 0ul
        ? 2ul * leaves + (ulong)width * width
        : (ulong)leaves + width;
    if (leaf >= leaves || sw == leaf || width == 0u || nodes > 0x100000000ul || sw >= nodes) {
        return {0u, 0u};
    }
    if (kind != 0ul) {
        if (sw < leaves) {
            return {leaves, width};
        }
        return {leaf, 1u};
    }
    if (sw < leaves) {
        return {leaves + sw / width * width, width};
    }
    if (sw < 2u * leaves) {
        uint row = sw - leaves;
        if (row / width == leaf / width) {
            return {leaf, 1u};
        }
        return {2u * leaves + row % width * width, width};
    }
    return {leaves + leaf / width * width + (sw - 2u * leaves) / width, 1u};
}

// The target is the sender for feedback. Never advance the state on a direct hop.
ADAPTIVE_FN AdaptiveRoute adaptive_route(
    ulong kind, uint leaves, uint width, ulong seed, uint sw, ulong decisions,
    ulong host, uint leaf
) {
    if (sw == leaf) {
        return {ADAPTIVE_HOST, host, 0u};
    }
    AdaptiveHops h = adaptive_next_hops(kind, leaves, width, sw, leaf);
    if (h.count == 1u) {
        return {ADAPTIVE_SWITCH, h.first, 0u};
    }
    if (h.count == 0u || decisions == ~0ul) {
        return {ADAPTIVE_INVALID, 0ul, 0u};
    }
    uint i = (uint)(spray_hash2(seed, 0x4452494c4c5f5331ul, sw, decisions) % h.count);
    uint j = (uint)(spray_hash2(seed, 0x4452494c4c5f5332ul, sw, decisions) % (h.count - 1u));
    return {ADAPTIVE_COMPARE, h.first + i, h.first + (j < i ? j : j + 1u)};
}

// Only after ADAPTIVE_COMPARE. The winner is also the new memory, even on a drop.
ADAPTIVE_FN AdaptiveChoice adaptive_choose(
    ulong decisions, bool has_memory, uint remembered, uint first, uint second,
    ulong first_bytes, ulong second_bytes, ulong memory_bytes
) {
    if (decisions == ~0ul) {
        return {0u, decisions, false};
    }
    bool take_second = second_bytes < first_bytes;
    uint best = take_second ? second : first;
    ulong bytes = take_second ? second_bytes : first_bytes;
    uint port = has_memory && memory_bytes < bytes ? remembered : best;
    return {port, decisions + 1ul, true};
}
#endif
