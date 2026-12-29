#ifdef __CUDACC__
#define DRR_INLINE __device__ __forceinline__
#else
#define DRR_INLINE inline
#endif

// Step zero is the first arrival after the cursor. Scan the cursor itself last.
DRR_INLINE ulong drr_visit_class(ulong current, ulong step, ulong count) {
    ulong ahead = count - current - 1;
    return step < ahead ? current + 1 + step : step - ahead;
}

// Saved credit can pay at the first arrival. Count visits, not pointer moves,
// so even a packet needing the maximum number of quanta fits one word.
DRR_INLINE ulong drr_visits(ulong size, ulong credit, ulong quantum) {
    return size <= credit ? 1 : (size - credit - 1) / quantum + 1;
}

#undef DRR_INLINE
