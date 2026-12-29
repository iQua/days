// The clock's last value is beyond every admitted stop. Check the entire
// interval before scaling, including the space already used by now.
#ifdef __CUDACC__
__device__
#endif
inline ulong selective_deadline(ulong now, ulong base, ulong retries) {
    if (retries >= 64 || base > ((NONE - now) >> retries)) {
        return NONE;
    }
    return now + (base << retries);
}
