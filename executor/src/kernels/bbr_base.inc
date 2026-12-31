// What `bbr.inc` needs beside the types of both kernels.
#ifdef __CUDACC__
#define BBR_FN __device__ __forceinline__
#define BBR_REF(type) type &
#define mulhi __umul64hi
__device__ __forceinline__ ulong spray_hash2(ulong seed, ulong tag, ulong w0, ulong w1);
#else
#define BBR_REF(type) thread type &
inline ulong spray_hash2(ulong seed, ulong tag, ulong w0, ulong w1);
#endif

// (high, low) / divisor for high < divisor. HPCC has a function of this name in its own builds.
#ifdef __CUDACC__
__device__ __forceinline__ void u128_div_u64(
#else
inline void u128_div_u64(
#endif
    ulong low, ulong high, ulong divisor, BBR_REF(ulong) quotient, BBR_REF(ulong) above
) {
    above = 0;
    quotient = 0;
    for (int bit = 63; bit >= 0; --bit) {
        bool carry = (high >> 63) != 0;
        high = high << 1 | (low >> bit & 1);
        quotient <<= 1;
        if (carry || high >= divisor) {
            high -= divisor;
            quotient |= 1;
        }
    }
}
