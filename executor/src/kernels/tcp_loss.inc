    // Bound both loss signals by the window without duplicate-ACK inflation.
    ulong mss = control[CTL_MSS];
    bool cubic = control[CTL_KIND] != 0;
    ulong bytes = cubic ? mul_div_u64(window, mss, CUBIC_SCALE) : window;
    flight = min(flight, bytes);
    if (cubic) {
        ulong scaled = min(mul_div_u64(flight, CUBIC_SCALE, mss), CUBIC_MAX_WINDOW);
        // The cap keeps scaled * 7 within 64 bits, avoiding a wide divide on the ACK path.
        control[CTL_SSTHRESH] = max(scaled * 7 / 10, 2 * CUBIC_SCALE);
        control[CTL_W_LAST_MAX] = window;
        control[CTL_EPOCH] = NONE;
        control[CTL_K] = 0;
        control[CTL_KIND] = 1;
    } else {
        control[CTL_SSTHRESH] = max(flight / 2, saturating_mul_u64(mss, 2));
    }
