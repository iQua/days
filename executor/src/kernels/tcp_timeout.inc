    ulong one = control[CTL_KIND] != 0 ? CUBIC_SCALE : control[CTL_MSS];
    ulong old = control[CTL_SSTHRESH];
    bool fast = control[CTL_PHASE] == TCP_FAST_RECOVERY;
    ulong una = recovery_high - min(flight, recovery_high);
    bool below = una < control[CTL_RECOVERY_HIGH];
    ulong window = fast ? old : control[CTL_CWND];
    ulong prior = control[CTL_W_LAST_MAX];
    controller_reduce(control, flight, window);
    if (fast || below) {
        bool held = control[CTL_PHASE] == TCP_SLOW_START && window == one;
        control[CTL_SSTHRESH] = held ? old : min(old, control[CTL_SSTHRESH]);
        control[CTL_W_LAST_MAX] = held ? prior : control[CTL_W_LAST_MAX];
    }
