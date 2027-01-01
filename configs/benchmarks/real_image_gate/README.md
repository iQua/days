# Real-image GPU gate corpus

These fixtures extend the frozen baseline progression without changing it. The flow count follows
the existing `f = k^3 / 8` sequence exactly: k4/f8, k8/f64, k16/f512, k32/f4096, and
k64/f32768.

The `fattree_k64_f32768_st.toml` fixture uses open-loop constant packet generation,
FIFO service, TailDrop, fixed packet size, and fixed link rate. `threading = "single"` controls
only the legacy runner. The serial and the multicore engine run the same lowered image.
