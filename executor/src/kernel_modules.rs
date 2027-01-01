//! The builds of the device kernels: which mechanisms each one contains, and its name.
//!
//! `build.rs` and the tests of the kernel sources include this file, so it uses nothing else of the
//! crate. A new mechanism adds its flag and macro to [`MODULE_MACROS`] and its builds to
//! [`KERNEL_MODULES`]. Both backends choose by [`kernel_module`].

/// The image contains hop-by-hop credit state or a resident `CreditReturn` frame.
/// Credit and PFC select separate builds and share the `P_PFC_OFFSET` slot.
pub(crate) const MECHANISM_CREDIT: u64 = 64;
/// The image contains selective-recovery RoCE queue pairs (R25). Selects the selective device
/// module so Go-Back-N and non-selective builds compile zero selective instructions or registers.
pub(crate) const MECHANISM_ROCE_SELECTIVE: u64 = 256;
/// The image uses per-packet spraying (R26). Selects the specialized spray device module so
/// non-spray builds compile zero spray instructions, registers, or branches (decision 1097).
pub(crate) const MECHANISM_SPRAY: u64 = 512;
/// The image contains a Swift delay-based RoCE generator, receiver, packet or timer token (R28).
/// Swift compiles into dedicated Metal/CUDA builds so the other modules stay unchanged.
pub(crate) const MECHANISM_SWIFT: u64 = 1024;
/// The image contains an HPCC queue pair, INT switch state, or HPCC packets.
pub(crate) const MECHANISM_HPCC: u64 = 2048;

/// A switch can shorten selective data and put it in the high FIFO.
pub(crate) const MECHANISM_TRIM: u64 = 4096;
/// Sender-based congestion control on a selective RoCE pair.
pub(crate) const MECHANISM_NSCC: u64 = 8192;
/// Swift data and its feedback carry a Protective Load Balancing label.
pub(crate) const MECHANISM_PLB: u64 = 16384;
/// A TCP flow has selective acknowledgments.
pub(crate) const MECHANISM_TCP_SACK: u64 = 32768;
/// Departure marking changes service. The ECN bit alone only selects admission.
pub(crate) const MECHANISM_MARK_AT_DEPARTURE: u64 = 65536;
/// The image contains a Falcon sender, receiver, packet or timer token.
pub(crate) const MECHANISM_FALCON: u64 = 131_072;
/// A TCP flow uses BBR version 3. It also has selective acknowledgments.
pub(crate) const MECHANISM_BBR: u64 = 262_144;
/// The switches of the image choose the paths of its packets (R27), so a switch process has several
/// ports.
pub(crate) const MECHANISM_ADAPTIVE: u64 = 524_288;

/// The mechanisms that need a build of their own, with the macro that compiles each of them in.
/// Every other mechanism is in all builds but the plain one.
pub(crate) const MODULE_MACROS: [(u64, &str); 13] = [
    (MECHANISM_CREDIT, "DAYS_CREDIT"),
    (MECHANISM_ROCE_SELECTIVE, "DAYS_SELECTIVE"),
    (MECHANISM_SPRAY, "DAYS_SPRAY"),
    (MECHANISM_SWIFT, "DAYS_SWIFT"),
    (MECHANISM_HPCC, "DAYS_HPCC"),
    (MECHANISM_TRIM, "DAYS_TRIM"),
    (MECHANISM_NSCC, "DAYS_NSCC"),
    (MECHANISM_MARK_AT_DEPARTURE, "DAYS_MARK_AT_DEPARTURE"),
    (MECHANISM_PLB, "DAYS_PLB"),
    (MECHANISM_TCP_SACK, "DAYS_SACK"),
    (MECHANISM_FALCON, "DAYS_FALCON"),
    (MECHANISM_BBR, "DAYS_BBR"),
    (MECHANISM_ADAPTIVE, "DAYS_ADAPTIVE"),
];

/// Spray builds before module 16 also compile selective recovery.
const SPRAY: u64 = MECHANISM_SPRAY | MECHANISM_ROCE_SELECTIVE;

/// The mechanisms and the file name of each build. The index is the `DAYS_ROUND_MODULE` of the CUDA
/// module. The first three contain no mechanism of [`MODULE_MACROS`]: the plain module, the one with
/// the other mechanisms, and the one with the partition kernels, which only a partitioned run loads.
///
/// Admission refuses an image that combines HPCC with selective recovery, spraying or Swift, or
/// Swift with spraying unless Swift has PLB. Modules 14 and 15 also serve departure marking.
pub(crate) const KERNEL_MODULES: [(u64, &str); 21] = [
    (0, "days_cuda_kernels"),
    (0, "days_cuda_kernels_mechanisms"),
    (0, "days_cuda_kernels_partitioned"),
    (MECHANISM_CREDIT, "days_cuda_kernels_credit"),
    (MECHANISM_ROCE_SELECTIVE, "days_cuda_kernels_selective"),
    (
        MECHANISM_ROCE_SELECTIVE | MECHANISM_CREDIT,
        "days_cuda_kernels_selective_credit",
    ),
    (SPRAY, "days_cuda_kernels_spray"),
    (SPRAY | MECHANISM_CREDIT, "days_cuda_kernels_spray_credit"),
    (MECHANISM_SWIFT, "days_cuda_kernels_swift"),
    (
        MECHANISM_SWIFT | MECHANISM_CREDIT,
        "days_cuda_kernels_swift_credit",
    ),
    (
        MECHANISM_SWIFT | MECHANISM_ROCE_SELECTIVE,
        "days_cuda_kernels_swift_selective",
    ),
    (
        MECHANISM_SWIFT | MECHANISM_ROCE_SELECTIVE | MECHANISM_CREDIT,
        "days_cuda_kernels_swift_selective_credit",
    ),
    (MECHANISM_HPCC, "days_cuda_kernels_hpcc"),
    (
        MECHANISM_HPCC | MECHANISM_CREDIT,
        "days_cuda_kernels_hpcc_credit",
    ),
    (
        SPRAY | MECHANISM_TRIM | MECHANISM_MARK_AT_DEPARTURE | MECHANISM_SWIFT | MECHANISM_NSCC,
        "days_cuda_kernels_trim",
    ),
    (
        SPRAY | MECHANISM_SWIFT | MECHANISM_MARK_AT_DEPARTURE | MECHANISM_PLB,
        "days_cuda_kernels_plb",
    ),
    (
        MECHANISM_SPRAY | MECHANISM_TCP_SACK,
        "days_cuda_kernels_sack",
    ),
    (
        MECHANISM_SPRAY | MECHANISM_SWIFT | MECHANISM_PLB | MECHANISM_FALCON,
        "days_cuda_kernels_falcon",
    ),
    (
        MECHANISM_SPRAY | MECHANISM_TCP_SACK | MECHANISM_BBR,
        "days_cuda_kernels_bbr",
    ),
    (
        SPRAY | MECHANISM_TRIM | MECHANISM_MARK_AT_DEPARTURE | MECHANISM_NSCC | MECHANISM_ADAPTIVE,
        "days_cuda_kernels_adaptive",
    ),
    (
        MECHANISM_SPRAY | MECHANISM_TCP_SACK | MECHANISM_ADAPTIVE,
        "days_cuda_kernels_adaptive_sack",
    ),
];

/// The module of the partitioned engine in [`KERNEL_MODULES`].
pub(crate) const PARTITIONED_MODULE: usize = 2;

/// The macros of the mechanisms in `flags`.
pub(crate) fn module_macros(flags: u64) -> impl Iterator<Item = &'static str> {
    MODULE_MACROS
        .into_iter()
        .filter(move |(flag, _)| flags & flag != 0)
        .map(|(_, name)| name)
}

/// The mechanisms build for an image with the mechanism flags `flags`, or `None` if no build holds
/// them together. The plain build is module 0, whatever the flags.
pub(crate) fn kernel_module(flags: u64) -> Option<usize> {
    let mut wanted = MODULE_MACROS
        .iter()
        .fold(0, |wanted, (flag, _)| wanted | flags & flag);
    if wanted & MECHANISM_ADAPTIVE != 0 {
        let module = if wanted & MECHANISM_TCP_SACK != 0 {
            20
        } else {
            19
        };
        return (wanted | KERNEL_MODULES[module].0 == KERNEL_MODULES[module].0).then_some(module);
    }
    if wanted & MECHANISM_BBR != 0 {
        return (wanted | KERNEL_MODULES[16].0 == KERNEL_MODULES[18].0).then_some(18);
    }
    if wanted & MECHANISM_TCP_SACK != 0 {
        return (wanted | MECHANISM_SPRAY == KERNEL_MODULES[16].0).then_some(16);
    }
    if wanted & MECHANISM_FALCON != 0 {
        return (wanted | KERNEL_MODULES[17].0 == KERNEL_MODULES[17].0).then_some(17);
    }
    if wanted & MECHANISM_PLB != 0 {
        if wanted & MECHANISM_MARK_AT_DEPARTURE != 0 && wanted & MECHANISM_ROCE_SELECTIVE == 0 {
            return None;
        }
        wanted |= MECHANISM_MARK_AT_DEPARTURE;
    } else if wanted & (MECHANISM_TRIM | MECHANISM_MARK_AT_DEPARTURE | MECHANISM_NSCC) != 0 {
        if wanted & MECHANISM_ROCE_SELECTIVE == 0
            || (wanted & MECHANISM_SWIFT != 0
                && wanted & (MECHANISM_TRIM | MECHANISM_SPRAY | MECHANISM_NSCC) != 0)
        {
            return None;
        }
        wanted |= KERNEL_MODULES[14].0;
    }
    if wanted & MECHANISM_SPRAY != 0 {
        wanted |= MECHANISM_ROCE_SELECTIVE;
    }
    (1..KERNEL_MODULES.len()).find(|&module| KERNEL_MODULES[module].0 == wanted)
}
