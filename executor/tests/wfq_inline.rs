//! Keep the WFQ arithmetic and queue scans in the per-packet step.
#[test]
fn wfq_hot_steps_stay_inline() {
    let source = include_str!("../src/scalar/wfq.rs");
    for name in [
        "frontier", "advance", "rank", "enqueue", "complete", "snapshot", "record",
    ] {
        let sig = "#[inline(always)]\n";
        let pinned = source.split(sig).skip(1).any(|s| {
            s.lines()
                .next()
                .is_some_and(|s| s.contains(&format!("fn {name}<")))
        });
        assert!(pinned, "WFQ {name} must stay #[inline(always)]");
    }
}
