//! Minimal release consumer for the split build regression check.
#![allow(unexpected_cfgs)]
mod ordinary {
    #[cfg(days_viz_split)]
    use {ordinary_days as days, ordinary_executor as days_executor};

    pub fn run() {
        let image = days::scenario::compile_config("configs/leanguard/tcp_reno.toml").unwrap();
        let cpu = days_executor::run_cpu(&image, Some(1), Default::default()).unwrap();
        assert_eq!(
            cpu.result,
            days_executor::run_scalar(&image, Some(1)).unwrap()
        );
        #[cfg(days_viz_split)]
        assert_eq!(
            std::any::TypeId::of::<days_executor::SimulationImage>(),
            std::any::TypeId::of::<ordinary_executor::SimulationImage>()
        );
        println!("viz-graph=ordinary");
    }
}

#[cfg(days_viz_split)]
fn observed() {
    use days_executor::viz::{Record, VizObserver, run_cpu};
    assert_ne!(
        std::any::TypeId::of::<days_executor::SimulationImage>(),
        std::any::TypeId::of::<ordinary_executor::SimulationImage>()
    );
    let image = days::scenario::compile_config("configs/leanguard/tcp_reno.toml").unwrap();
    let (tap, mut rx) = VizObserver::channel(vec![], 1);
    // The build test grants this small fixture a separate 1 MiB for the feed.
    let mut tap = tap.with_host_headroom(1 << 20);
    let cpu = run_cpu(&image, Some(1), Default::default(), Some(&mut tap)).unwrap();
    assert_eq!(
        cpu.result,
        days_executor::run_scalar(&image, Some(1)).unwrap()
    );
    tap.confirm(&cpu.result);
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    loop {
        match rx.try_recv() {
            Some(Record::Round(_)) => {}
            Some(Record::End { rounds, .. }) if *rounds == cpu.totals.rounds => break,
            other => panic!("unexpected record {other:?}"),
        }
    }
    assert!(rx.try_recv().is_none() && rx.is_closed());
    println!("viz-graph=observed");
}

fn main() {
    #[cfg(days_viz_split)]
    if std::env::args().nth(2).as_deref() == Some("Detail") {
        return observed();
    }
    ordinary::run();
}
