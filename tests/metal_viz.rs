#![cfg(all(feature = "viz", feature = "metal", target_vendor = "apple"))]

use days_executor::viz::{self, Record, Sample, VizObserver};
use days_executor::{MetalConfig, run_metal, run_scalar};

#[test]
fn pulse_matches_the_scalar_full_witnesses_on_both_exchange_paths() {
    let image = days::scenario::compile_config("viz/recorder/pulse.toml").unwrap();
    let cut = Some(2500);
    let expected = run_scalar(&image, cut).unwrap();
    for streams_enabled in [true, false] {
        let config = MetalConfig {
            streams_enabled,
            max_transitions_per_lp_per_round: 1,
            ..Default::default()
        };
        let off = run_metal(&image, cut, config).unwrap();
        let (tap, mut rx) = VizObserver::channel(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20);
        let on = viz::run_metal(&image, cut, config, Some(&mut tap)).unwrap();
        assert_eq!(on.result, expected);
        assert_eq!(on.result, off.result);
        assert_eq!(on.encoded_attempts, off.encoded_attempts);
        assert_eq!(on.wave_boundary_syncs, off.wave_boundary_syncs);
        tap.confirm(&on.result);
        assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
        // Link 3 marks both packets and controls link 0. Link 4's mark
        // counts again even though its packet has already reached CE.
        for (f, events, messages, a, b, c) in [
            (0, 3, 1, 114, 0, 0),
            (1000, 4, 4, 114, 64, 0),
            (1164, 2, 0, 114, 114, 0),
            (2000, 6, 6, 0, 114, 14),
            (2164, 4, 0, 0, 114, 114),
        ] {
            let Some(Record::Round(row)) = rx.try_recv() else {
                panic!("missing pulse round at {f}");
            };
            assert_eq!((row.f, row.h), (f, u128::from(f) + 114));
            assert_eq!((row.events, row.messages), (events, messages));
            let mark = u32::from(f == 1000 || f == 2000);
            let second = u32::from(f == 2000);
            let mut rows = [Sample::default(); 6];
            rows[0].busy = a;
            rows[0].wait = if f == 0 { 1000 } else { 0 };
            rows[0].xoff = mark;
            rows[0].xon = mark;
            rows[3].busy = b;
            rows[3].marks = mark;
            rows[3].xoff = second;
            rows[3].xon = second;
            rows[4].busy = c;
            rows[4].marks = second;
            assert_eq!(row.rows, rows);
        }
        assert!(matches!(
            rx.try_recv(),
            Some(Record::End {
                rounds: 5,
                digest: 0x623272bdb5dd355f,
                ..
            })
        ));
        assert!(rx.try_recv().is_none() && rx.is_closed());
    }
}
