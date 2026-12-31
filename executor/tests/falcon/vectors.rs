//! Numbers from the unit tests of Isekai, the simulator that the authors of Falcon published, for
//! rules that it shares with the specification. Commit `ab3a0282`, `isekai/host/falcon/`.

use days_executor::SwiftAckHeader;
use days_executor::falcon::{
    FalconReply, FalconReplyKind, FalconSender, due_ns, new_sender, on_frame, on_reply, on_timer,
    reply_word,
};
use days_executor::falcon_cc::on_repeat;
use days_executor::falcon_window::{FalconPlace, place};
use days_executor::swift::{
    SwiftScaleTable, build_scale_table, pack_ack_meta, stamp_feedback_departure,
};

use crate::both::{config_of, control_of};
use crate::examples::cfg;
use crate::reference::{Config, Recovery};

fn new(c: Config) -> (FalconSender, SwiftScaleTable) {
    let control = control_of(&c);
    let table = build_scale_table(
        control.min_cwnd_q16,
        control.max_cwnd_packets << 16,
        control.flow_scale_ns,
    );
    (new_sender(control, config_of(&c)), table)
}

/// The packets below the base and those of the bitmap have arrived. It leaves the receiver at once.
fn extended_ack(base: u64, bits: u64, t1_ns: u64) -> FalconReply {
    let header = SwiftAckHeader {
        acknowledgment: reply_word(base, 0),
        t1_ns,
        meta: pack_ack_meta(t1_ns, 0, false),
    };
    FalconReply {
        kind: FalconReplyKind::ExtendedAck,
        header: stamp_feedback_departure(header, t1_ns).unwrap(),
        bitmap: [bits, 0],
    }
}

/// `gen3/rack_retransmission_policy_test.cc`, `RackCalculationTest`, its first ACK: it comes at
/// 10 us, its packet left at 9 us, the smoothed RTT is 8 us and the factor 1/4. The timer of RACK
/// is 10 - 9 + 8 / 4 = 3 us.
#[test]
fn the_timer_of_rack() {
    let (mut sender, table) = new(Config {
        recovery: Recovery::RackTlp,
        ema: 32_768,
        ..cfg()
    });
    on_frame(&mut sender, 8000).unwrap();
    on_frame(&mut sender, 9000).unwrap();
    // The specification takes the average with this sample: (15 + 1) / 2 = 8 us.
    sender.control.has_sample = true;
    sender.control.smoothed_rtt_ns = 15_000;
    let reply = extended_ack(0, 0b10, 9000);
    on_reply(&mut sender, &table, &reply, 10_000, false).unwrap();
    assert_eq!(sender.control.smoothed_rtt_ns, 8000);
    assert_eq!((sender.rack_xmit_ns, sender.rack_rto_ns), (9000, 3000));
}

/// `gen3/tlp_retransmission_policy_test.cc`, the first test: ten packets leave 1 us apart, at 20 us
/// an extended ACK reports the first four, and the probe waits 50 us. At 70 us packet 4 leaves
/// again, and no other.
#[test]
fn the_probe_is_the_first_missing_packet() {
    let (mut sender, table) = new(Config {
        recovery: Recovery::RackTlp,
        first_fcwnd: 64 << 16,
        first_ncwnd: 64 << 16,
        rack_factor: 1,
        tlp_factor: 1,
        min_tlp: 50_000,
        min_rto: 1_000_000,
        ..cfg()
    });
    for psn in 0..10 {
        on_frame(&mut sender, 1000 * psn).unwrap();
    }
    let reply = extended_ack(4, 0, 3000);
    on_reply(&mut sender, &table, &reply, 20_000, false).unwrap();
    assert_eq!(due_ns(&sender), Some(70_000));
    on_timer(&mut sender, 69_999);
    assert_eq!(place(&sender.window, 4), FalconPlace::InFlight(4000));
    on_timer(&mut sender, 70_000);
    let frame = on_frame(&mut sender, 70_000).unwrap();
    assert_eq!((frame.header.psn, frame.repeated), (4, true));
    for psn in 5..10 {
        assert_eq!(
            place(&sender.window, psn),
            FalconPlace::InFlight(1000 * psn)
        );
    }
}

/// `rue/algorithm/swift_test.cc`, `ProcessRetransmitFirst` and `ProcessRetransmitSecond`: a window
/// of 2.75 packets, the last cut 2000 ns ago and an RTT of 1200 ns. The first repetition of a packet
/// cuts by the largest cut, here one half. The second one does not cut.
#[test]
fn only_the_first_repetition_cuts() {
    for (count, window_q16, marker_ns) in [(1, 90_112, 103_000), (2, 180_224, 101_000)] {
        let mut control = control_of(&cfg());
        control.fcwnd_q16 = 180_224;
        control.fabric_marker_ns = 101_000;
        control.has_sample = true;
        control.smoothed_rtt_ns = 1200;
        on_repeat(&mut control, count, 103_000);
        assert_eq!(control.fcwnd_q16, window_q16);
        assert_eq!(control.fabric_marker_ns, marker_ns);
    }
}
