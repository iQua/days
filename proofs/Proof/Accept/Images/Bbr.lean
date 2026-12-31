import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/Bbr.toml`. -/

namespace DispatchProof.Accept.Bbr

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

def nodes : List image.NodeDescriptor := [
  { id := #0, kind := .Host , state_slot := #0 },
  { id := #1, kind := .Host , state_slot := #1 },
  { id := #2, kind := .Host , state_slot := #2 },
  { id := #3, kind := .Switch , state_slot := #0 },
  { id := #4, kind := .Switch , state_slot := #1 },
  { id := #5, kind := .Switch , state_slot := #2 },
  { id := #6, kind := .Switch , state_slot := #3 },
  { id := #7, kind := .Switch , state_slot := #4 },
  { id := #8, kind := .Switch , state_slot := #5 },
  { id := #9, kind := .Switch , state_slot := #6 },
  { id := #10, kind := .Switch , state_slot := #7 },
  { id := #11, kind := .Switch , state_slot := #8 }]

def hosts : List image.HostState := [
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #6911410466542349362, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #1000, packet_size_bytes := #1000, termination := .Bytes (#1000) }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #1 }, rng_state := #13856497757755935868, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #4000, mss_bytes := #1000, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #1000, cwnd_bytes := #10000, ssthresh_bytes := #65535, phase := .CongestionAvoidance , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }], stages := list![], tcp_receivers := .WithSack ({ rows := list![], senders := list![(#1, freshSender)], receivers := list![], live := list![], bbr := some { senders := list![(#1, { seed := #17, key := #1254336023250597623, initial_rtt_ns := #none, token := #13, armed_ns := #0, state := { delivered := #0, delivered_time := #0, first_send_time := #0, lost := #0, inflight := #0, app_limited := #0, cwnd_limited := #0, lifetime_min_rtt := #18446744073709551615, next_send := #0, pacing_rate := #27700000, send_quantum := #27700, waiting := #0, examined := #0, round_count := #0, next_round_delivered := #0, drain_start_round := #0, max_bw := #0, bw_previous := #0, bw_current := #0, bw_shortterm := #18446744073709551615, bw := #0, min_rtt := #18446744073709551615, min_rtt_stamp := #0, inflight_longterm := #18446744073709551615, inflight_shortterm := #18446744073709551615, bw_latest := #0, inflight_latest := #0, loss_round_delivered := #0, loss_events_in_round := #0, extra_acked_start := #0, extra_acked_delivered := #0, extra_acked := #0, extra_acked_filter := list![#0, #0, #0, #0, #0, #0, #0, #0, #0, #0], full_bw := #0, bw_probe_up_acked := #0, probe_up_acked_per_inc := #18446744073709551615, rounds_since_probe_up := #0, bw_probe_wait := #0, cycle_stamp := #0, picks := #0, prior_cwnd := #0, probe_rtt_done_stamp := #0, probe_rtt_cwnd := #18446744073709551615, full_bw_count := #0, bw_probe_up_rounds := #0, phase := .Startup , round_start := false, idle_restart := false, loss_round_start := false, is_loss_in_round := false, full_bw_reached := false, full_bw_now := false, is_bw_probe_stopping := false, check_probe_loss := false, prev_probe_too_high := false, prev_probe_precautionary := false, min_rtt_expired := false, probe_rtt_timed := false, probe_rtt_round_done := false }, first := #0, «end» := #0, packets := freshPackets })] } }), roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #2, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #2, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := .WithSack ({ rows := list![{ flow := #1, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }], senders := list![], receivers := list![(#1, freshReceiver)], live := list![], bbr := #none }), roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#10), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#11), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #2, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #4, #11, #7], reverse_route := list![#2, #8, #9, #3] },
  { id := #1, source := #1, target := #2, priority := #0, feedback_priority := #0, dctcp := false, route := list![#1, #6, #11, #7], reverse_route := list![#2, #8, #10, #5] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #1000, ecn_marked := false, kind := .Data  },
  { id := #1, flow := #1, size_bytes := #1000, ecn_marked := false, kind := .TcpData ({ sequence := #0, sent_time_ns := #0, retransmission := false }) },
  { id := #13, flow := #1, size_bytes := #0, ecn_marked := false, kind := .TcpPacingTimer  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #3, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #1, source := #1, target := #5, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #2, source := #2, target := #7, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #3, source := #3, target := #0, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #4, source := #4, target := #9, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #5, source := #5, target := #1, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #6, source := #6, target := #10, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #7, source := #7, target := #2, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #8, source := #8, target := #11, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #9, source := #9, target := #4, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #10, source := #10, target := #6, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #11, source := #11, target := #8, rate_bps := #8000000000, propagation_ns := #100 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #4, link := #0, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #1, target := #6, link := #1, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #2, target := #8, link := #2, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #4, target := #11, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #5, target := #1, link := #5, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #6, target := #11, link := #6, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #7, target := #2, link := #7, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #8, target := #10, link := #8, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #10, target := #5, link := #10, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #11, target := #7, link := #11, event_kind := .RemoteArrival , min_delay_ns := #101 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #0, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacketArrival , payload := #0 },
  { key := { time_ns := #0, phase := #0, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacketArrival , payload := #1 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #200000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #17, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Bbr
