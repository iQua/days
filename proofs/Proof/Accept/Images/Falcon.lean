import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/Falcon.toml`. -/

namespace DispatchProof.Accept.Falcon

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
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #5176, payload := #0 }, rng_state := #5229277687196034198, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #5176, interval_ns := #1000, packet_size_bytes := #1000, termination := .Bytes (#1000) }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #1 }, rng_state := #360114027767957816, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Falcon ({ mtu_bytes := #1000, total_bytes := #3000, pacing_timer_payload := #1, timer_ns := #none, pacer_armed := true }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := #none, swift_receivers := some { receivers := list![], falcon := some { senders := list![(#1, { control := { mtu_bytes := #1000, total_bytes := #3000, pacing_timer_payload := #1, next_psn := #0, snd_una := #0, rto_ns := #100000, min_rto_ns := #100000, rto_deadline_ns := #0, base_target_ns := #25000, hop_ns := #1000, flow_scale_ns := #0, smoothed_rtt_ns := #0, smoothed_delay_ns := #0, fcwnd_q16 := #65536, ncwnd_q16 := #262144, fabric_marker_ns := #0, nic_marker_ns := #0, inter_packet_gap_ns := #0, last_send_ns := #0, min_cwnd_q16 := #66, max_cwnd_packets := #8, ai_q16 := #65536, beta_q16 := #52429, max_cut_q16 := #32768, ema_q16 := #16384, retransmit_count := #0, forward_hops := #4, rx_target := #16, ncwnd_direction := #0, has_sample := false, has_sent := false, in_retransmit := false, pacer_armed := false }, config := { first_fcwnd_q16 := #65536, first_ncwnd_q16 := #262144, recovery := .Distance , ooo_threshold := #0, rack_factor_q16 := #16384, tlp_factor_q16 := #131072, min_tlp_ns := #50000, tx_window := #4, rx_window := #4, ar_threshold_q16 := #131072, ar_rate := #0, ack_timeout_ns := #8000, max_timeouts := #4294967295, max_early := #4294967295, rx_packets := #64, rx_bytes := #64000, rx_service_bps := #100000000000 }, packets := #3, window := { base := #0, next := #0, unacknowledged := #0, lost := #0, repeated := #0, «open» := list![#0], waiting := list![#0], departures := list![#18446744073709551615, #18446744073709551615, #18446744073709551615, #18446744073709551615, #18446744073709551615, #18446744073709551615, #18446744073709551615, #18446744073709551615], repeats := list![{ timeouts := #0, early := #0 }, { timeouts := #0, early := #0 }, { timeouts := #0, early := #0 }, { timeouts := #0, early := #0 }] }, rack_xmit_ns := #0, rack_limit := #0, rack_sent_ns := #0, rack_rto_ns := #0, tlp_pto_ns := #0, last_activity_ns := #0, departures := #0, probed := false, probe := false, failed := false })], receivers := list![], live := list![] } }, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #2, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := #none, swift_receivers := some { receivers := list![], falcon := some { senders := list![], receivers := list![(#1, { mtu_bytes := #1000, total_bytes := #3000, packets := #3, ema_q16 := #16384, config := { first_fcwnd_q16 := #65536, first_ncwnd_q16 := #262144, recovery := .Distance , ooo_threshold := #0, rack_factor_q16 := #16384, tlp_factor_q16 := #131072, min_tlp_ns := #50000, tx_window := #4, rx_window := #4, ar_threshold_q16 := #131072, ar_rate := #0, ack_timeout_ns := #8000, max_timeouts := #4294967295, max_early := #4294967295, rx_packets := #64, rx_bytes := #64000, rx_service_bps := #100000000000 }, base := #0, arrived := list![#0, #0, #0, #0, #0, #0, #0, #0], t1_ns := #0, t2_ns := #0, label := #0, own := false, ack_due_ns := #none, ack_timer_payload := #2, ack_timer_armed := false, pool := { used_bytes := #0, packets_ema_q16 := #0, bytes_ema_q16 := #0, last_finish_ns := #0, head := #0, held := #0, ring := list![{ finish_ns := #0, bytes := #0 }, { finish_ns := #0, bytes := #0 }, { finish_ns := #0, bytes := #0 }] } })], live := list![] } }, pfc := none, next_origin_seq := #0, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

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
  { id := #1, flow := #1, size_bytes := #0, ecn_marked := false, kind := .FalconPacingTimer  },
  { id := #2, flow := #1, size_bytes := #0, ecn_marked := false, kind := .FalconAckTimer  }]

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
  { source := #1, target := #6, link := #1, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #2, target := #8, link := #2, event_kind := .RemoteArrival , min_delay_ns := #194 },
  { source := #4, target := #11, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #5, target := #1, link := #5, event_kind := .RemoteArrival , min_delay_ns := #194 },
  { source := #6, target := #11, link := #6, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #7, target := #2, link := #7, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #8, target := #10, link := #8, event_kind := .RemoteArrival , min_delay_ns := #194 },
  { source := #10, target := #5, link := #10, event_kind := .RemoteArrival , min_delay_ns := #194 },
  { source := #11, target := #7, link := #11, event_kind := .RemoteArrival , min_delay_ns := #1100 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #1, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacingTimer , payload := #1 },
  { key := { time_ns := #5176, phase := #0, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacketArrival , payload := #0 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #20000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #17, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Falcon
