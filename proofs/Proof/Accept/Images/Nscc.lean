import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/Nscc.toml`. -/

namespace DispatchProof.Accept.Nscc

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
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #11887284072779006735, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #320, mtu_bytes := #4000, total_bytes := #4000 }, controller := { config := { initial_rate_bps := #100000000000, minimum_rate_bps := #100000000000, maximum_rate_bps := #100000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #100000000000, target_rate_bps := #100000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #0, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #100000, window_bytes := #0, pacer_armed := true, variable_window := false, congestion_control := #none }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := some (.Plain { senders := list![{ flow := #0, reorder_packets := #64, retry_limit := #12, una_ord := #0, high_ord := #0, acked := list![#0], pending_repairs := list![#0], pending_repair_count := #0, repair_cursor := #0, timer_generation := #0, active_timer_generation := #0, retry_count := #0, exhausted := false, first_send_time_ns := #none }], receivers := list![] }), swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #1 }, rng_state := #16026378321079316010, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #320, mtu_bytes := #4000, total_bytes := #8000 }, controller := { config := { initial_rate_bps := #100000000000, minimum_rate_bps := #100000000000, maximum_rate_bps := #100000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #100000000000, target_rate_bps := #100000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #1, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #100000, window_bytes := #0, pacer_armed := true, variable_window := false, congestion_control := .Nscc  }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := some (.WithNscc ({ senders := list![{ flow := #1, reorder_packets := #64, retry_limit := #12, una_ord := #0, high_ord := #0, acked := list![#0], pending_repairs := list![#0], pending_repair_count := #0, repair_cursor := #0, timer_generation := #0, active_timer_generation := #0, retry_count := #0, exhausted := false, first_send_time_ns := #none }], receivers := list![] }, { senders := list![(#1, { flow := #1, config := { link_bps := #100000000000, mtu_bytes := #4000, base_rtt_ns := #5400, target_ns := #4000, qa_threshold_ns := #21600, bdp_bytes := #67500, fair_increase := #9000, proportional_q16 := #39321, eta_bytes := #270 }, state := { cwnd := #101250, inflight := #0, base_rtt_ns := #5400, max_wnd := #101250, achieved_bytes := #0, received_bytes := #0, fi_count := #0, qa_end_ns := #0, bytes_to_ignore := #0, bytes_ignored := #0, inc_bytes := #0, last_adjust_ns := #0, last_dec_ns := #0, avg_delay_q16 := #0, prev_rcvd_units := #0, trigger_qa := false, increase_mode := false }, resent := list![#0], resent_often := list![#0] })], received := list![] })), swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #2, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := some (.WithNscc ({ senders := list![], receivers := list![{ flow := #0, total_bytes := #4000, mtu_bytes := #4000, reorder_packets := #64, ack_size_bytes := #64, expected_ord := #0, expected_psn := #0, high_ord := #0, received := list![#0] }, { flow := #1, total_bytes := #8000, mtu_bytes := #4000, reorder_packets := #64, ack_size_bytes := #64, expected_ord := #0, expected_psn := #0, high_ord := #0, received := list![#0] }] }, { senders := list![], received := list![(#1, #0)] })), swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#10), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#11), scheduler := .Fifo , queue_capacity_packets := #16, drop_mark := .EcnRampAtDeparture ({ capacity_bytes := #4000, kmin_bytes := #2000, kmax_bytes := #2000, pmax_numerator := #1, pmax_denominator := #1 }), pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #2, priority := #1, feedback_priority := #2, dctcp := false, route := list![#0, #4, #11, #7], reverse_route := list![#2, #8, #9, #3] },
  { id := #1, source := #1, target := #2, priority := #1, feedback_priority := #2, dctcp := false, route := list![#1, #6, #11, #7], reverse_route := list![#2, #8, #10, #5] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  },
  { id := #1, flow := #1, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #3, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #1, source := #1, target := #5, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #2, source := #2, target := #7, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #3, source := #3, target := #0, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #4, source := #4, target := #9, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #5, source := #5, target := #1, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #6, source := #6, target := #10, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #7, source := #7, target := #2, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #8, source := #8, target := #11, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #9, source := #9, target := #4, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #10, source := #10, target := #6, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #11, source := #11, target := #8, rate_bps := #100000000000, propagation_ns := #500 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #4, link := #0, event_kind := .RemoteArrival , min_delay_ns := #820 },
  { source := #1, target := #6, link := #1, event_kind := .RemoteArrival , min_delay_ns := #820 },
  { source := #2, target := #8, link := #2, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #3, target := #0, link := #3, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #4, target := #11, link := #4, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #5, target := #1, link := #5, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #6, target := #11, link := #6, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #7, target := #2, link := #7, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #8, target := #9, link := #8, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #8, target := #10, link := #8, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #9, target := #3, link := #9, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #10, target := #5, link := #10, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #11, target := #7, link := #11, event_kind := .RemoteArrival , min_delay_ns := #506 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 },
  { key := { time_ns := #0, phase := #1, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacingTimer , payload := #1 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #10000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #17, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Nscc
