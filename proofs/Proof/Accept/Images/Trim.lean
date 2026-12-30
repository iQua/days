import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `configs/roce/trim.toml`. -/

namespace DispatchProof.Accept.Trim

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

def nodes : List image.NodeDescriptor := [
  { id := #0, kind := .Host , state_slot := #0 },
  { id := #1, kind := .Host , state_slot := #1 },
  { id := #2, kind := .Host , state_slot := #2 },
  { id := #3, kind := .Host , state_slot := #3 },
  { id := #4, kind := .Switch , state_slot := #0 },
  { id := #5, kind := .Switch , state_slot := #1 },
  { id := #6, kind := .Switch , state_slot := #2 },
  { id := #7, kind := .Switch , state_slot := #3 },
  { id := #8, kind := .Switch , state_slot := #4 },
  { id := #9, kind := .Switch , state_slot := #5 },
  { id := #10, kind := .Switch , state_slot := #6 },
  { id := #11, kind := .Switch , state_slot := #7 },
  { id := #12, kind := .Switch , state_slot := #8 },
  { id := #13, kind := .Switch , state_slot := #9 }]

def hosts : List image.HostState := [
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #13263406977908081100, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #328, mtu_bytes := #4096, total_bytes := #16384 }, controller := { config := { initial_rate_bps := #100000000000, minimum_rate_bps := #100000000000, maximum_rate_bps := #100000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #100000000000, target_rate_bps := #100000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #0, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #50000, window_bytes := #0, pacer_armed := true, variable_window := false, congestion_control := #none }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := some (.Plain { senders := list![{ flow := #0, reorder_packets := #8, retry_limit := #2, una_ord := #0, high_ord := #0, acked := list![#0], pending_repairs := list![#0], pending_repair_count := #0, repair_cursor := #0, timer_generation := #0, active_timer_generation := #0, retry_count := #0, exhausted := false, first_send_time_ns := #none }], receivers := list![] }), swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := some (.Plain { senders := list![], receivers := list![{ flow := #0, total_bytes := #16384, mtu_bytes := #4096, reorder_packets := #8, ack_size_bytes := #64, expected_ord := #0, expected_psn := #0, high_ord := #0, received := list![#0] }, { flow := #1, total_bytes := #16384, mtu_bytes := #4096, reorder_packets := #8, ack_size_bytes := #64, expected_ord := #0, expected_psn := #0, high_ord := #0, received := list![#0] }, { flow := #2, total_bytes := #16384, mtu_bytes := #4096, reorder_packets := #8, ack_size_bytes := #64, expected_ord := #0, expected_psn := #0, high_ord := #0, received := list![#0] }] }), swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #2, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #2 }, rng_state := #475383075447454029, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #328, mtu_bytes := #4096, total_bytes := #16384 }, controller := { config := { initial_rate_bps := #100000000000, minimum_rate_bps := #100000000000, maximum_rate_bps := #100000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #100000000000, target_rate_bps := #100000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #2, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #50000, window_bytes := #0, pacer_armed := true, variable_window := false, congestion_control := #none }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := some (.Plain { senders := list![{ flow := #1, reorder_packets := #8, retry_limit := #2, una_ord := #0, high_ord := #0, acked := list![#0], pending_repairs := list![#0], pending_repair_count := #0, repair_cursor := #0, timer_generation := #0, active_timer_generation := #0, retry_count := #0, exhausted := false, first_send_time_ns := #none }], receivers := list![] }), swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #3, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #2, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #3 }, rng_state := #9511777397651893877, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #328, mtu_bytes := #4096, total_bytes := #16384 }, controller := { config := { initial_rate_bps := #100000000000, minimum_rate_bps := #100000000000, maximum_rate_bps := #100000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #100000000000, target_rate_bps := #100000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #3, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #50000, window_bytes := #0, pacer_armed := true, variable_window := false, congestion_control := #none }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := some (.Plain { senders := list![{ flow := #2, reorder_packets := #8, retry_limit := #2, una_ord := #0, high_ord := #0, acked := list![#0], pending_repairs := list![#0], pending_repair_count := #0, repair_cursor := #0, timer_generation := #0, active_timer_generation := #0, retry_count := #0, exhausted := false, first_send_time_ns := #none }], receivers := list![] }), swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#10), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#11), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#12), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#13), scheduler := .Fifo , queue_capacity_packets := #1, drop_mark := .TailDrop , pfc := some (.Trim ({ config := { size_bytes := #64, trimmed_capacity_bytes := #4096, control_capacity_bytes := #4096 }, high := list![], high_bytes := #0, trimmed_packets := #0 })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #5, #6], reverse_route := list![#1, #7, #4] },
  { id := #1, source := #2, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#2, #11, #6], reverse_route := list![#1, #8, #10] },
  { id := #2, source := #3, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#3, #13, #6], reverse_route := list![#1, #9, #12] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  },
  { id := #2, flow := #1, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  },
  { id := #3, flow := #2, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #4, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #1, source := #1, target := #6, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #2, source := #2, target := #10, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #3, source := #3, target := #12, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #4, source := #4, target := #0, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #5, source := #5, target := #7, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #6, source := #6, target := #1, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #7, source := #7, target := #5, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #8, source := #8, target := #11, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #9, source := #9, target := #13, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #10, source := #10, target := #2, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #11, source := #11, target := #8, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #12, source := #12, target := #3, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #13, source := #13, target := #9, rate_bps := #100000000000, propagation_ns := #500 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #5, link := #0, event_kind := .RemoteArrival , min_delay_ns := #828 },
  { source := #1, target := #7, link := #1, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #1, target := #8, link := #1, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #1, target := #9, link := #1, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #2, target := #11, link := #2, event_kind := .RemoteArrival , min_delay_ns := #828 },
  { source := #3, target := #13, link := #3, event_kind := .RemoteArrival , min_delay_ns := #828 },
  { source := #4, target := #0, link := #4, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #5, target := #6, link := #5, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #6, target := #1, link := #6, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #7, target := #4, link := #7, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #8, target := #10, link := #8, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #9, target := #12, link := #9, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #10, target := #2, link := #10, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #11, target := #6, link := #11, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #12, target := #3, link := #12, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #13, target := #6, link := #13, event_kind := .RemoteArrival , min_delay_ns := #506 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 },
  { key := { time_ns := #0, phase := #1, origin_node := #2, origin_seq := #0 }, target := #2, kind := .PacingTimer , payload := #2 },
  { key := { time_ns := #0, phase := #1, origin_node := #3, origin_seq := #0 }, target := #3, kind := .PacingTimer , payload := #3 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #7, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Trim
