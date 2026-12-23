import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/PfcClasses.toml`. -/

namespace DispatchProof.Accept.PfcClasses

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

def nodes : List image.NodeDescriptor := [
  { id := #0, kind := .Host , state_slot := #0 },
  { id := #1, kind := .Host , state_slot := #1 },
  { id := #2, kind := .Switch , state_slot := #0 },
  { id := #3, kind := .Switch , state_slot := #1 },
  { id := #4, kind := .Switch , state_slot := #2 },
  { id := #5, kind := .Switch , state_slot := #3 }]

def hosts : List image.HostState := [
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #401940816416578909, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #1000, mtu_bytes := #1000, total_bytes := #4000, credit_quanta := #0 }, controller := { config := { initial_rate_bps := #8000000000, minimum_rate_bps := #8000000000, maximum_rate_bps := #8000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #8000000000, target_rate_bps := #8000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #0, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #1000000, window_bytes := #0, pacer_armed := true, variable_window := false, window_parked := false, congestion_control := #none }) }, { flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #6 }, rng_state := #1109116793089684100, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #1000, mtu_bytes := #1000, total_bytes := #4000, credit_quanta := #0 }, controller := { config := { initial_rate_bps := #8000000000, minimum_rate_bps := #8000000000, maximum_rate_bps := #8000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #8000000000, target_rate_bps := #8000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #6, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #1000000, window_bytes := #0, pacer_armed := true, variable_window := false, window_parked := false, congestion_control := #none }) }], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], pause_parked := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none }, next_origin_seq := #2, next_payload_seq := #2, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := some (list![{ flow := #0, total_bytes := #4000, expected_psn := #0, ack_every_packets := #1, packets_since_ack := #0, ack_size_bytes := #64, nack_interval_ns := #500000, last_nack := #none, duplicate_ack := true }, { flow := #1, total_bytes := #4000, expected_psn := #0, ack_every_packets := #1, packets_since_ack := #0, ack_size_bytes := #64, nack_interval_ns := #500000, last_nack := #none, duplicate_ack := true }]), roce_selective := #none, swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], pause_parked := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none }, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#2), scheduler := .WeightedRoundRobin ({ weights := list![#1, #1, #2, #3], packets_sent_in_round := list![#0, #0, #0, #0], current_class := #0 }), queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #5, control_channel_index := #9, buffer_capacity_bytes := list![#0, #0, #100000, #100000, #0, #0, #0, #0], max_frame_bytes := list![#0, #0, #64, #64, #0, #0, #0, #0], xoff_threshold_bytes := list![#0, #0, #3000, #3000, #0, #0, #0, #0], xon_threshold_bytes := list![#0, #0, #1000, #1000, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .WeightedRoundRobin ({ weights := list![#1, #1, #2, #3], packets_sent_in_round := list![#0, #0, #0, #0], current_class := #0 }), queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #0, control_channel_index := #6, buffer_capacity_bytes := list![#0, #0, #100000, #100000, #0, #0, #0, #0], max_frame_bytes := list![#0, #0, #1000, #1000, #0, #0, #0, #0], xoff_threshold_bytes := list![#0, #0, #3000, #3000, #0, #0, #0, #0], xon_threshold_bytes := list![#0, #0, #1000, #1000, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#4), scheduler := .WeightedRoundRobin ({ weights := list![#1, #1, #2, #3], packets_sent_in_round := list![#0, #0, #0, #0], current_class := #0 }), queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #3, control_channel_index := #8, buffer_capacity_bytes := list![#0, #0, #100000, #100000, #0, #0, #0, #0], max_frame_bytes := list![#0, #0, #1000, #1000, #0, #0, #0, #0], xoff_threshold_bytes := list![#0, #0, #3000, #3000, #0, #0, #0, #0], xon_threshold_bytes := list![#0, #0, #1000, #1000, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .WeightedRoundRobin ({ weights := list![#1, #1, #2, #3], packets_sent_in_round := list![#0, #0, #0, #0], current_class := #0 }), queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #1, control_channel_index := #7, buffer_capacity_bytes := list![#0, #0, #100000, #100000, #0, #0, #0, #0], max_frame_bytes := list![#0, #0, #64, #64, #0, #0, #0, #0], xoff_threshold_bytes := list![#0, #0, #3000, #3000, #0, #0, #0, #0], xon_threshold_bytes := list![#0, #0, #1000, #1000, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #1, priority := #2, feedback_priority := #2, dctcp := false, route := list![#0, #3, #4], reverse_route := list![#1, #5, #2] },
  { id := #1, source := #0, target := #1, priority := #3, feedback_priority := #3, dctcp := false, route := list![#0, #3, #4], reverse_route := list![#1, #5, #2] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  },
  { id := #6, flow := #1, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #2, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #1, source := #1, target := #4, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #2, source := #2, target := #0, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #3, source := #3, target := #5, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #4, source := #4, target := #1, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #5, source := #5, target := #3, rate_bps := #8000000000, propagation_ns := #0 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #3, link := #0, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #1, target := #5, link := #1, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #2, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #3, target := #4, link := #3, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #4, target := #1, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #5, target := #2, link := #5, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #3, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #5, target := #1, link := #4, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #4, target := #3, link := #5, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #2, target := #5, link := #3, event_kind := .RemoteArrival , min_delay_ns := #64 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 },
  { key := { time_ns := #0, phase := #1, origin_node := #0, origin_seq := #1 }, target := #0, kind := .PacingTimer , payload := #6 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #16, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.PfcClasses
