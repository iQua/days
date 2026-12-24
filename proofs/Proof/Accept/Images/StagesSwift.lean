import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/StagesSwift.toml`. -/

namespace DispatchProof.Accept.StagesSwift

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
  { id := #9, kind := .Switch , state_slot := #6 }]

def hosts : List image.HostState := [
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #1000, payload := #0 }, rng_state := #7798946346601199649, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #1000, pacing_interval_ns := #1000, mtu_bytes := #1000, total_bytes := #2000 }, controller := { config := { initial_rate_bps := #8000000000, minimum_rate_bps := #8000000000, maximum_rate_bps := #8000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #8000000000, target_rate_bps := #8000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #0, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #1000000, window_bytes := #0, pacer_armed := true, variable_window := false, congestion_control := #none }) }], stages := list![some ({ role := .Collective ({ collective_id := #0, algorithm := .Broadcast , channel := #0, group_size := #3, declared_total_bytes := #2000, rank := #0, phase := .Broadcast , step := #1, chunk_policy := .EqualRemainderLast , channel_policy := .Broadcast , chunk_offset_bytes := #0, chunk_bytes := #2000 }), dependencies := { «local» := #none, inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := true })], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #1 }, rng_state := #1030709145262667910, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Swift ({ mtu_bytes := #1000, total_bytes := #4000, pacing_timer_payload := #1, next_psn := #0, snd_una := #0, rto_ns := #50000, min_rto_ns := #50000, rto_deadline_ns := #0, base_target_ns := #2500, hop_ns := #1000, flow_scale_ns := #0, smoothed_rtt_ns := #0, smoothed_delay_ns := #0, fcwnd_q16 := #65536, ncwnd_q16 := #65536, fabric_marker_ns := #0, nic_marker_ns := #0, inter_packet_gap_ns := #0, last_send_ns := #0, min_cwnd_q16 := #66, max_cwnd_packets := #1000, ai_q16 := #65536, beta_q16 := #52429, max_cut_q16 := #32768, ema_q16 := #16384, retransmit_count := #0, forward_hops := #3, rx_target := #16, ncwnd_direction := #0, has_sample := false, has_sent := false, in_retransmit := false, pacer_armed := true }) }, { flow := #2, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #11 }, rng_state := #7560693610641072910, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #1000, mtu_bytes := #1000, total_bytes := #2000 }, controller := { config := { initial_rate_bps := #8000000000, minimum_rate_bps := #8000000000, maximum_rate_bps := #8000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #8000000000, target_rate_bps := #8000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #11, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #1000000, window_bytes := #0, pacer_armed := false, variable_window := false, congestion_control := #none }) }], stages := list![#none, some ({ role := .Collective ({ collective_id := #0, algorithm := .Broadcast , channel := #0, group_size := #3, declared_total_bytes := #2000, rank := #1, phase := .Broadcast , step := #2, chunk_policy := .EqualRemainderLast , channel_policy := .Broadcast , chunk_offset_bytes := #0, chunk_bytes := #2000 }), dependencies := { «local» := #none, inbound := .One (#1), inbound_predecessor_bytes := #2000, inbound_bytes_received := #0, local_completed := #0 }, activated := false })], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := some (list![{ flow := #1, total_bytes := #2000, expected_psn := #0, ack_every_packets := #1, packets_since_ack := #0, ack_size_bytes := #64, nack_interval_ns := #500000, last_nack := #none, duplicate_ack := true }]), roce_selective := #none, swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #2, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #2, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := some (list![{ flow := #2, total_bytes := #2000, expected_psn := #0, ack_every_packets := #1, packets_since_ack := #0, ack_size_bytes := #64, nack_interval_ns := #500000, last_nack := #none, duplicate_ack := true }]), roce_selective := #none, swift_receivers := some ({ receivers := list![{ flow := #0, total_bytes := #4000, mtu_bytes := #1000, expected_psn := #0, ack_every_packets := #1, packets_since_ack := #0, ack_size_bytes := #64, nack_interval_ns := #500000, last_nack := #none, duplicate_ack := true, drain_timer_payload := #2, rx_packets := #2, rx_bytes := #4000, rx_service_bps := #8000000000, ema_q16 := #16384, used_packets := #0, used_bytes := #0, ema_packets_q16 := #0, ema_bytes_q16 := #0, last_finish_ns := #0, drain_armed := false, ring_head := #0, ring_len := #0, ring := list![{ finish_ns := #0, bytes := #0 }, { finish_ns := #0, bytes := #0 }] }] }), pfc := none, next_origin_seq := #0, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #1, target := #2, priority := #0, feedback_priority := #0, dctcp := false, route := list![#1, #7, #8], reverse_route := list![#2, #9, #5] },
  { id := #1, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #4, #5], reverse_route := list![#1, #6, #3] },
  { id := #2, source := #1, target := #2, priority := #0, feedback_priority := #0, dctcp := false, route := list![#1, #7, #8], reverse_route := list![#2, #9, #5] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #1, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  },
  { id := #1, flow := #0, size_bytes := #0, ecn_marked := false, kind := .SwiftPacingTimer  },
  { id := #2, flow := #0, size_bytes := #0, ecn_marked := false, kind := .SwiftDrainTimer  },
  { id := #11, flow := #2, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #3, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #1, source := #1, target := #5, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #2, source := #2, target := #8, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #3, source := #3, target := #0, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #4, source := #4, target := #6, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #5, source := #5, target := #1, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #6, source := #6, target := #4, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #7, source := #7, target := #9, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #8, source := #8, target := #2, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #9, source := #9, target := #7, rate_bps := #8000000000, propagation_ns := #0 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #4, link := #0, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #1, target := #6, link := #1, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #1, target := #7, link := #1, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #2, target := #9, link := #2, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #3, target := #0, link := #3, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #4, target := #5, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #5, target := #1, link := #5, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #6, target := #3, link := #6, event_kind := .RemoteArrival , min_delay_ns := #64 },
  { source := #7, target := #8, link := #7, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #8, target := #2, link := #8, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #9, target := #5, link := #9, event_kind := .RemoteArrival , min_delay_ns := #64 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #1, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacingTimer , payload := #1 },
  { key := { time_ns := #1000, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #16, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.StagesSwift
