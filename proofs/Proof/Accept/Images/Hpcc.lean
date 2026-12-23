import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/Hpcc.toml`. -/

namespace DispatchProof.Accept.Hpcc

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
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #4464959359709046443, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Hpcc ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #1016, mtu_bytes := #1000, total_bytes := #4000, credit_quanta := #0 }, config := { base_rtt_ns := #10000, ai_bytes := #500, min_rate_bps := #100000000, max_rate_bps := #8000000000, int_bytes_per_hop := #8, target_ppm := #950000, max_stage := #5 }, pacing_timer_payload := #0, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #500000, window_bytes := #10000, reference_window_bytes := #10000, current_rate_bps := #8000000000, last_update_seq := #0, smoothed_u_q32 := #4294967296, int_wire_bytes := #16, inc_stage := #0, pacer_armed := true, window_parked := false }) }], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], pause_parked := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := some (.Hpcc ({ link_pfc := false, histories := list![{ flow := #0, entries := list![] }], live_int := list![] })) }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := some (list![{ flow := #0, total_bytes := #4000, expected_psn := #0, ack_every_packets := #1, packets_since_ack := #0, ack_size_bytes := #80, nack_interval_ns := #50000, last_nack := #none, duplicate_ack := true }]), roce_selective := #none, swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], pause_parked := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := some (.Hpcc ({ link_pfc := false, histories := list![], live_int := list![] })) }, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#2), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Int ({ tx_bytes := #0, stamps := false, live_int := list![] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Int ({ tx_bytes := #0, stamps := true, live_int := list![] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Int ({ tx_bytes := #0, stamps := true, live_int := list![] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := some (.Int ({ tx_bytes := #0, stamps := false, live_int := list![] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #3, #4], reverse_route := list![#1, #5, #2] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #0, ecn_marked := false, kind := .HpccPacingTimer  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #2, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #1, source := #1, target := #4, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #2, source := #2, target := #0, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #3, source := #3, target := #5, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #4, source := #4, target := #1, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #5, source := #5, target := #3, rate_bps := #8000000000, propagation_ns := #0 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #3, link := #0, event_kind := .RemoteArrival , min_delay_ns := #1016 },
  { source := #1, target := #5, link := #1, event_kind := .RemoteArrival , min_delay_ns := #80 },
  { source := #2, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #80 },
  { source := #3, target := #4, link := #3, event_kind := .RemoteArrival , min_delay_ns := #1016 },
  { source := #4, target := #1, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1016 },
  { source := #5, target := #2, link := #5, event_kind := .RemoteArrival , min_delay_ns := #80 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #16, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Hpcc
