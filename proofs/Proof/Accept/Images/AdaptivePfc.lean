import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/AdaptivePfc.toml`. -/

namespace DispatchProof.Accept.AdaptivePfc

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
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #10011379588515336799, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #80, packet_size_bytes := #1000, termination := .Bytes (#10000) }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := some { paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], waiting := list![list![], list![], list![], list![], list![], list![], list![], list![]], extra := #none, next := #0 }, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#2), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }, { egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #0, control_channel_index := #6, buffer_capacity_bytes := list![#200000, #200000, #0, #0, #0, #0, #0, #0], max_frame_bytes := list![#1000, #0, #0, #0, #0, #0, #0, #0], xoff_threshold_bytes := list![#1500, #1500, #0, #0, #0, #0, #0, #0], xon_threshold_bytes := list![#1000, #1000, #0, #0, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }, { egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #0, control_channel_index := #6, buffer_capacity_bytes := list![#200000, #200000, #0, #0, #0, #0, #0, #0], max_frame_bytes := list![#1000, #0, #0, #0, #0, #0, #0, #0], xoff_threshold_bytes := list![#1500, #1500, #0, #0, #0, #0, #0, #0], xon_threshold_bytes := list![#1000, #1000, #0, #0, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #9, control_channel_index := #9, buffer_capacity_bytes := list![#200000, #200000, #0, #0, #0, #0, #0, #0], max_frame_bytes := list![#1000, #0, #0, #0, #0, #0, #0, #0], xoff_threshold_bytes := list![#1500, #1500, #0, #0, #0, #0, #0, #0], xon_threshold_bytes := list![#1000, #1000, #0, #0, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }, { controlled_link := #11, control_channel_index := #10, buffer_capacity_bytes := list![#200000, #200000, #0, #0, #0, #0, #0, #0], max_frame_bytes := list![#1000, #0, #0, #0, #0, #0, #0, #0], xoff_threshold_bytes := list![#1500, #1500, #0, #0, #0, #0, #0, #0], xon_threshold_bytes := list![#1000, #1000, #0, #0, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }, { egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }, { egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }, { egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #3, control_channel_index := #7, buffer_capacity_bytes := list![#200000, #200000, #0, #0, #0, #0, #0, #0], max_frame_bytes := list![#1000, #0, #0, #0, #0, #0, #0, #0], xoff_threshold_bytes := list![#1500, #1500, #0, #0, #0, #0, #0, #0], xon_threshold_bytes := list![#1000, #1000, #0, #0, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#10), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }, { egress_link := some (#11), scheduler := .Fifo , queue_capacity_packets := #0, drop_mark := .TailDrop , pfc := some (.Pfc ({ paused_by_controller := list![list![], list![], list![], list![], list![], list![], list![], list![]], ingresses := list![{ controlled_link := #4, control_channel_index := #8, buffer_capacity_bytes := list![#200000, #200000, #0, #0, #0, #0, #0, #0], max_frame_bytes := list![#1000, #0, #0, #0, #0, #0, #0, #0], xoff_threshold_bytes := list![#1500, #1500, #0, #0, #0, #0, #0, #0], xon_threshold_bytes := list![#1000, #1000, #0, #0, #0, #0, #0, #0], occupancy_bytes := list![#0, #0, #0, #0, #0, #0, #0, #0], pause_asserted := list![false, false, false, false, false, false, false, false] }] })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #3, #9, #5], reverse_route := list![#1, #6, #8, #2] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #1000, ecn_marked := false, kind := .Data  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #2, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #1, source := #1, target := #3, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #2, source := #2, target := #0, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #3, source := #2, target := #4, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #4, source := #2, target := #5, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #5, source := #3, target := #1, rate_bps := #100000000000, propagation_ns := #500 },
  { id := #6, source := #3, target := #4, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #7, source := #3, target := #5, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #8, source := #4, target := #2, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #9, source := #4, target := #3, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #10, source := #5, target := #2, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #11, source := #5, target := #3, rate_bps := #8000000000, propagation_ns := #500 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #2, link := #0, event_kind := .RemoteArrival , min_delay_ns := #580 },
  { source := #2, target := #4, link := #3, event_kind := .RemoteArrival , min_delay_ns := #1500 },
  { source := #2, target := #5, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1500 },
  { source := #3, target := #1, link := #5, event_kind := .RemoteArrival , min_delay_ns := #580 },
  { source := #4, target := #3, link := #9, event_kind := .RemoteArrival , min_delay_ns := #1500 },
  { source := #5, target := #3, link := #11, event_kind := .RemoteArrival , min_delay_ns := #1500 },
  { source := #2, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #506 },
  { source := #4, target := #2, link := #8, event_kind := .RemoteArrival , min_delay_ns := #564 },
  { source := #5, target := #2, link := #10, event_kind := .RemoteArrival , min_delay_ns := #564 },
  { source := #3, target := #4, link := #6, event_kind := .RemoteArrival , min_delay_ns := #564 },
  { source := #3, target := #5, link := #7, event_kind := .RemoteArrival , min_delay_ns := #564 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #0, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacketArrival , payload := #0 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #7, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := some ({ config := { mode := .Adaptive , entropy_count := #0, saturated_pct := #0, hold_ns := #0 }, fabric := { kind := .Rail , param_a := #2, param_b := #2, host_switch := list![#0, #1], host_uplink := list![#0, #1], host_downlink := list![#2, #5], link_a := list![#3, #4, #6, #7], link_b := list![#8, #9, #10, #11], link_c := list![], link_d := list![] }, flows := list![{ flow_key := #9242133864229949458, src_slot := #0, dst_slot := #1, send_ordinal := #0, feedback := #none, plb := #none }], packet_choices := list![], switches := list![{ memory := #none, decisions := #0 }, { memory := #none, decisions := #0 }, { memory := #none, decisions := #0 }, { memory := #none, decisions := #0 }] }) }

end DispatchProof.Accept.AdaptivePfc
