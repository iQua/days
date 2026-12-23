import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/Compute.toml`. -/

namespace DispatchProof.Accept.Compute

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
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #0 }, rng_state := #8516490331397262419, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #7000, packet_size_bytes := #0, termination := .Bytes (#0) }) }, { flow := #2, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #5000, payload := #0 }, rng_state := #13587548833350759771, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #5000, packet_size_bytes := #0, termination := .Bytes (#0) }) }], stages := list![some ({ role := .Compute ({ compute_id := #0, group_size := #2, rank := #0, duration_ns := #7000 }), dependencies := { «local» := .One (#2), inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := false }), some ({ role := .Compute ({ compute_id := #1, group_size := #2, rank := #0, duration_ns := #5000 }), dependencies := { «local» := #none, inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := true })], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #0 }, rng_state := #17005412404486568820, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #7000, packet_size_bytes := #0, termination := .Bytes (#0) }) }, { flow := #3, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #5000, payload := #1 }, rng_state := #10743214053750649782, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #5000, packet_size_bytes := #0, termination := .Bytes (#0) }) }], stages := list![some ({ role := .Compute ({ compute_id := #0, group_size := #2, rank := #1, duration_ns := #7000 }), dependencies := { «local» := .One (#3), inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := false }), some ({ role := .Compute ({ compute_id := #1, group_size := #2, rank := #1, duration_ns := #5000 }), dependencies := { «local» := #none, inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := true })], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#2), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #0, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] },
  { id := #1, source := #1, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] },
  { id := #2, source := #0, target := #0, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] },
  { id := #3, source := #1, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #2, size_bytes := #0, ecn_marked := false, kind := .Data  },
  { id := #1, flow := #3, size_bytes := #0, ecn_marked := false, kind := .Data  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #2, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #1, source := #1, target := #4, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #2, source := #2, target := #0, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #3, source := #3, target := #5, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #4, source := #4, target := #1, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #5, source := #5, target := #3, rate_bps := #8000000000, propagation_ns := #0 }]

def channels : List image.RemoteChannel := [
]

def events : List event.Event := [
  { key := { time_ns := #5000, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 },
  { key := { time_ns := #5000, phase := #1, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacingTimer , payload := #1 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #16, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Compute
