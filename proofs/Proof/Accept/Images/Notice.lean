import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/Notice.toml`. -/

namespace DispatchProof.Accept.Notice

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

def nodes : List image.NodeDescriptor := [
  { id := #0, kind := .Host , state_slot := #0 },
  { id := #1, kind := .Host , state_slot := #1 },
  { id := #2, kind := .Switch , state_slot := #0 },
  { id := #3, kind := .Switch , state_slot := #1 },
  { id := #4, kind := .Switch , state_slot := #2 },
  { id := #5, kind := .Switch , state_slot := #3 },
  { id := #6, kind := .Switch , state_slot := #4 },
  { id := #7, kind := .Switch , state_slot := #5 },
  { id := #8, kind := .Switch , state_slot := #6 },
  { id := #9, kind := .Switch , state_slot := #7 },
  { id := #10, kind := .Switch , state_slot := #8 },
  { id := #11, kind := .Switch , state_slot := #9 }]

def hosts : List image.HostState := [
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #1, payload := #0 }, rng_state := #11881616320903793164, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #3049, interval_ns := #1, packet_size_bytes := #2000, termination := .Bytes (#2000) }) }], stages := list![some ({ role := .Collective ({ collective_id := #0, algorithm := .AllToAll , channel := #0, group_size := #2, declared_total_bytes := #4000, rank := #0, phase := .AllToAll , step := #1, chunk_policy := .UniformFloor , channel_policy := .AllPairs , chunk_offset_bytes := #0, chunk_bytes := #2000 }), dependencies := { «local» := #none, inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := true })], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #3, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #1, payload := #1 }, rng_state := #14330830517336066806, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #3049, interval_ns := #1, packet_size_bytes := #2000, termination := .Bytes (#2000) }) }], stages := list![some ({ role := .Collective ({ collective_id := #0, algorithm := .AllToAll , channel := #0, group_size := #2, declared_total_bytes := #4000, rank := #1, phase := .AllToAll , step := #1, chunk_policy := .UniformFloor , channel_policy := .AllPairs , chunk_offset_bytes := #0, chunk_bytes := #2000 }), dependencies := { «local» := #none, inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := true })], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#10), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#11), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#12), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#13), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] },
  { id := #1, source := #1, target := #0, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #2000, ecn_marked := false, kind := .StageNotify  },
  { id := #1, flow := #1, size_bytes := #2000, ecn_marked := false, kind := .StageNotify  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #1, rate_bps := #8000000000, propagation_ns := #50 },
  { id := #1, source := #0, target := #2, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #2, source := #1, target := #0, rate_bps := #8000000000, propagation_ns := #50 },
  { id := #3, source := #1, target := #5, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #4, source := #2, target := #0, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #5, source := #3, target := #8, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #6, source := #4, target := #10, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #7, source := #5, target := #1, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #8, source := #6, target := #9, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #9, source := #7, target := #11, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #10, source := #8, target := #3, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #11, source := #9, target := #6, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #12, source := #10, target := #4, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #13, source := #11, target := #7, rate_bps := #8000000000, propagation_ns := #100 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #1, link := #0, event_kind := .RemoteArrival , min_delay_ns := #3049 },
  { source := #1, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #3049 }]

def events : List event.Event := [
  { key := { time_ns := #1, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 },
  { key := { time_ns := #1, phase := #1, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacingTimer , payload := #1 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #500000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #26, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Notice
