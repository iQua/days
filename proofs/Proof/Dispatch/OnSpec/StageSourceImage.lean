import Proof.Accept.Literal

/-! # The compiled image of a host with a constant source and a compute stage

`tests/accept_images.rs` wrote the terms from this configuration. The host 0 stores two constant senders: the source at the place 0 has no
stage, and the compute interval at the place 1 has one.

```toml
# A constant source at a host that also has a compute stage.
seed = 16
edges = [[0, 1]]
hosts = [0, 1]
duration = 0.0001

[switch]
port_rate = 8000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"

[[compute]]
name = "forward"
hosts = [0]
duration_ns = 5000

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
```
-/

namespace DispatchProof.Accept.StageSource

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
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #4939558372875889712, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #1000, packet_size_bytes := #1000, termination := .Bytes (#4000) }) }, { flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #5000, payload := #6 }, rng_state := #13587548833350759771, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #5000, packet_size_bytes := #0, termination := .Bytes (#0) }) }], stages := list![#none, some ({ role := .Compute ({ compute_id := #0, group_size := #1, rank := #0, duration_ns := #5000 }), dependencies := { «local» := #none, inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := true })], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #2, next_payload_seq := #2, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#2), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #3, #4], reverse_route := list![#1, #5, #2] },
  { id := #1, source := #0, target := #0, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #1000, ecn_marked := false, kind := .Data  },
  { id := #6, flow := #1, size_bytes := #0, ecn_marked := false, kind := .Data  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #2, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #1, source := #1, target := #4, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #2, source := #2, target := #0, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #3, source := #3, target := #5, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #4, source := #4, target := #1, rate_bps := #8000000000, propagation_ns := #0 },
  { id := #5, source := #5, target := #3, rate_bps := #8000000000, propagation_ns := #0 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #3, link := #0, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #3, target := #4, link := #3, event_kind := .RemoteArrival , min_delay_ns := #1000 },
  { source := #4, target := #1, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1000 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #0, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacketArrival , payload := #0 },
  { key := { time_ns := #5000, phase := #1, origin_node := #0, origin_seq := #1 }, target := #0, kind := .PacingTimer , payload := #6 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #16, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.StageSource
