import Proof.Dispatch.SmallImage

/-! # A small image with Swift from the compiler

`tests/image_witness.rs` compiles `tests/swift_image_witness.toml` and checks that the term below is
the result, field for field. [SwiftImageWitness.lean](SwiftImageWitness.lean) proves that it meets the
premises of `first_swift_run`. -/

namespace DispatchProof.Small.Swift

open Aeneas Aeneas.Std RustTime

-- The compiled image.

def nodes : List image.NodeDescriptor := [
  ⟨0#u64, .Host, 0#u32⟩,
  ⟨1#u64, .Host, 1#u32⟩,
  ⟨2#u64, .Switch, 0#u32⟩,
  ⟨3#u64, .Switch, 1#u32⟩,
  ⟨4#u64, .Switch, 2#u32⟩,
  ⟨5#u64, .Switch, 3#u32⟩]

def hosts : List image.HostState := [
  { egress_link := 0#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false,
    generators := vec [⟨0#u64, 0#u64, 0#u64, ⟨.Scheduled, 0#u64, 0#u64⟩, 12146610455407328235#u64, ⟨0#u64, 0#u64, 0#u64⟩, .Swift ⟨1000#u64, 4000#u64, 0#u64, 0#u64, 0#u64, 50000#u64, 50000#u64, 0#u64, 2500#u64, 1000#u64, 0#u64, 0#u64, 0#u64, 65536#u64, 65536#u64, 0#u64, 0#u64, 0#u64, 0#u64, 66#u64, 1000#u64, 65536#u32, 52429#u32, 32768#u32, 16384#u32, 0#u32, 3#u32, 16#u8, 0#u8, false, false, false, true⟩⟩],
    stages := vec [], tcp_receivers := slice [], dcqcn_receivers := none,
    roce_receivers := none,
    roce_selective := none, swift_receivers := none, pfc := some ⟨none', none', none, 0#usize⟩,
    next_origin_seq := 1#u64, next_payload_seq := 1#u64,
    sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 },
  { egress_link := 1#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false,
    generators := vec [],
    stages := vec [], tcp_receivers := slice [], dcqcn_receivers := none,
    roce_receivers := none,
    roce_selective := none, swift_receivers := some ⟨slice [⟨0#u64, 4000#u64, 1000#u64, 0#u64, 1#u64, 0#u64, 64#u64, 500000#u64, none, true, 1#u64, 2#u64, 4000#u64, 8000000000#u64, 16384#u32, 0#u64, 0#u64, 0#u64, 0#u128, 0#u64, false, 0#u32, 0#u32, vec [⟨0#u64, 0#u64⟩, ⟨0#u64, 0#u64⟩]⟩]⟩, pfc := none,
    next_origin_seq := 0#u64, next_payload_seq := 1#u64,
    sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 }]

def switches : List image.SwitchState := [
  { physical_switch := 0#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 2#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .Fifo,
      pfc := none }] },
  { physical_switch := 0#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 3#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .Fifo,
      pfc := none }] },
  { physical_switch := 1#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 4#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .Fifo,
      pfc := none }] },
  { physical_switch := 1#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 5#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .Fifo,
      pfc := none }] }]

def flows : List image.FlowDescriptor := [
  ⟨0#u64, 0#u64, 1#u64, 0#u8, 0#u8, false, vec [0#u64, 3#u64, 4#u64], vec [1#u64, 5#u64, 2#u64]⟩]

def packets : List image.PacketDescriptor := [
  ⟨0#u64, 0#u64, 0#u64, false, .SwiftPacingTimer⟩,
  ⟨1#u64, 0#u64, 0#u64, false, .SwiftDrainTimer⟩]

def links : List image.LinkDescriptor := [
  ⟨0#u64, 0#u64, 2#u64, 8000000000#u64, 0#u64⟩,
  ⟨1#u64, 1#u64, 4#u64, 8000000000#u64, 0#u64⟩,
  ⟨2#u64, 2#u64, 0#u64, 8000000000#u64, 0#u64⟩,
  ⟨3#u64, 3#u64, 5#u64, 8000000000#u64, 0#u64⟩,
  ⟨4#u64, 4#u64, 1#u64, 8000000000#u64, 0#u64⟩,
  ⟨5#u64, 5#u64, 3#u64, 8000000000#u64, 0#u64⟩]

def channels : List image.RemoteChannel := [
  ⟨0#u64, 3#u64, 0#u64, .RemoteArrival, 1000#u64⟩,
  ⟨1#u64, 5#u64, 1#u64, .RemoteArrival, 64#u64⟩,
  ⟨2#u64, 0#u64, 2#u64, .RemoteArrival, 64#u64⟩,
  ⟨3#u64, 4#u64, 3#u64, .RemoteArrival, 1000#u64⟩,
  ⟨4#u64, 1#u64, 4#u64, .RemoteArrival, 1000#u64⟩,
  ⟨5#u64, 2#u64, 5#u64, .RemoteArrival, 64#u64⟩]

def events : List event.Event := [
  ⟨⟨0#u64, 1#u16, 0#u64, 0#u64⟩, 0#u64, .PacingTimer, 0#u64⟩]

def compiled : image.SimulationImage :=
  ⟨100000#u64, vec nodes, vec hosts, vec switches, vec flows, vec packets, vec links, vec channels, vec events,
    28#u64, vec [], vec [], slice [], none⟩

-- End of the compiled image.

end DispatchProof.Small.Swift
