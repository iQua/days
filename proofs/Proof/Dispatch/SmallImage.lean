import Proof.Time.Funs

/-! # A small image from the compiler

`tests/image_witness.rs` compiles `tests/image_witness.toml` and checks that the term below is
the result, field for field. [ImageWitness.lean](ImageWitness.lean) proves that it meets the
premises of `first_run`. -/

namespace DispatchProof.Small

open Aeneas Aeneas.Std RustTime

def vec {T : Type} (l : List T) (small : l.length ≤ 4294967295 := by decide) : alloc.vec.Vec T :=
  alloc.vec.Vec.from l (by scalar_tac)

def slice {T : Type} (l : List T) (small : l.length ≤ 4294967295 := by decide) : Slice T := Slice.from l (by scalar_tac)

def eight {T : Type} (l : List T) (all : l.length = 8 := by rfl) : Array T 8#usize := Array.from l (by simpa using all)

/-- No controller has paused a class, and no pair is parked. -/
def none' {T : Type} : Array (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) 8#usize :=
  eight [⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩]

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
    generators := vec [⟨0#u64, 0#u64, 0#u64, ⟨.Scheduled, 0#u64, 0#u64⟩, 17757320014661517592#u64, ⟨0#u64, 0#u64, 0#u64⟩, .Tcp ⟨3000#u64, 1000#u64, 40#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, none, 0#u64, 0#u64, 1000000000#u64, .Reno ⟨1000#u64, 2000#u64, 65535#u64, .SlowStart, 0#u64, 0#u64, 0#u64⟩⟩⟩, ⟨1#u64, 0#u64, 0#u64, ⟨.Scheduled, 0#u64, 6#u64⟩, 10026713727208601494#u64, ⟨0#u64, 0#u64, 0#u64⟩, .Roce ⟨⟨0#u64, 8000#u64, 1000#u64, 4000#u64⟩, ⟨⟨1000000000#u64, 10000000#u64, 1000000000#u64, 5000000#u64, 50000000#u64, 36028797018963968#u64, 1000#u64, 4000#u64, 50000#u64, 1#u32, false⟩, 9223372036854775808#u64, 1000000000#u64, 1000000000#u64, 0#u64, 0#u64, 0#u64, 0#u32, false, false, false, false⟩, 6#u64, 0#u64, 0#u64, 0#u64, 1000000#u64, 0#u64, true, false, .Dcqcn⟩⟩],
    stages := vec [], tcp_receivers := slice [], dcqcn_receivers := none,
    roce_receivers := none,
    roce_selective := none, swift_receivers := none, pfc := some ⟨none', none', none, 0#usize⟩,
    next_origin_seq := 2#u64, next_payload_seq := 2#u64,
    sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 },
  { egress_link := 1#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false,
    generators := vec [],
    stages := vec [], tcp_receivers := slice [⟨0#u64, 40#u64, 0#u64, vec []⟩], dcqcn_receivers := none,
    roce_receivers := some (slice [⟨1#u64, 4000#u64, 0#u64, 1#u64, 0#u64, 64#u64, 500000#u64, none, true⟩]),
    roce_selective := none, swift_receivers := none, pfc := some ⟨none', none', none, 0#usize⟩,
    next_origin_seq := 0#u64, next_payload_seq := 0#u64,
    sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 }]

def switches : List image.SwitchState := [
  { physical_switch := 0#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 2#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .WeightedFairQueue ⟨vec [1#u64, 3#u64], ⟨0, 1⟩, 0#u64, vec [⟨0, 1⟩, ⟨0, 1⟩], vec [0#u64, 0#u64], ⟨[]⟩⟩,
      pfc := some (.Pfc ⟨none', vec [⟨5#u64, 9#u32, eight [0#u64, 0#u64, 0#u64, 100000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 64#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 3000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 1000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [false, false, false, false, false, false, false, false]⟩]⟩) }] },
  { physical_switch := 0#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 3#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .WeightedFairQueue ⟨vec [1#u64, 3#u64], ⟨0, 1⟩, 0#u64, vec [⟨0, 1⟩, ⟨0, 1⟩], vec [0#u64, 0#u64], ⟨[]⟩⟩,
      pfc := some (.Pfc ⟨none', vec [⟨0#u64, 6#u32, eight [0#u64, 0#u64, 0#u64, 100000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 1000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 3000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 1000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [false, false, false, false, false, false, false, false]⟩]⟩) }] },
  { physical_switch := 1#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 4#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .WeightedFairQueue ⟨vec [1#u64, 3#u64], ⟨0, 1⟩, 0#u64, vec [⟨0, 1⟩, ⟨0, 1⟩], vec [0#u64, 0#u64], ⟨[]⟩⟩,
      pfc := some (.Pfc ⟨none', vec [⟨3#u64, 8#u32, eight [0#u64, 0#u64, 0#u64, 100000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 1000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 3000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 1000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [false, false, false, false, false, false, false, false]⟩]⟩) }] },
  { physical_switch := 1#u64, next_origin_seq := 0#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some 5#u64, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, queue := ⟨[], 0⟩,
      in_service := none, tx_ready_pending := false,
      scheduler := .WeightedFairQueue ⟨vec [1#u64, 3#u64], ⟨0, 1⟩, 0#u64, vec [⟨0, 1⟩, ⟨0, 1⟩], vec [0#u64, 0#u64], ⟨[]⟩⟩,
      pfc := some (.Pfc ⟨none', vec [⟨1#u64, 7#u32, eight [0#u64, 0#u64, 0#u64, 100000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 64#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 3000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 1000#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64], eight [false, false, false, false, false, false, false, false]⟩]⟩) }] }]

def flows : List image.FlowDescriptor := [
  ⟨0#u64, 0#u64, 1#u64, 0#u8, 0#u8, false, vec [0#u64, 3#u64, 4#u64], vec [1#u64, 5#u64, 2#u64]⟩,
  ⟨1#u64, 0#u64, 1#u64, 3#u8, 3#u8, false, vec [0#u64, 3#u64, 4#u64], vec [1#u64, 5#u64, 2#u64]⟩]

def packets : List image.PacketDescriptor := [
  ⟨0#u64, 0#u64, 1000#u64, false, .TcpData ⟨0#u64, 0#u64, false⟩⟩,
  ⟨6#u64, 1#u64, 0#u64, false, .RocePacingTimer⟩]

def links : List image.LinkDescriptor := [
  ⟨0#u64, 0#u64, 2#u64, 8000000000#u64, 0#u64⟩,
  ⟨1#u64, 1#u64, 4#u64, 8000000000#u64, 0#u64⟩,
  ⟨2#u64, 2#u64, 0#u64, 8000000000#u64, 0#u64⟩,
  ⟨3#u64, 3#u64, 5#u64, 8000000000#u64, 0#u64⟩,
  ⟨4#u64, 4#u64, 1#u64, 8000000000#u64, 0#u64⟩,
  ⟨5#u64, 5#u64, 3#u64, 8000000000#u64, 0#u64⟩]

def channels : List image.RemoteChannel := [
  ⟨0#u64, 3#u64, 0#u64, .RemoteArrival, 1#u64⟩,
  ⟨1#u64, 5#u64, 1#u64, .RemoteArrival, 40#u64⟩,
  ⟨2#u64, 0#u64, 2#u64, .RemoteArrival, 40#u64⟩,
  ⟨3#u64, 4#u64, 3#u64, .RemoteArrival, 1#u64⟩,
  ⟨4#u64, 1#u64, 4#u64, .RemoteArrival, 1#u64⟩,
  ⟨5#u64, 2#u64, 5#u64, .RemoteArrival, 40#u64⟩,
  ⟨3#u64, 0#u64, 2#u64, .RemoteArrival, 64#u64⟩,
  ⟨5#u64, 1#u64, 4#u64, .RemoteArrival, 64#u64⟩,
  ⟨4#u64, 3#u64, 5#u64, .RemoteArrival, 64#u64⟩,
  ⟨2#u64, 5#u64, 3#u64, .RemoteArrival, 64#u64⟩]

def events : List event.Event := [
  ⟨⟨0#u64, 0#u16, 0#u64, 0#u64⟩, 0#u64, .PacketArrival, 0#u64⟩,
  ⟨⟨0#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .PacingTimer, 6#u64⟩]

def compiled : image.SimulationImage :=
  ⟨100000#u64, vec nodes, vec hosts, vec switches, vec flows, vec packets, vec links, vec channels, vec events,
    16#u64, vec [], vec [], slice [], none⟩

-- End of the compiled image.

end DispatchProof.Small
