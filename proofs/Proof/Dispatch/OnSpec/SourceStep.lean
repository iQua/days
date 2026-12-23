import Proof.Dispatch.OnSpec.SourceSound

/-! # A packet of a constant source

Each packet of a constant source arrives at its own host, and this makes the next one. So one row covers the first packet and
all others. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **A constant source sends a packet.** It is the packet number `packets_emitted` of the specification, it leaves at the time of
    the specification, and it has the size of the source. `Emitted` is the step `SourceSpec.Constant.emit`: the counters and the
    next emission. The next packet arrives here at its own time, if the specification has one before the stop. This packet joins
    the queue of the host (`inject`), and nothing else changes. -/
def ConstantSends (net : image.SimulationImage) (brings : Raw → Seen) (marks : Mark) (carried : Nat → Nat → Option Hops) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (time : Option Nat) (packet : image.PacketDescriptor) (position : Usize) (g g' : image.FlowGeneratorState) (c : image.ConstantGenerator)
    (nodes next count : U64) (out : Option (image.PacketDescriptor × U64)) (generators : alloc.vec.Vec image.FlowGeneratorState),
    brings a = some (time, packet) ∧ packet.size_bytes = c.packet_size_bytes ∧
    k.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧ g.kind = .Constant c ∧ g.next_emission.payload = a.payload ∧
    (SourceProof.spec c).sends g.packets_emitted.val ∧ a.key.time_ns.val = (SourceProof.spec c).departure g.packets_emitted.val ∧
    nodes.val = net.nodes.val.length ∧
    SourceProof.Emitted c net.stop_time_ns a.target nodes k.state.next_payload_seq { packet with ecn_marked := marks a } g g' out next ∧
    count.val = k.state.sourced_packets.val + 1 ∧ generators.val = k.state.generators.val.set position.val g' ∧
    Follows input a mark seq (inject input a { packet with ecn_marked := marks a } (carried a.payload.val a.target.val)
      ⟨{ k.state with generators := generators, next_payload_seq := next, sourced_packets := count }, k.segments, [],
        (out.map (·.1.id.val)).toList, (Arrival.arriving a.target out).toList ++ sourceWake input a⟩) res

/-- What `sized` asks, for a packet as the run brings it. -/
theorem brought_sized {HeapT M A Y : Type} {r : Setting HeapT M A Y} (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net)
    {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending)
    (kind : a.kind = .PacketArrival) {time : Option Nat} {d : image.PacketDescriptor} (came : r.brings a = some (time, d)) :
    kindOf d.kind = .data ∧ (Given r.net (factsOf d) ∨ Edges.Fits r.net (factsOf d)) := by
  obtain ⟨⟨t, packet⟩, is, eq⟩ := Option.map_eq_some_iff.mp came
  cases eq
  have brings : Brings r.values.content a packet := ⟨t, is⟩
  have data := brought_data listed sync pending kind brings
  have made := told fits sync pending (.inr (congrArg EventProof.kind kind)) packet brings
  exact ⟨data, made⟩

end DispatchProof.OnSpec
