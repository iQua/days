import Proof.Dispatch.OnSpec.SourceSound

/-! # A packet of a constant source

Each packet of a constant source arrives at its own host, and this makes the next one. So one row covers the first packet and
all others. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **A constant source sends a packet.** It is the packet number `packets_emitted` of the specification, it leaves at the time of
    the specification, and it has the size of the source. The shipped call `scalar.source.constant` gives each output, and `Emitted` is the step `SourceSpec.Constant.emit`: the counters and the
    next emission. The next packet arrives here at its own time, if the specification has one before the stop. This packet joins
    the queue of the host (`inject`), and nothing else changes. The next packet `out` has its own row when it arrives, and this row asks for its
    flow, its size and its kind. -/
def ConstantSends (net : image.SimulationImage) (brings : Raw → Seen) (marks : Mark) (carried : Nat → Nat → Option Hops) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (time : Option Nat) (packet : image.PacketDescriptor) (position : Usize) (g g' : image.FlowGeneratorState) (c : image.ConstantGenerator)
    (nodes next count : U64) (out : Option (image.PacketDescriptor × U64)) (generators : alloc.vec.Vec image.FlowGeneratorState),
    brings a = some (time, packet) ∧ kindOf packet.kind = .data ∧ (∀ header, packet.kind ≠ .TcpData header) ∧
    k.finds packet.flow (some position) ∧ packet.size_bytes = c.packet_size_bytes ∧
    k.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧ g.kind = .Constant c ∧ g.next_emission.payload = a.payload ∧
    (SourceProof.spec c).sends g.packets_emitted.val ∧ a.key.time_ns.val = (SourceProof.spec c).departure g.packets_emitted.val ∧
    nodes.val = net.nodes.val.length ∧
    scalar.source.constant a.target nodes net.stop_time_ns a { packet with ecn_marked := marks a } g k.state.next_payload_seq = ok (.Ok out, g', next) ∧
    SourceProof.Emitted c net.stop_time_ns a.target nodes k.state.next_payload_seq { packet with ecn_marked := marks a } g g' out next ∧
    count.val = k.state.sourced_packets.val + 1 ∧ generators.val = k.state.generators.val.set position.val g' ∧
    Follows input a mark seq (inject input a { packet with ecn_marked := marks a } (carried a.payload.val a.target.val)
      ⟨{ k.state with generators := generators, next_payload_seq := next, sourced_packets := count }, k.segments, [],
        (out.map (·.1.id.val)).toList, (Arrival.arriving a.target out).toList ++ sourceWake input a⟩) res

/-- **The row fixes the whole step**: the state after it, the events that it sends and the timer that it cancels. -/
theorem ConstantSends.once {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → Option Hops} {a : Raw} {mark : Bool}
    {seq : Nat} {input : RoleState Rows .host} {res res' : TransitionResult Rows .host} (one : ConstantSends net brings marks carried a mark seq input res)
    (two : ConstantSends net brings marks carried a mark seq input res') :
    res.nextState = res'.nextState ∧ res.children = res'.children ∧ res.supersededTimer = res'.supersededTimer := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, came, _, _, ⟨i, index, first⟩, _, at', _, _, _, _, _, size, run, _, count, stored, follows⟩ := one
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, came', _, _, ⟨i', index', first'⟩, _, at2, _, _, _, _, _, size', run', _, count', stored', follows'⟩ := two
  cases Option.some.inj (came.symm.trans came')
  cases Option.some.inj (index.symm.trans index')
  cases Completion.same (first.symm.trans first')
  cases Option.some.inj (at'.symm.trans at2)
  cases UScalar.eq_of_val_eq (size.trans size'.symm)
  cases Completion.same (run.symm.trans run')
  cases UScalar.eq_of_val_eq (count.trans count'.symm)
  cases alloc.vec.Vec.ext _ _ (stored.trans stored'.symm)
  exact follows.once follows'

/-- **Only the packet of the event leaves.** A step after which other packets wait is no step of a constant source. -/
theorem other_departure_refused {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → Option Hops} {a : Raw}
    {mark : Bool} {seq : Nat} {input : RoleState Rows .host} {res wrong : TransitionResult Rows .host}
    (right : ConstantSends net brings marks carried a mark seq input res)
    (other : wrong.nextState.privateState.waiting ≠ res.nextState.privateState.waiting) : ¬ ConstantSends net brings marks carried a mark seq input wrong :=
  fun row => other (by rw [(row.once right).1])

/-- A segment of TCP is no packet of a constant source. -/
theorem segment_departure_refused {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → Option Hops} {a : Raw}
    {mark : Bool} {seq : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {time : Option Nat} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} (came : brings a = some (time, packet)) (is : packet.kind = .TcpData header) :
    ¬ ConstantSends net brings marks carried a mark seq input res := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, came', _, plain, _⟩
  cases Option.some.inj (came.symm.trans came')
  exact plain header is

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
