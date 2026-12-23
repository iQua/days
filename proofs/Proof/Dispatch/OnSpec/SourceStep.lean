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
def ConstantSends (net : image.SimulationImage) (brings : Raw → Seen) (marks : Mark) (carried : Nat → Nat → Option Hops) (a : Raw) (seq : Nat)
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
    Follows a seq (inject input a { packet with ecn_marked := marks a } (carried a.payload.val a.target.val)
      ⟨{ k.state with generators := generators, next_payload_seq := next, sourced_packets := count }, k.segments, [],
        (out.map (·.1.id.val)).toList, (Arrival.arriving a.target out).toList ++ sourceWake input a⟩) res

/-- **Each packet of a constant source is a step of the specification.** The premises are those of the constructor `constant` of
    `Sources`. `sized` is what the run says of the arriving packet (`brought_data`, `told`). -/
theorem constant_sends {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → Option Hops} {a : Raw}
    {seq : Nat} {id slot : Nat} {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host}
    {time : Option Nat} {d : image.PacketDescriptor} {b : Born} {position : Usize} (check : Constants net) (one : OneSender net) (flat : Unstaged net)
    (now : OccursAt net slot input.privateState.rest) (all : Emitters net ⟨id, .host, slot⟩ input) (came : brings a = some (time, d))
    (sized : kindOf d.kind = .data ∧ (Given net (factsOf d) ∨ Edges.Fits net (factsOf d)))
    (does : Sources input a { d with ecn_marked := marks a } b) (found : input.privateState.rest.finds d.flow (some position))
    (plain : ∀ header, d.kind ≠ .TcpData header)
    (is : plan = inject input a { d with ecn_marked := marks a } (carried a.payload.val a.target.val) b)
    (follows : Follows a seq plan res) : ConstantSends net brings marks carried a seq input res := by
  subst is
  cases does with
  | preloaded alone =>
    obtain ⟨i, at', ran⟩ := alone
    obtain ⟨i', at2, ran'⟩ := found
    obtain rfl := Option.some.inj (at'.symm.trans at2)
    cases (Prod.mk.inj (Completion.same (ran.symm.trans ran'))).1
  | tcp _ kind => exact absurd kind (plain _)
  | @constant position g g' nodes next count generators out found _ at' size step counted stored =>
    have flow := now.occurs.named found.choose_spec.1 found.choose_spec.2 at'
    obtain ⟨c, kind, status, due, token⟩ := constant_due step
    have length := check.size flat one now at' kind sized.2 sized.1 flow
    have good := all.at now at' kind
    rw [now.occurs.image] at size step
    have timely := good.2
    simp only [SourceProof.next, status, SourceProof.status] at timely
    exact ⟨time, d, position, g, g', c, nodes, next, count, out, generators, came, length, at', flow, kind, token, timely.1, due ▸ timely.2, size,
      (constant_emits step kind length good).1, counted, stored, follows⟩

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
