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
def ConstantSends (net : image.SimulationImage) (brings : Raw → Seen) (marks : Mark) (carried : Nat → Nat → SideRecords) (a : Raw) (mark : Bool) (seq : Nat)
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
theorem ConstantSends.once {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → SideRecords} {a : Raw} {mark : Bool}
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
theorem other_departure_refused {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → SideRecords} {a : Raw}
    {mark : Bool} {seq : Nat} {input : RoleState Rows .host} {res wrong : TransitionResult Rows .host}
    (right : ConstantSends net brings marks carried a mark seq input res)
    (other : wrong.nextState.privateState.waiting ≠ res.nextState.privateState.waiting) : ¬ ConstantSends net brings marks carried a mark seq input wrong :=
  fun row => other (by rw [(row.once right).1])

/-- A segment of TCP is no packet of a constant source. -/
theorem segment_departure_refused {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → SideRecords} {a : Raw}
    {mark : Bool} {seq : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {time : Option Nat} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} (came : brings a = some (time, packet)) (is : packet.kind = .TcpData header) :
    ¬ ConstantSends net brings marks carried a mark seq input res := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, came', _, plain, _⟩
  cases Option.some.inj (came.symm.trans came')
  exact plain header is

/-- The index of a host gives one answer for a flow. -/
theorem found_once {k : HostArm.Kept} {flow : event.FlowId} {o o' : Option Usize} (one : k.finds flow o) (two : k.finds flow o') : o = o' := by
  obtain ⟨i, at', ran⟩ := one
  obtain ⟨i', at2, ran'⟩ := two
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  exact (Prod.mk.inj (Completion.same (ran.symm.trans ran'))).1

/-- **Each packet of a constant source is a step of the specification.** The premises are those of the constructor `constant` of `Sources`.
    `sized` and `data` are what the run says of the arriving packet (`brought_sized`, `whole_packet`). `fresh` says that no stage waits for this
    packet, so it comes from a constant source (`shipped_stands`, `swift_stands`). -/
theorem constant_sends {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → SideRecords} {a : Raw} {mark : Bool} {seq slot : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {time : Option Nat} {d : image.PacketDescriptor}
    {b : Born} {position : Usize} {net : image.SimulationImage} (now : OccursAt net slot input.privateState.rest)
    (stands : HostStands net input.privateState.rest)
    (fresh : ¬OnTimer input.privateState.rest.state.generators.val input.privateState.rest.state.stages.val a.payload.val)
    (came : brings a = some (time, d)) (data : kindOf d.kind = .data) (sized : Whole input.privateState.rest d)
    (does : Sources input a { d with ecn_marked := marks a } b) (found : input.privateState.rest.finds d.flow (some position))
    (plain : ∀ header, d.kind ≠ .TcpData header)
    (is : plan = inject input a { d with ecn_marked := marks a } (carried a.payload.val a.target.val) b)
    (follows : Follows input a mark seq plan res) : ConstantSends net brings marks carried a mark seq input res := by
  subst is
  cases does with
  | preloaded alone => cases found_once alone found
  | tcp _ kind => exact absurd kind (plain _)
  | sack _ kind => exact absurd kind (plain _)
  | paced _ kind => exact absurd kind (plain _)
  | @constant place g g' nodes next count generators out finds _ at' size step counted stored =>
    cases found_once finds found
    have flow := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
    obtain ⟨c, kind, status, due, token⟩ := constant_due step
    have free : Ungated input.privateState.rest.state.stages.val position.val := by
      by_contra gate
      exact fresh ⟨_, g, c, at', kind, gate, status, congrArg UScalar.val token⟩
    have length := sized at' flow kind free
    have good := stands.senders.constants at' kind free
    rw [now.occurs.image] at size step
    have timely := good.2
    simp only [SourceProof.next, status, SourceProof.status] at timely
    exact ⟨time, d, position, g, g', c, nodes, next, count, out, generators, came, data, plain, found, length, at', flow, kind, token, timely.1,
      due ▸ timely.2, size, step, (constant_emits step kind length good).1, counted, stored, follows⟩

end DispatchProof.OnSpec
