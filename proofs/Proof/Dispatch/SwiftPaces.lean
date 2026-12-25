import Proof.Dispatch.SwiftDrain
import Proof.Dispatch.SwiftRoutes
import Proof.Dispatch.Paces

/-! # The drain timer of Swift, in the plan of the pacing timers

A Swift pair ticks like the other queue pairs (`queue_pair_ticks`). A Swift receiver has a timer of its own, the drain
timer. `SwiftPaces` is the plan of the sources and the stages with this timer. `drain_step` shows that the shipped handler is
a turn with this plan. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- **One tick of a source, a stage or a Swift receiver.** The packet of the drain timer is a token; the others carry a data
    packet or a stage message. -/
inductive SwiftPaced (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) (st : Source) (a : Raw) :
    Option RustTime.image.PacketDescriptor → Born → Option stage_index.HostStageSlot → Prop
  | sender {own b mark} (does : Paced image timed st a own b mark) : SwiftPaced image timed st a own b mark
  | drain {flow b} (token : ¬Deferred (image.packetIdentity a.payload.val).kind)
      (named : flow.val = (image.packetIdentity a.payload.val).flow)
      (does : DrainTicks flow st.privateState.rest a b) : SwiftPaced image timed st a none b none

/-- The packet of a source or of a stage is not a token. -/
private theorem carried {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {st : Source}
    {a : Raw} {own : Option RustTime.image.PacketDescriptor} {b : Born} {mark : Option stage_index.HostStageSlot}
    (does : Paced image timed st a own b mark) : Deferred (image.packetIdentity a.payload.val).kind := by
  cases does <;> assumption

theorem SwiftPaced.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {st : Source} {a : Raw}
    {own own' : Option RustTime.image.PacketDescriptor} {b b' : Born} {mark mark' : Option stage_index.HostStageSlot}
    (one : SwiftPaced image timed st a own b mark) (two : SwiftPaced image timed st a own' b' mark') :
    own = own' ∧ b = b' ∧ mark = mark' := by
  cases one with
  | sender does =>
    cases two with
    | sender does' => exact does.once does'
    | drain token => exact absurd (carried does) token
  | drain token named does =>
    cases two with
    | sender does' => exact absurd (carried does') token
    | drain _ named' does' =>
      obtain rfl := UScalar.eq_of_val_eq (named.trans named'.symm)
      exact ⟨rfl, does.once does', rfl⟩

/-- **The plan of these timers in a run with Swift.** -/
def SwiftPaces (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) : Plans (Role Kept)
  | .switch, _, _, _ => False
  | .host, st, a, plan => ∃ own b mark, SwiftPaced image timed st a own b mark ∧ plan = tickPlan st a own b mark

theorem SwiftPaces.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {k : NodeKind}
    {st : RoleState (family (Role Kept)) k} {a : Raw} {plan plan' : Plan (Role Kept k)}
    (one : SwiftPaces image timed k st a plan) (two : SwiftPaces image timed k st a plan') : plan = plan' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨own, b, mark, does, rfl⟩ := one
    obtain ⟨own', b', mark', does', rfl⟩ := two
    obtain ⟨rfl, rfl, rfl⟩ := does.once does'
    rfl

theorem Paces.swift {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {k : NodeKind}
    {st : RoleState (family (Role Kept)) k} {a : Raw} {plan : Plan (Role Kept k)} (one : Paces image timed k st a plan) :
    SwiftPaces image timed k st a plan := by
  cases k with
  | switch => exact one
  | host =>
    obtain ⟨own, b, mark, does, eq⟩ := one
    exact ⟨own, b, mark, .sender does, eq⟩

/-- **The drain timer is a turn with the plan `SwiftPaced`**, and it keeps what the run says of the host. These are the
    obligations of `turn_arm` for this call. -/
theorem drain_step {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {timed : Nat → Option Content} {x y : Rust} {n : RustTime.image.NodeDescriptor} {a : Raw} {h : RustTime.image.HostState}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {blank out : Children}
    (real : Real (hostStorage sentBits) x) (owner : n.id = a.target)
    (stateAt : (states x.hosts)[n.state_slot.val]? = some h) (stored : packets x a.payload.val = some e)
    (named : image.packetIdentity a.payload.val =
      ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩)
    (kind : e.descriptor.kind = .SwiftDrainTimer)
    (ran : scalar.host.TransitionState.host_swift_drain_timer x n a e.descriptor blank = ok (.Ok (), y, out)) :
    ∃ h' b, (∀ p ∈ b.ids, ∀ e, packets y p = some e → Edges.Fits net (factsOf e.descriptor)) ∧
      Turn false x y n.state_slot.val a h h' none b blank out ∧
      SwiftPaced image timed (hostOf sentBits x n.state_slot.val h) a none b none ∧
      Renewed (rowOf sentBits x n.state_slot.val h).rest (tickPlan (hostOf sentBits x n.state_slot.val h) a none b).rest := by
  have bare : ¬Deferred (kindOf e.descriptor.kind) := by rw [kind]; simp [kindOf, Deferred]
  obtain ⟨h', b, turn, new, _, does⟩ := drain_turn (sentBits := sentBits) real owner stateAt
    (fun e' at' => by obtain rfl := Option.some.inj (at'.symm.trans stored); exact bare) ran
  exact ⟨h', b, by rw [new]; nofun, turn, .drain (by rw [named]; exact bare) (by rw [named]) does, does.renewed⟩

/-- **No host sends the flow of its own Swift receiver.** It is a fact about the image. -/
def OneSided (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ r ∈ (receiversOf h).swift, ∀ g ∈ h.generators.val, g.flow ≠ r.flow

/-- No call changes the flow of a sender or a receiver. -/
theorem OneSided.here {net : RustTime.image.SimulationImage} {x : Rust} (apart : OneSided net) (still : Still net x) {slot : Nat}
    {h : RustTime.image.HostState} (at' : (states x.hosts)[slot]? = some h) {r : RustTime.image.SwiftReceiverState}
    (receiver : r ∈ (receiversOf h).swift) {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) :
    g.flow ≠ r.flow := by
  obtain ⟨h0, first, gens, _⟩ := still.host_at at'
  have replies := congrArg (·[slot]?) still.replies
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, at', first, Option.map_some, Option.some.injEq,
    Receivers.fixed, Prod.mk.injEq, List.cons.injEq, and_true] at replies
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp (gens ▸ List.mem_map_of_mem sender : fixedOf g ∈ h0.generators.val.map fixedOf)
  obtain ⟨r0, there', eq'⟩ := List.mem_map.mp
    (replies.1.2.2.2 ▸ List.mem_map_of_mem receiver : (r.flow, r.ack_size_bytes) ∈ (receiversOf h0).swift.map fun r => (r.flow, r.ack_size_bytes))
  have one : g0.flow = g.flow := congrArg Prod.fst eq
  have two : r0.flow = r.flow := congrArg Prod.fst eq'
  exact one ▸ two ▸ apart h0 (List.mem_of_getElem? first) r0 there' g0 there

end DispatchProof.HostArm
