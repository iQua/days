import Proof.Dispatch.OnSpec.HostLink
import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.HoleResent
import Proof.Dispatch.Returned
import Proof.Swift.Served

/-! # A sender that can send is called again

A queue pair sends when the card of its host takes it, and it sends nothing on its own. So a pair that has a packet to send would be lost if
nothing called it again. `OccursAt.called` says that this does not happen. In each state of a run, a pair that can send now
(`CanSend`) has its place at the card, or it has a tick, or its next turn is after the end of the run (`Recalled`). A pair whose
stage has not started is no such pair. The start of its stage gives it its first tick (`PairFresh.starts`).

A Swift sender with data left and no packet on its way can send (`swift_can_send`). No ACK will reach it, and no timeout runs
(`SwiftSpec.Alive.timer`). So it is one of these pairs, and `OccursAt.swift_called` says so for the state of a run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DispatchSpec
open Model Completion SwitchArm HostArm
open CardSpec (Class)

/-- The pair has a tick on its way. -/
def Ticking (g : image.FlowGeneratorState) : Prop :=
  (∃ r, g.kind = .Roce r ∧ r.pacer_armed = true) ∨ (∃ q, g.kind = .Hpcc q ∧ q.pacer_armed = true) ∨ ∃ q, g.kind = .Swift q ∧ q.pacer_armed = true

/-- **What calls the sender `g` at the position `i` of its host again.** -/
inductive Recalled (net : image.SimulationImage) (k : HostArm.Kept) (i : Nat) (g : image.FlowGeneratorState) : Prop
  /-- It has its place at the card, in the class of its flow. -/
  | card {sets : Waiting} {class' : Class} (link : waitingOf k.state.pfc = some sets) (own : classOf net g.flow = some class'.val)
      (place : i ∈ members (sets.val[class'.val]'(by simp)))
  | tick (armed : Ticking g)
  /-- Its next turn is after the end of the run. -/
  | late (status : g.next_emission.status = .Stopped)

/-- A sender with a packet to send waits, or it has a tick, or it has stopped. -/
theorem kept_called {next : image.ScheduledEmission} {armed : Bool} (kept : CardProof.Kept .send next armed) :
    armed = true ∨ (armed = false ∧ next.status = .Scheduled) ∨ next.status = .Stopped := by
  have fits := kept.fits
  cases armed <;> cases status : next.status <;> simp [CardProof.pacerOf, status, LeanGuard.Days.Turn.Pacer.Fits] at fits ⊢

/-- The same for the generator of a pair, in the words of the card. -/
theorem CanSend.called {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} (can : CanSend sel g) :
    Ticking g ∨ scalar.card.waits g = ok true ∨ g.next_emission.status = .Stopped := by
  cases can with
  | goBackN s _ sends =>
    rcases kept_called (sends ▸ s.kept) with armed | ⟨off, status⟩ | stop
    · exact .inl (.inl ⟨_, s.kind, armed⟩)
    · exact .inr (.inl (by simp [scalar.card.waits, s.kind, off, status, CardProof.status_eq]))
    · exact .inr (.inr stop)
  | selective s _ sends =>
    rcases kept_called (sends ▸ s.kept) with armed | ⟨off, status⟩ | stop
    · exact .inl (.inl ⟨_, s.kind, armed⟩)
    · exact .inr (.inl (by simp [scalar.card.waits, s.kind, off, status, CardProof.status_eq]))
    · exact .inr (.inr stop)
  | nscc _ _ _ waits => exact .inr (.inl waits)
  | hpcc s sends =>
    rcases kept_called (sends ▸ s.kept) with armed | ⟨off, status⟩ | stop
    · exact .inl (.inr (.inl ⟨_, s.kind, armed⟩))
    · exact .inr (.inl (by simp [scalar.card.waits, s.kind, off, status, CardProof.status_eq]))
    · exact .inr (.inr stop)
  | swift s sends =>
    rcases kept_called (sends ▸ s.kept) with armed | ⟨off, status⟩ | stop
    · exact .inl (.inr (.inr ⟨_, s.kind, armed⟩))
    · exact .inr (.inl (by simp [scalar.card.waits, s.kind, off, status, CardProof.status_eq]))
    · exact .inr (.inr stop)

/-- **A Swift sender with data left and no packet on its way can send.** The window always lets one packet through. -/
theorem swift_can_send {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    (stands : SwiftProof.Stands g q) (left : q.snd_una.val < q.total_bytes.val) (idle : q.next_psn = q.snd_una) : CanSend sel g :=
  .swift stands (SwiftSpec.need_send left (congrArg UScalar.val idle))

variable {net : image.SimulationImage} {slot i : Nat} {k : HostArm.Kept} {g : image.FlowGeneratorState}

/-- **A pair that can send is called again**, in each state of a run. `flowed` and `classed` say that the image has the flow of each sender
and that its class is one of the eight. -/
theorem OccursAt.called (now : OccursAt net slot k)
    (flowed : ∀ t ∈ net.host_states.val, ∀ g ∈ t.generators.val, ∃ f, flowOf net g.flow = some f) (classed : SwitchArrive.Classed net)
    (at' : k.state.generators.val[i]? = some g) (can : CanSend k.state.roce_selective g) : Recalled net k i g := by
  rcases can.called with armed | waits | stop
  · exact .tick armed
  · obtain ⟨s₀, first⟩ := now.host
    obtain ⟨g₀, at₀, same, _⟩ := now.before first at'
    obtain ⟨f, found⟩ := flowed s₀ (List.mem_of_getElem? first) g₀ (List.mem_of_getElem? at₀)
    rw [same] at found
    have own : classOf net g.flow = some f.priority.val := by unfold classOf; rw [show flowAt net g.flow = some f from found]; rfl
    have attended := now.attended
    cases sets : waitingOf k.state.pfc with
    | none =>
      rw [sets] at attended
      exact absurd waits (attended g (List.mem_of_getElem? at'))
    | some w =>
      rw [sets] at attended
      exact .card (class' := ⟨f.priority.val, (classed _ f found).1⟩) sets own ((attended.2 _ i).mpr ⟨g, at', waits, own⟩)
  · exact .late stop

/-- **No Swift sender is left behind**: one with data left and no packet on its way waits at the card, or it has a tick, or its next turn is
after the end of the run. -/
theorem OccursAt.swift_called {q : image.SwiftGenerator} (now : OccursAt net slot k) (stands : HostStands net k)
    (flowed : ∀ t ∈ net.host_states.val, ∀ g ∈ t.generators.val, ∃ f, flowOf net g.flow = some f) (classed : SwitchArrive.Classed net)
    (at' : k.state.generators.val[i]? = some g) (kind : g.kind = .Swift q) (awake : ¬Dormant k.state.stages.val i)
    (left : q.snd_una.val < q.total_bytes.val) (idle : q.next_psn = q.snd_una) : Recalled net k i g := by
  refine now.called flowed classed at' ?_
  cases stands.senders.stands at' (.inr (.inr ⟨q, kind⟩)) awake with
  | goBackN _ s | selective _ _ s | hpcc s => cases kind.symm.trans s.kind
  | nscc kind' => cases kind.symm.trans kind'
  | swift s =>
    cases kind.symm.trans s.kind
    exact swift_can_send s left idle

end DispatchProof.OnSpec
