import Proof.Dispatch.OnSpec.PfcRun

/-! # Reading PAUSE and RESUME on the wire

A control is the only remote arrival that can lead a switch batch.
A service pair puts its local completion first. This distinguishes a
silent crossing even when the call also transmits a data packet. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptivePfcSpec (Input Output Site State)
open PfcControl.Threshold (Delivery)
open PfcControl.SwitchRole (Suffix children)
open RailSpec (Node)

def controlHead : List DaysExecutor.Event → Option DaysExecutor.Event
  | [] => none
  | e :: _ => if e.kind = .remoteArrival then some e else none

private theorem first_child (parent : DaysExecutor.Event) (seq : Nat)
    (sent : Option Delivery) (rest : Suffix) :
    controlHead (children parent seq sent rest) = sent.map (·.frame.event) := by
  cases sent with
  | some => rfl
  | none =>
    cases rest with
    | wake token => cases token <;> rfl
    | serve => rfl

private theorem first_wake (frame : PfcControl.Frame) (seq : Nat) (token : Option Nat) :
    controlHead (token.toList.map (PfcControl.child frame seq)) = none := by
  cases token <;> rfl

variable {st next : State} {site : Site} {f : SpraySpec.Fabric} {seed : Nat}
    {policy : Node → QueueSpec.Policy} {input : Input} {out : Output}

private theorem first_step (run : st.step f seed policy site input = some (next, out)) :
    controlHead out.children = out.control.map (·.frame.event) := by
  cases input with
  | arrival =>
    simp only [AdaptivePfcSpec.State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨⟨base, effect⟩, _, run⟩ := run
    cases effect with
    | arrived =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, _, _, _, rfl⟩ := run
      exact first_child ..
    | started | completed => cases run
  | control =>
    simp only [AdaptivePfcSpec.State.step, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, _, rfl⟩ := run
    exact first_wake ..
  | complete =>
    simp only [AdaptivePfcSpec.State.step, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, _, rfl⟩ := run
    exact first_child ..
  | ready _ _ choice =>
    simp only [AdaptivePfcSpec.State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨⟨base, effect⟩, _, run⟩ := run
    cases choice with
    | none =>
      simp only at run
      split at run
      · cases run; rfl
      · cases run
    | some t =>
      simp only at run
      split at run
      · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at run
        obtain ⟨_, _, _, rfl⟩ := run
        exact first_child ..
      · cases run

private theorem service_head {sent : Option Delivery} {es : List DaysExecutor.Event} (bit : Bool)
    (first : controlHead es = sent.map (·.frame.event)) :
    controlHead (carry bit sent es) = sent.map (·.frame.event) := by
  cases sent with
  | some d => cases es <;> exact first
  | none =>
    cases es with
    | nil => rfl
    | cons e es =>
      by_cases h : e.kind = .remoteArrival
      · simp [controlHead, h] at first
      · simp [carry, controlHead, h]

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {node : image.NodeDescriptor} {x y : Rust} {a : Raw} {s w : View} {seq : U64}
    {res : TransitionResult Rows .switch} {j : Nat} {q : image.SwitchQueueState}
    {frames : List (Frame Rows)} {i id slot : Nat} {parent : DaysExecutor.Event}

theorem Firing.signal (fire : Firing r plan x y node a s seq res j q input out)
    (run : st.step f seed policy site input = some (next, out)) :
    controlHead res.children = out.control.map (·.frame.event) ∧
      Emitted r.net a seq res.children out.control := by
  have first := first_step run
  cases fire with
  | data _ _ _ _ _ _ _ _ _ sent => exact ⟨first, sent⟩
  | serve _ _ marks sent => exact ⟨by rw [← marks]; exact service_head _ first, sent⟩
  | control | idle | complete => exact ⟨first, fun _ h => by cases h⟩

theorem Reports.silent {sent : Option Delivery} (rule : Reports s w sent) :
    sent = none ↔ ∀ l p, asks s l p = asks w l p := by
  constructor
  · rintro rfl l p
    by_contra changed
    have h := rule l p
    simp [AdaptivePfcSpec.answer, changed] at h
  · intro same
    cases sent with
    | none => rfl
    | some d =>
      have h := rule d.frame.header.controlledLink d.frame.header.priority
      simp [AdaptivePfcSpec.answer, same] at h

/-- At any switch index, the control leading the batch is present
    exactly when a link's union of requests changes. Its PAUSE bit
    is the new value, and the emitted descriptor uses the raw visit
    and the node's cursor at entry. -/
theorem Steps.signal (trace : Steps r plan frames)
    (at' : frames[i]? = some ⟨⟨id, .switch, slot⟩, parent, s, res⟩) :
    ∃ v, ∃ seq : U64, ∃ sent, r.log[i]? = some v ∧ seq.val = s.privateState.cursor ∧
      Emitted r.net v.parent seq res.children sent ∧ Reports s res.nextState sent ∧
      controlHead res.children = sent.map (·.frame.event) ∧
      (controlHead res.children = none ↔ ∀ l p, asks s l p = asks res.nextState l p) := by
  obtain ⟨v, _, _, _, seq, _, row, _, _, _, _, _, _, _, _, _, _, here⟩ := trace _ _ _ _ _ _ at'
  obtain ⟨_, _, _, _, out, _, _, _, _, _, _, cursor, fire, run, _, _, _, _, _, _, reports⟩ := here
  obtain ⟨head, emitted⟩ := fire.signal run
  refine ⟨v, seq, out.control, row, cursor, emitted, reports, head, ?_⟩
  rw [head, Option.map_eq_none_iff, reports.silent]

end DispatchProof.OnSpec.Adaptive.Pause
