import Proof.Roce.Consumed

/-! Visible pacing output. A blocked class is cached. Otherwise the
priority lookup for a record runs only under Full observation. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn RustTime.mechanism_trace LeanGuard.Days.Roce
open PfcControl.Grid (senderState senderView)
open PfcControl.HostRole (Published publish_refines)

def observed {P : Type} (lookup : ClassRead P) (ctx : P)
    (parent : Event) (priority : U8) (full : Bool) (advance : Option DcqcnTransitionRecord)
    (before : RoceSenderView) (post : FlowGeneratorState) (a : RoceGenerator) (tick : qp.Tick)
    (out : SenderResult) : Prop :=
  if full then
    ∃ after due,
      let record := MechanismTransitionRecord.Roce (.Sender (senderRecord parent.key parent.target
        post.flow .Tick (tickPark tick) priority a tick.rate none tick.emission before after due))
      qp.Tick.record lookup tick parent parent.target post.flow post a before ctx = ok (.Ok record) ∧
      senderView after = out.state ∧ due.val = controllerDue a.controller ∧
        Published full advance (some record)
  else Published full advance none

theorem Paced.record {P : Type} (lookup : ClassRead P) (ctx : P)
    (parent : Event) (full : Bool) (advance : Option DcqcnTransitionRecord)
    (before : RoceSenderView) {g post : FlowGeneratorState} {r a : RoceGenerator}
    {next sourced count k v : U64} {priority : U8} {out : SenderResult} {tick : qp.Tick}
    (step : Paced g r next sourced parent.target count parent.key.time_ns priority out tick post a k v)
    (read : full = true → lookup.call_once ctx () = ok (.Ok priority)) :
    observed lookup ctx parent priority full advance before post a tick out := by
  unfold observed
  split
  · rename_i on
    obtain ⟨after, due, call, view, time⟩ :=
      tick_record_refines lookup ctx tick parent parent.target post.flow post a before priority
        (fun _ => read on) (by
          intro c hc
          rw [step.blocked] at hc
          split at hc
          · exact (Option.some.inj hc).symm
          · contradiction)
    exact ⟨after, due, call, view.trans step.view, time, publish_refines _ _ _⟩
  · exact publish_refines _ _ _

/-- Data placement and ordered timer calls at the same dispatch boundary.
No credit-only, window-blocked or exhausted tick allocates a data packet. -/
def Dispatch (parent : Event) (flow : FlowId) (tick : qp.Tick) (out : SenderResult) : Prop :=
  (∀ (seq : U64) (children : Children),
    qp.timers parent.target parent parent.payload tick.tick_ns tick.timer_ns seq children =
      emitAll parent parent.target parent.payload seq children (RoceSpec.children (pendingTick out.state)
        (tick.timer_ns.map UScalar.val))) ∧
    match tick.emission with
    | none => out.emission = none
    | some e => out.emission = some (emitted e) ∧
      qp.data flow parent.key.time_ns e = ok ⟨e.payload, flow, e.bytes, false,
        .RoceData ⟨e.psn, parent.key.time_ns, e.retransmission⟩⟩

theorem Paced.dispatch (parent : Event) {g post : FlowGeneratorState} {r a : RoceGenerator}
    {next sourced count k v : U64} {priority : U8} {out : SenderResult} {tick : qp.Tick}
    (step : Paced g r next sourced parent.target count parent.key.time_ns priority out tick post a k v) :
    Dispatch parent g.flow tick out := by
  constructor
  · intro seq children
    rw [timers_refines, step.pace]
  · rw [← step.packet]
    cases tick.emission
    · rfl
    · exact ⟨rfl, data_refines _ _ _⟩

end RoceProof
