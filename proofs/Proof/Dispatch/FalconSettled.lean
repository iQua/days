import Proof.Dispatch.FalconMaps
import Proof.Dispatch.Sizes
import Proof.Falcon.Holds

/-! # The deadline installed by `host::falcon::settle`

This calculation applies to every successful return, including after
restoring a sender. It does not require a reconstruction of its history. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open FalconProof (Replaces times_ne)
open CardProof (ran)
open Sizes

variable {g g' : image.FlowGeneratorState} {h : image.FalconHandle} {s : falcon.FalconSender}
  {now by_ stop : U64} {t : scalar.qp.Timers}

def clamped (now stop : Nat) (due : Option Nat) : Option Nat :=
  (due.map (max now)).filter (· ≤ stop)

/-- Once the cumulative acknowledgement covers the flow, the card stops the generator. -/
def FalconCovered (s : falcon.FalconSender) : Prop := s.packets ≤ s.window.base

theorem need_covered (s : falcon.FalconSender) :
    Holds (falcon.need s) (fun n => n = .Finished ↔ FalconCovered s) := by
  unfold falcon.need FalconCovered
  unwind
  all_goals simp_all

private theorem decision {flow : event.FlowId} {armed : Bool} {next : image.ScheduledEmission} {n : scalar.card.Need}
    {turn : Option U64} :
    Holds (scalar.card.decide scalar.host.falcon.settle.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64
      flow next armed n turn core.num.U64.MAX by_ stop)
      fun res => (next.status = .Finished → n = .Finished) →
        (res.2.1.status = .Finished ↔ n = .Finished) := by
  cases n <;> unfold scalar.card.decide <;> unwind
  all_goals simp_all

/-- The generator keeps its owner and token, and the return values describe exactly the change of arm. -/
structure FalconSettled (g : image.FlowGeneratorState) (h : image.FalconHandle) (s : falcon.FalconSender)
    (now stop : U64) (t : scalar.qp.Timers) (g' : image.FlowGeneratorState) (h' : image.FalconHandle) : Prop where
  flow : g'.flow = g.flow
  kind : g'.kind = .Falcon h'
  handle : h' = { h with timer_ns := h'.timer_ns, pacer_armed := h'.pacer_armed }
  finished : (Idle g → FalconCovered s) → (Idle g' ↔ FalconCovered s)
  replaces : Replaces h.timer_ns h'.timer_ns t
  due : ∃ d, falcon.due_ns s = ok d ∧ h'.timer_ns.map (·.val) = clamped now.val stop.val (d.map (·.val))

theorem FalconSettled.fixed {h' : image.FalconHandle} (step : FalconSettled g h s now stop t g' h') (kind : g.kind = .Falcon h) :
    fixedOf g' = fixedOf g := by
  simp only [fixedOf, step.kind, step.flow, kind]
  rw [step.handle]

theorem settled_of (order : now.val ≤ stop.val)
    (run : scalar.host.falcon.settle g h s now by_ stop = ok (.Ok t, g')) :
    ∃ h', FalconSettled g h s now stop t g' h' := by
  unfold scalar.host.falcon.settle at run
  obtain ⟨turn, _, run⟩ := ran run
  obtain ⟨n, need, run⟩ := ran run
  obtain ⟨⟨res, next, armed⟩, card, run⟩ := ran run
  have finish : (Idle g → FalconCovered s) → (next.status = .Finished ↔ FalconCovered s) := fun old =>
    (decision _ card (fun is => (need_covered s _ need).mpr (old is))).trans (need_covered s _ need)
  pass run as tick
  obtain ⟨done, _, run⟩ := ran run
  obtain ⟨left, _, run⟩ := ran run
  obtain ⟨o, asks, run⟩ := ran run
  obtain ⟨⟨se1, b1, due⟩, bounded, last⟩ := ran run
  have deadline : se1 = next ∧ due.map (·.val) = clamped now.val stop.val (o.map (·.val)) := by
    cases o with
    | none => cases CardProof.same bounded; exact ⟨rfl, rfl⟩
    | some d =>
      dsimp only at bounded
      split at bounded
      · cases CardProof.same bounded
        rename_i earlier
        have lt : d.val < now.val := earlier
        simp [clamped, Option.filter, max_eq_left lt.le, order]
      · rename_i later
        have le : now.val ≤ d.val := Nat.le_of_not_lt later
        split at bounded <;> rename_i within <;> simp only [bind_ok] at bounded <;> cases CardProof.same bounded
        · simp [clamped, Option.filter, max_eq_right le, show d.val ≤ stop.val from within]
        · simp [clamped, Option.filter, max_eq_right le, show ¬d.val ≤ stop.val from within]
  obtain ⟨rfl, deadline⟩ := deadline
  obtain ⟨moved, compared, last⟩ := ran last
  have moved_ : moved = decide (due ≠ h.timer_ns) := CardProof.same (compared.symm.trans (times_ne due h.timer_ns))
  subst moved_
  by_cases change : due = h.timer_ns
  · simp only [change, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at last
    cases CardProof.same last
    exact ⟨_, rfl, rfl, rfl, finish, ⟨by simp, by simp⟩, o, asks, change ▸ deadline⟩
  · simp only [ne_eq, change, not_false_eq_true, decide_true, ite_true] at last
    cases CardProof.same last
    exact ⟨_, rfl, rfl, rfl, finish, ⟨by simp [change], by simp [change]⟩, o, asks, deadline⟩

end DispatchProof.HostArm
