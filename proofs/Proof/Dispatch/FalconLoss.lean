import Proof.Dispatch.FalconSettled

/-! # State that even a restored Falcon sender keeps on loss

Loss may change the controller, the departure tree and the counts in the
window. It does not acknowledge a byte, advance the sent frontier, or
change the stream described by the handle. These facts apply before any
history of a restored sender is supplied. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime Sizes

abbrev streamOf (c : image.SwiftGenerator) := (c.mtu_bytes, c.total_bytes)
abbrev spanOf (w : falcon_window.FalconWindow) := (w.base, w.next)
abbrev limitsOf (s : falcon.FalconSender) := (streamOf s.control, spanOf s.window, s.packets)

variable {s s' : falcon.FalconSender} {now : U64} {c : falcon.Cause} {limit atNs delay : U64}

private theorem repeat_stream {q : image.SwiftGenerator} {n : U64} :
    Holds (falcon_cc.on_repeat q n now) (fun q' => streamOf q' = streamOf q) := by
  unfold falcon_cc.on_repeat
  unwind
  all_goals rfl

private theorem lost_span {w : falcon_window.FalconWindow} {p : U64} {b : Bool} :
    Holds (falcon_window.lose_packet w p b) (fun out => spanOf out.2 = spanOf w) := by
  unfold falcon_window.lose_packet
  unwind
  all_goals rfl

private theorem lose_loop_keeps (bound limit now : U64) :
    ∀ q w b cause fromNs, Holds (falcon.lose_loop bound q w b cause limit now fromNs)
      fun x => (streamOf x.1, spanOf x.2.1) = (streamOf q, spanOf w) := by
  refine falcon.lose_loop.fixpoint_induct bound limit now
    (fun loop => ∀ q w b cause fromNs, Holds (loop q w b cause fromNs)
      fun x => (streamOf x.1, spanOf x.2.1) = (streamOf q, spanOf w)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih q w b cause fromNs
    refine Holds.bind fun found _ => ?_
    cases found with
    | none => exact Holds.pure rfl
    | some psn =>
    cases cause
    all_goals
      refine Holds.bind fun lost took => Holds.pair (Holds.bind fun q' ctrl => Holds.bind fun next _ => ?_)
      rw [← lost_span _ took, ← repeat_stream _ ctrl]
      exact ih _ _ _ _ _

theorem lose_keeps : Holds (falcon.lose s c limit atNs now) fun s' => limitsOf s' = limitsOf s := by
  unfold falcon.lose
  unwind
  all_goals first
    | rfl
    | exact congrArg (fun p => (p.1, p.2, s.packets)) (lose_loop_keeps _ _ _ _ _ _ _ _ _ ‹_›)

theorem overdue_keeps : Holds (falcon.lose_overdue s c limit atNs delay now) fun s' => limitsOf s' = limitsOf s := by
  unfold falcon.lose_overdue
  split
  · exact Holds.bind fun _ _ => Holds.bind fun _ _ => lose_keeps
  · exact Holds.pure rfl

theorem timer_keeps (run : falcon.on_timer s now = ok s') : limitsOf s' = limitsOf s := by
  unfold falcon.on_timer at run
  obtain ⟨_, _, run⟩ := CardProof.ran run
  split at run
  · cases CardProof.same run; rfl
  obtain ⟨_, _, run⟩ := CardProof.ran run
  obtain ⟨_, _, run⟩ := CardProof.ran run
  obtain ⟨_, early, run⟩ := CardProof.ran run
  obtain ⟨s₂, timed, run⟩ := CardProof.ran run
  have same := (overdue_keeps _ timed).trans (overdue_keeps _ early)
  split at run
  · obtain ⟨_, _, run⟩ := CardProof.ran run
    obtain ⟨s₃, probed, run⟩ := CardProof.ran run
    cases CardProof.same run
    exact (lose_keeps _ probed).trans same
  · cases CardProof.same run
    exact same

theorem timer_covered (run : falcon.on_timer s now = ok s') : FalconCovered s → FalconCovered s' := by
  obtain ⟨_, both⟩ := Prod.mk.inj (timer_keeps run)
  obtain ⟨edges, count⟩ := Prod.mk.inj both
  unfold FalconCovered
  rw [count, (Prod.mk.inj edges).1]
  exact id

end DispatchProof.HostArm
