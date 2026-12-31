import Proof.Dispatch.FalconBoundedFrame

/-! # A deadline before saturation

These are the comparisons of the executable timer code. There is no
upper bound assumed on a saved RTO, RACK delay or probe interval. -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

variable {s s' : falcon.FalconSender} {d : Option U64} {t : Nat}

def By (d : Option U64) (t : Nat) : Prop := ∃ n ∈ d, n.val ≤ t

def ProbeBy (s : falcon.FalconSender) (t : Nat) : Prop :=
  s.config.recovery = .RackTlp ∧ s.control.has_sample = true ∧ s.probed = false ∧
    s.window.base.val < s.window.next.val ∧ s.last_activity_ns.val + s.tlp_pto_ns.val ≤ t

def RackBy (s : falcon.FalconSender) (e : U64) (t : Nat) : Prop :=
  s.window.base.val < s.rack_limit.val ∧ e.val ≤ s.rack_sent_ns.val ∧
    ∃ c, earliest_departure_below s.window s.rack_limit = ok c ∧
      c.val ≤ s.rack_sent_ns.val ∧ c.val + s.rack_rto_ns.val ≤ t

def FlyingBy (s : falcon.FalconSender) (t : Nat) : Prop :=
  ∃ e, earliest_departure s.window = ok e ∧ e.val < never ∧
    (e.val + s.control.rto_ns.val ≤ t ∨ RackBy s e t)

private theorem sat {a b : U64} (finite : t < never) :
    (core.num.U64.saturating_add a b).val ≤ t ↔ a.val + b.val ≤ t := by
  rw [sat_add]; omega

theorem probe_by (finite : t < never) (run : falcon.probe_due_ns s = ok d) :
    By d t ↔ ProbeBy s t := by
  unfold falcon.probe_due_ns at run
  cases is : s.config.recovery <;> rw [is] at run
  case Distance => simp only [bind_ok, Bool.false_eq_true, ite_false] at run; cases same run; simp [By, ProbeBy, is]
  case RackTlp =>
    simp only [bind_ok, ite_true, lift] at run
    split at run
    case isFalse off => cases same run; simp [By, ProbeBy, is, off]
    rename_i sample
    split at run
    · rename_i seen; cases same run; simp [By, ProbeBy, is, seen]
    rename_i off
    split at run
    · rename_i lt; cases same run
      simp [By, ProbeBy, is, sample, off, show s.window.base.val < s.window.next.val from lt, TcpSpec.sat, TcpSpec.word]
      unfold never at finite; omega
    · rename_i ge; cases same run
      simp [By, ProbeBy, is, show ¬s.window.base.val < s.window.next.val from ge]

private theorem earlier {a b n : U64} (take : (if b < a then ok b else ok a : Result U64) = ok n) :
    n.val ≤ t ↔ a.val ≤ t ∨ b.val ≤ t := by
  split at take <;> cases same take <;> scalar_tac

private theorem selected {x n : U64} {o : Option U64}
    (take : (match o with
      | none => ok x
      | some b => if b < x then ok b else ok x : Result U64) = ok n) :
    n.val ≤ t ↔ x.val ≤ t ∨ By o t := by
  cases o with
  | none => cases same take; simp [By]
  | some b => simpa [By] using earlier (t := t) (a := x) (b := b) take

private theorem rack {e n : U64} (finite : t < never)
    (run : (if s.window.base < s.rack_limit then
      if e ≤ s.rack_sent_ns then do
        let c ← earliest_departure_below s.window s.rack_limit
        if c ≤ s.rack_sent_ns then
          let r := core.num.U64.saturating_add c s.rack_rto_ns
          if r < core.num.U64.saturating_add e s.control.rto_ns then ok r
          else ok (core.num.U64.saturating_add e s.control.rto_ns)
        else ok (core.num.U64.saturating_add e s.control.rto_ns)
      else ok (core.num.U64.saturating_add e s.control.rto_ns)
    else ok (core.num.U64.saturating_add e s.control.rto_ns) : Result U64) = ok n) :
    n.val ≤ t ↔ e.val + s.control.rto_ns.val ≤ t ∨ RackBy s e t := by
  split at run
  case isFalse no => cases same run; rw [sat finite]; simp [RackBy, show ¬s.window.base.val < s.rack_limit.val from no]
  rename_i inRange
  split at run
  case isFalse no => cases same run; rw [sat finite]; simp [RackBy, show ¬e.val ≤ s.rack_sent_ns.val from no]
  rename_i qualifies
  obtain ⟨c, access, run⟩ := ran run
  simp only [RackBy, access, show s.window.base.val < s.rack_limit.val from inRange,
    show e.val ≤ s.rack_sent_ns.val from qualifies, ok.injEq, exists_eq_left', true_and]
  split at run
  · rename_i yes
    rw [earlier run, sat finite, sat finite, and_iff_right (show c.val ≤ s.rack_sent_ns.val from yes)]
  · rename_i no; cases same run
    rw [sat finite]; simp [show ¬c.val ≤ s.rack_sent_ns.val from no]

theorem due_by (finite : t < never) (step : falcon.due_ns s = ok d) :
    By d t ↔ s.failed = false ∧ (FlyingBy s t ∨ ProbeBy s t) := by
  unfold falcon.due_ns at step
  split at step
  · rename_i yes; cases same step; simp [By, yes]
  rename_i active
  obtain ⟨e, earliest, step⟩ := ran step
  obtain ⟨⟨q, w, first⟩, flight, step⟩ := ran step
  have ⟨qeq, weq, time⟩ : q = s.control ∧ w = s.window ∧ (first.val ≤ t ↔ FlyingBy s t) := by
    simp only [FlyingBy, earliest, ok.injEq, exists_eq_left']
    split at flight
    · rename_i on
      have lt : e.val < never := by
        have upper : e.val < 2 ^ 64 := e.hBounds
        have ne : e.val ≠ never := by
          intro eq
          have same' := UScalar.eq_of_val_eq (show e.val = NOT_IN_FLIGHT.val from eq.trans not_in_flight_val.symm)
          simp [same'] at on
        unfold never at ne ⊢; omega
      simp only [lift, bind_ok] at flight
      obtain ⟨_, limit, flight⟩ := ran flight
      cases same flight
      exact ⟨rfl, rfl, (rack (s := s) (e := e) finite limit).trans (and_iff_right lt).symm⟩
    · rename_i off; cases same flight
      have eq : e = NOT_IN_FLIGHT := UScalar.eq_of_val_eq (by simpa using off)
      have too : ¬(core.num.U64.MAX).val ≤ t := Nat.not_le_of_gt finite
      exact ⟨rfl, rfl, by rw [iff_false_intro too, eq, not_in_flight_val]; simp [never]⟩
  subst q w
  obtain ⟨o, probe, step⟩ := ran step
  obtain ⟨n, take, step⟩ := ran step
  have bounds := (selected (t := t) (x := first) (o := o) take).trans (or_congr time (probe_by (s := s) finite probe))
  rw [← bounds]
  split at step
  · rename_i last; cases same step
    have too : ¬n.val ≤ t := by rw [last]; exact Nat.not_le_of_gt finite
    simp [By, too]
  · cases same step; simp [By, active]

end DispatchProof.Window
