import Proof.DcqcnHost.Transitions
import Proof.DcqcnHost.Image

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

/-- Model just the two calls and three additions in Scalar's combined
    transitions. The caller can read the intermediate state in between. -/
def afterMaterialize (s : DcqcnController) (b : U64)
    (op : DcqcnController → U64 → Result (DcqcnAdvance × DcqcnController)) :
    Result (DcqcnAdvance × DcqcnController) := do
  let (a, p) ← s.materialize b
  let (z, r) ← op p b
  let alpha ← a.alpha_ticks + z.alpha_ticks
  let inc ← a.increase_fires + z.increase_fires
  let dec ← a.decrease_cuts + z.decrease_cuts
  ok (⟨alpha, inc, dec⟩, r)

private theorem same_controller {s t : DcqcnController} (hc : s.config = t.config)
    (he : state s = state t) : s = t := by
  cases s; cases t
  simp only [state, State.mk.injEq] at he
  simp only [DcqcnController.mk.injEq, UScalar.eq_equiv]
  exact ⟨hc, he⟩

private theorem sum_eq {x y z : U64} (h : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨r, hr, hv⟩ := add64 (x := x) (y := y) (h.le.trans (u64_le z))
  rw [hr, UScalar.eq_imp _ _ (hv.trans h)]

/-- If the reference combines the counts, the single-call result supplies
    witnesses that each addition is in range. -/
private theorem combine {s p : DcqcnController} {a : DcqcnAdvance} {b : U64}
    {op : DcqcnController → U64 → Result (DcqcnAdvance × DcqcnController)}
    {direct rest : State × Counts}
    (hp : s.materialize b = ok (a, p)) (hc : p.config = s.config)
    (hd : Refines s (op s b) direct) (hr : Refines p (op p b) rest)
    (he : (rest.1, (counts a).add rest.2) = direct) :
    afterMaterialize s b op = op s b := by
  obtain ⟨d, t, hdt, htc, _, hde⟩ := hd
  obtain ⟨z, r, hzr, hrc, _, hre⟩ := hr
  rw [← hre, ← hde] at he
  obtain ⟨hs, hsum⟩ := Prod.mk.inj he
  have hrt := same_controller ((hrc.trans hc).trans htc.symm) hs
  simp only [Counts.add, counts, Counts.mk.injEq] at hsum
  obtain ⟨h1, h2, h3⟩ := hsum
  simp [afterMaterialize, hp, hzr, sum_eq h1, sum_eq h2, sum_eq h3, hrt, hdt]

private theorem ref_same_bound (c : Config) (s p : State) (a : Counts) (b : Nat)
    (hb : b ≤ maxU64) (hc : validConfig c = true) (hvalid : validState c s = true)
    (hm : (p, a) = materialize c s b) (hstop : b ≤ min (increaseDue p) (decreaseDue p)) :
    ((onFeedback c p b).1, a.add (onFeedback c p b).2) = onFeedback c s b ∧
    ((settle c p b).1, a.add (settle c p b).2) = settle c s b := by
  have hp : p.armed = s.armed := by
    have h := (materialize_valid b {} hc hvalid).2
    rw [← hm] at h
    exact h
  have hdone : materialize c p b = (p, {}) := by
    rw [materialize.eq_1, dite_eq_left (Or.inl hstop)]
  by_cases h : s.armed = true
  · simp [onFeedback, settle, hp, h, ← hm, hdone, Counts.add]
  · simp only [validState, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hvalid
    have hpr : s = pristine c := hvalid.2.resolve_left h
    have hskip : b ≤ min (increaseDue s) (decreaseDue s) := by
      simp [hpr, pristine, increaseDue, decreaseDue, hb]
    rw [materialize.eq_1, dite_eq_left (Or.inl hskip)] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    simp [Counts.add]

private theorem valid_alpha {s : DcqcnController}
    (h : validState (cfg s.config) (state s) = true) : s.alpha_q63.val ≤ alphaOne := by
  change (state s).alphaQ63 ≤ alphaOne
  simp only [validState, Bool.and_eq_true, decide_eq_true_eq] at h
  grind only

/-- Two calls at one bound, including the checked word sums, give exactly
    the return value and final controller of the direct call. An unarmed
    input must be pristine here, as required by the image validator. -/
theorem same_bound (s : DcqcnController) (b : U64)
    (hv : validConfig (cfg s.config) = true) (hs : validState (cfg s.config) (state s) = true) :
    afterMaterialize s b DcqcnController.on_feedback = s.on_feedback b ∧
    afterMaterialize s b DcqcnController.settle = s.settle b := by
  have ha := valid_alpha hs
  obtain ⟨a, p, hmp, hc, he, hα, _, hstop⟩ := materialize_spec s b hv ha
  obtain ⟨hf, hz⟩ := ref_same_bound _ _ _ _ _ (u64_le b) hv hs he hstop
  have hpv : validConfig (cfg p.config) = true := hc ▸ hv
  constructor
  · apply combine hmp hc (on_feedback_refines s b hv ha) (on_feedback_refines p b hpv hα)
    rw [hc]; exact hf
  · apply combine hmp hc (settle_refines s b hv ha) (settle_refines p b hpv hα)
    rw [hc]; exact hz

/-- The caller supplies the method and its bound. Scheduling and dispatch
    remain the caller's responsibility. -/
inductive Method where
  | feedback
  | materialize
  | settle

def Method.run (m : Method) (s : DcqcnController) (b : U64) :=
  match m with
  | .feedback => s.on_feedback b
  | .materialize => s.materialize b
  | .settle => s.settle b

def Method.expected (m : Method) (s : DcqcnController) (b : U64) :=
  match m with
  | .feedback => onFeedback (cfg s.config) (state s) b.val
  | .materialize => LeanGuard.Days.Dcqcn.materialize (cfg s.config) (state s) b.val
  | .settle => LeanGuard.Days.Dcqcn.settle (cfg s.config) (state s) b.val

/-- At every prefix we get a successful call, exactly the reference state
    and counts, and a valid controller for the next call. -/
def CallsAgree (s : DcqcnController) : List (Method × U64) → Prop
  | [] => True
  | (m, b) :: rest =>
    ∃ a t, m.run s b = ok (a, t) ∧ t.config = s.config ∧
      (state t, counts a) = m.expected s b ∧ imageAccepted t ∧ CallsAgree t rest

theorem calls_agree (s : DcqcnController) (calls : List (Method × U64)) (hs : imageAccepted s) :
    CallsAgree s calls := by
  induction calls generalizing s with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨m, b⟩ := x
    obtain ⟨hc, hv⟩ := (image_accepted_iff s).mp hs
    have ha := valid_alpha hv
    have step : Refines s (m.run s b) (m.expected s b) ∧
        validState (cfg s.config) (m.expected s b).1 = true := by
      obtain ⟨hmat, hfb, hset⟩ := successors_valid b.val hc hv
      cases m with
      | feedback => exact ⟨on_feedback_refines s b hc ha, hfb⟩
      | materialize => exact ⟨materialize_refines s b hc ha, hmat⟩
      | settle => exact ⟨settle_refines s b hc ha, hset⟩
    obtain ⟨⟨a, t, hr, ht, _, he⟩, hvalid⟩ := step
    have hadmit : imageAccepted t := by
      rw [image_accepted_iff, ht]
      rw [← he] at hvalid
      exact ⟨hc, hvalid⟩
    exact ⟨a, t, hr, ht, he, hadmit, ih t hadmit⟩

end DcqcnHostProof
