import Proof.Dcqcn.Transitions
import Proof.Dcqcn.Wrapper
import Proof.Roce.Settle

/-!
# The rate of a sender between and during its steps

A sender with DCQCN has a controller, whose timers run on their own. A step brings it up to the present: a tick, a frame and a
timeout include the timers of their own ns (phase one), a reply does not. A sender without congestion control has a controller
that never does anything. All of this holds for Go-back-N and for selective recovery.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn

variable {r a : RoceGenerator} {d : DcqcnController}

/-- Whether the sender uses DCQCN. -/
def enabled (r : RoceGenerator) : Bool := decide ((senderConfig r).congestionControl = .dcqcn)

/-- What the validator checks of a controller. It holds after every step. -/
structure Ready (r : RoceGenerator) : Prop where
  valid : validConfig (cfg r.controller.config) = true
  alpha : r.controller.alpha_q63.val ≤ alphaOne
  dormant : r.controller.armed = false → state r.controller = pristine (cfg r.controller.config)
  fixed : enabled r = false → r.controller.armed = false

theorem Ready.rates (h : Ready r) :
    3 ≤ r.controller.config.minimum_rate_bps.val ∧
    r.controller.config.minimum_rate_bps.val ≤ r.controller.config.initial_rate_bps.val ∧
    r.controller.config.initial_rate_bps.val ≤ r.controller.config.maximum_rate_bps.val := by
  have valid := h.valid
  simp only [validConfig, cfg, Bool.and_eq_true] at valid
  grind only

theorem Ready.scaled (h : Ready r) : Scaled r := by
  obtain ⟨min, lower, upper⟩ := h.rates
  intro _
  omega

theorem Ready.follows (h : Ready r) (cfg' : senderConfig a = senderConfig r)
    (ctrl : a.controller = d) (same : d.config = r.controller.config)
    (alpha : d.alpha_q63.val ≤ alphaOne)
    (dormant : d.armed = false → state d = pristine (cfg r.controller.config))
    (fixed : enabled r = false → d.armed = false) : Ready a := by
  have mode : enabled a = enabled r := by simp only [enabled, cfg']
  constructor
  · rw [ctrl, same]; exact h.valid
  · rw [ctrl]; exact alpha
  · rw [ctrl, same]; exact dormant
  · rw [ctrl, mode]; exact fixed

/-- Rate steps change neither the armed flag nor the feedback phase. -/
theorem armed_materialize (v : Config) (s : State) (b : Nat) (k : Counts) :
    (materialize v s b k).1.armed = s.armed := by
  fun_induction materialize v s b k
  · rfl
  · rename_i ih
    exact ih
  · rename_i t ih
    rw [ih]
    simp only [decreaseCheck, t, alphaThrough]
    split <;> rfl

theorem asleep (v : Config) (n : Nat) : materialize v (pristine v) n = (pristine v, {}) := by
  rw [materialize, dite_eq_left (Or.inr (Or.inl (by simp [pristine, increaseDue, decreaseDue])))]

/-- **Phase one.** The controller runs all its timers up to and including the present, unless it is frozen. If its rate has
changed or may have changed, a full trace gets one row. The clock saturates at its last ns. -/
structure Advanced (parent : Event) (id : FlowId) (full frozen : Bool)
    (old current : DcqcnController) (row : Option DcqcnTransitionRecord) : Prop where
  config : current.config = old.config
  state_ : state current = (if frozen then (state old, {}) else
    materialize (cfg old.config) (state old) (later parent.key.time_ns.val 1)).1
  row : let applied := if frozen then (state old, {}) else
      materialize (cfg old.config) (state old) (later parent.key.time_ns.val 1)
    if full ∧ 0 < applied.2.increaseFires + applied.2.decreaseCuts then
      ∃ (b : U64) (a : DcqcnAdvance), b.val = later parent.key.time_ns.val 1 ∧ counts a = applied.2 ∧
        row = some ⟨parent.key, parent.target, id, .Advance, b, a, false, old, current⟩
    else row = none

/-- `pfc::host::phase_one` -/
theorem phase_one_spec {parent : Event} {id : FlowId} {full frozen : Bool} {row : Option DcqcnTransitionRecord}
    (ready : Ready r) (run : scalar.pfc.host.phase_one parent id full frozen r.controller = ok (row, d)) :
    Advanced parent id full frozen r.controller d row := by
  let bound := core.num.U64.saturating_add parent.key.time_ns 1#u64
  have number : bound.val = later parent.key.time_ns.val 1 := sat_val _ _
  have h := materialize_host r.controller frozen bound (fun _ _ => ⟨ready.valid, ready.alpha⟩)
  simp only [scalar.pfc.host.phase_one, lift, bind_ok] at run
  split at h
  · rename_i skipped
    have call : scalar.dcqcn_materialize r.controller frozen
        (core.num.U64.saturating_add parent.key.time_ns 1#u64) = ok (none, r.controller) := h
    simp only [call, bind_ok] at run
    cases CardProof.same run
    rcases skipped with rfl | early
    · exact ⟨rfl, by simp, by simp⟩
    · have quiet : materialize (cfg r.controller.config) (state r.controller) (later parent.key.time_ns.val 1) =
          (state r.controller, {}) := by
        rw [← number]
        unfold due at early
        rw [materialize, dite_eq_left (Or.inl early)]
      exact ⟨rfl, by simp [quiet], by simp [quiet]⟩
  · rename_i applied
    obtain ⟨a, c, call, fixed, result, action, _, _⟩ := h
    have active := Bool.eq_false_iff.mpr (not_or.mp applied).1
    have changed := action
    rw [applied_rate_change_refines, ok.injEq, decide_eq_true_eq] at changed
    have call' : scalar.dcqcn_materialize r.controller frozen
        (core.num.U64.saturating_add parent.key.time_ns 1#u64) = ok (some (r.controller, a), c) := call
    simp only [call', bind_ok, uncurry, action] at run
    rw [number] at result
    cases full
    · simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases CardProof.same run
      exact ⟨fixed, by simp [active, ← result], by simp⟩
    · simp only [↓reduceIte, scalar.dcqcn_record, bind_ok] at run
      cases CardProof.same run
      refine ⟨fixed, by simp [active, ← result], ?_⟩
      simp only [active, Bool.false_eq_true, ↓reduceIte, ← result, changed, and_true]
      exact ⟨bound, a, number, rfl, rfl⟩

theorem Ready.advance {e : Event} {id : FlowId} {full halt : Bool}
    {record : Option DcqcnTransitionRecord} (h : Ready r)
    (step : Advanced e id full halt r.controller d record)
    (cfg' : senderConfig a = senderConfig r) (ctrl : a.controller = d) : Ready a := by
  apply h.follows cfg' ctrl step.config
  all_goals
    let b := core.num.U64.saturating_add e.key.time_ns 1#u64
    have value := step.state_
    rw [← show b.val = later e.key.time_ns.val 1 from sat_val _ _] at value
  · change (state d).alphaQ63 ≤ alphaOne
    rw [value]
    split
    · exact h.alpha
    · obtain ⟨_, c, _, _, alpha, result⟩ := materialize_refines r.controller b h.valid h.alpha
      rw [← result]
      exact alpha
  · intro off
    have inactive : (state d).armed = false := off
    rw [value] at inactive ⊢
    split_ifs at inactive ⊢
    · exact h.dormant inactive
    · rw [armed_materialize] at inactive
      rw [h.dormant inactive, asleep]
  · intro off
    change (state d).armed = false
    rw [value]
    split
    · exact h.fixed off
    · rw [armed_materialize]; exact h.fixed off

/-- A sender with a new controller of the same configuration. -/
theorem config_same (r : RoceGenerator) (d : DcqcnController) (armed : Bool) (fixed : d.config = r.controller.config) :
    senderConfig { r with controller := d, pacer_armed := armed } = senderConfig r := by
  simp [senderConfig, fixed]

end RoceProof
