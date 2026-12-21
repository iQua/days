import Proof.Roce.HostFeedback
import Proof.Roce.HostTimeout

/-! Controller hypotheses propagate from one owner step to the next.
An echo may arm a pristine controller. No other transition can arm one
or return a live controller to the dormant state. -/

namespace RoceProof

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig)
open PfcControl.HostRole (Advanced)

variable {r a : RoceGenerator} {d : DcqcnController}

theorem Ready.rates (h : Ready r) :
    3 ≤ r.controller.config.minimum_rate_bps.val ∧
    r.controller.config.minimum_rate_bps.val ≤ r.controller.config.initial_rate_bps.val ∧
    r.controller.config.initial_rate_bps.val ≤ r.controller.config.maximum_rate_bps.val := by
  have valid := h.valid
  simp only [validConfig, cfg, Bool.and_eq_true] at valid
  grind only

theorem Ready.maximum (h : Ready r) : variableOk r := by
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

private theorem asleep (v : Config) (n : Nat) :
    materialize v (pristine v) n = (pristine v, {}) := by
  rw [materialize, dite_eq_left (Or.inr (Or.inl (by simp [pristine, increaseDue, decreaseDue])))]

theorem Ready.advance {e : Event} {id : FlowId} {full halt : Bool}
    {record : Option DcqcnTransitionRecord} (h : Ready r)
    (step : Advanced e id full halt r.controller d record)
    (cfg' : senderConfig a = senderConfig r) (ctrl : a.controller = d) : Ready a := by
  apply h.follows cfg' ctrl step.1
  all_goals
    let b := core.num.U64.saturating_add e.key.time_ns 1#u64
    have value := step.2.1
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

private theorem unchanged (v : Config) (s : State) (n : Nat) :
    (settle v s n).1.armed = s.armed := by
  unfold settle
  split
  · rfl
  · simp only [alphaThrough]
    split_ifs <;> exact armed_materialize _ _ _ _

private theorem activated (v : Config) (s : State) (n : Nat) :
    (onFeedback v s n).1.armed = true := by
  unfold onFeedback
  split
  · rfl
  · rename_i on
    have yes : s.armed = true := by simpa using on
    simp only [alphaThrough]
    split_ifs <;> exact (armed_materialize _ _ _ _).trans yes

theorem Acted.ready {g : FlowGeneratorState} {h : RoceAckHeader} {now : U64}
    {x y : DcqcnAdvance} {c : DcqcnController} (act : Acted g r h now x c d y)
    (valid : Ready r) (cfg' : senderConfig a = senderConfig r)
    (ctrl : a.controller = d) : Ready a := by
  have value : state d = (controlAt g r h now).1 := congrArg Prod.fst act.view
  simp only [controlAt, RoceSpec.control, disabled] at value
  apply valid.follows cfg' ctrl (act.fixed.trans act.prior.config) act.alpha
  · intro off
    have inactive : (state d).armed = false := off
    rw [value] at inactive ⊢
    split_ifs at inactive ⊢
    · exact valid.dormant inactive
    · rw [unchanged] at inactive
      rw [settle, ite_eq_left (by simp [inactive]), valid.dormant inactive]
    · rw [activated] at inactive
      contradiction
    · rw [armed_materialize] at inactive
      rw [valid.dormant inactive, asleep]
  · intro off
    change (state d).armed = false
    rw [value, ite_eq_left (Or.inl off)]
    exact valid.fixed off

end RoceProof
