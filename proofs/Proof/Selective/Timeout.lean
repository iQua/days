import Proof.Selective.Ack

/-!
# The timeout of a sender with selective recovery

`selective::timeout` is `onTimeout` of the specification, together with `control` for the rate. The controller comes first in a ns:
the timers of the rate at the time of the timeout count before it, also when the timeout ends the sender.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce RustTime.dcqcn SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate enabled prior_refines action_refines Combined)
open CardProof (ran)
open DcqcnProof (counts)
open LeanGuard.Days.Dcqcn (later)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}

/-- **What a timeout does.** `k` counts the timers of the controller, up to and including the time of the timeout. -/
structure Expires (node : NodeId) (parent : Event) (flow : FlowId) (priority : U8) (full : Bool) (stop : U64)
    (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (out : scalar.selective.SelectiveTimeoutResult)
    (g' : FlowGeneratorState) (r' : RoceGenerator) (s' : RoceSelectiveSenderState) (bound : U64) (k : DcqcnAdvance) : Prop where
  upto : bound.val = later parent.key.time_ns.val 1
  step : onClock (onTimeout (conf r s) (rate r') parent.key.time_ns.val stop.val s.timer_generation.val
    (selectiveSenderState g r s)) =
    (selectiveSenderState g' r' s', ⟨none, out.timer_ns.map (·.val)⟩)
  reacts : Reacts g r s false bound out.tick_ns g' r' s' k
  line : out.dcqcn = controlRow parent.key node flow full false (finishes r s s') bound r.controller r'.controller k
  row : Rowed full out.record fun x => Shows x parent.key node flow .Timeout priority g r s g' r' s' none none none none none

/-- The timer of a timeout counts only if it is the last one that the sender has set. -/
def Live (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (parent : Event) : Prop :=
  liveTimeout (selectiveSenderState g r s) parent.key.time_ns.val s.timer_generation.val = true ∧ r.pacing_timer_payload = parent.payload

/-- A pair without NSCC has no controller to tell. -/
theorem timed_out_none (total : U64) (s : RoceSelectiveSenderState) (waiting : U64) :
    scalar.selective.timed_out none total s waiting = ok (none, fun _ => none) := rfl

/-- **`selective::timeout` is `onTimeout`**, with `control` for the rate, and the sender stands. Any other timer of a timeout changes
nothing. The pair has no NSCC. -/
theorem timeout_spec {node : NodeId} {parent : Event} {flow : FlowId} {priority : U8} {stop : U64} {full : Bool}
    {out : Option scalar.selective.SelectiveTimeoutResult} {control : Option nscc.NsccSender} (stands : Stands g r s)
    (run : scalar.selective.timeout g r s none node parent flow priority stop full = ok (.Ok out, g', r', s', control)) :
    control = none ∧ match out with
    | none => ¬Live g r s parent ∧ g' = g ∧ r' = r ∧ s' = s
    | some out => Live g r s parent ∧ Stands g' r' s' ∧ ∃ bound k, Expires node parent flow priority full stop g r s out g' r' s' bound k := by
  unfold scalar.selective.timeout at run
  rw [live_selective_timeout_refines (g := g), bind_ok] at run
  split at run
  case isFalse dead =>
    cases CardProof.same run
    exact ⟨rfl, fun h => dead (by simp [h.1, h.2]), rfl, rfl, rfl⟩
  rename_i live
  have live : Live g r s parent := by
    rw [Bool.and_eq_true, decide_eq_true_eq] at live
    exact live
  have facts := live.1
  simp only [liveTimeout, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at facts
  obtain ⟨⟨⟨up, out'⟩, -⟩, -⟩ := facts
  have up : s.exhausted = false := up
  have out' : s.una_ord.val < s.high_ord.val := out'
  have start : ended r s = false := ended_off.mpr ⟨by have := stands.inv.facts.high; omega, up⟩
  obtain ⟨before, seen, run⟩ := ran run
  have seen := seen_spec stands seen
  obtain ⟨bound, next, run⟩ := ran run
  have next : bound.val = later parent.key.time_ns.val 1 := by
    cases CardProof.same next
    exact DcqcnProof.sat_val _ _
  -- the controller up to the end of this ns
  obtain ⟨⟨o, c'⟩, first, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨x', counting, run⟩ := ran run
  -- the timeout
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨res, r₁, s₁⟩, expired, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => simp at run
  | Ok u =>
  dsimp only at run
  rw [timed_out_none] at run
  simp only [bind_ok, uncurry_apply_pair] at run
  obtain ⟨a₀, c₀, prior₀⟩ := prior_refines (ended r s) r bound stands.ready
  obtain ⟨rfl, rfl⟩ := prior_same prior₀ (start ▸ first) counting
  have inv₀ : SenderInv g { r with controller := c' } s :=
    facts_iff.mpr {stands.inv.facts with rate := by rw [prior₀.config]; exact stands.inv.facts.rate}
  obtain ⟨state, inv, cursor, same, gone, una⟩ := timeout_applied minAckSizeBytes inv₀ up out' expired
  have off : cuts r s s₁ false = false := by simp [cuts]
  obtain ⟨x, c, d, k, acted⟩ := action_refines r (ended r s) (finishes r s s₁) (cuts r s s₁ false) bound
    stands.ready finishes_live cuts_live
  obtain ⟨rfl, rfl⟩ := prior_same acted.prior (start ▸ first) counting
  obtain ⟨e, y, ends, feeds⟩ := action_calls acted.action finishes_apart
  simp only [off, Bool.false_eq_true, ite_false] at feeds
  obtain ⟨rfl, rfl⟩ := feeds
  have ctrl₁ : r₁.controller = c' := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have mode₁ : enabled r₁ = enabled r := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]; rfl
  have crossing : (u.exhausted_now && enabled r) = finishes r s s₁ := by
    have short : ¬totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s₁.una_ord.val := by
      rw [una]; exact Nat.not_le.mpr (ended_off.mp start).1
    rw [← gone, finishes, start]
    simp [ended, short]
  obtain ⟨⟨dc, x₂, froze⟩, step, run⟩ := ran run
  have step : d = dc ∧ x₂ = k ∧ froze = finishes r s s₁ := by
    rw [← crossing] at ends ⊢
    cases over : u.exhausted_now <;> simp only [over, Bool.false_eq_true, ite_true, ite_false, Bool.false_and, Bool.true_and] at ends step ⊢
    · cases CardProof.same step
      exact ⟨by rw [ends.1, ← ctrl₁], ends.2.symm, rfl⟩
    · rw [uses_dcqcn, mode₁] at step
      simp only [bind_ok] at step
      cases on : enabled r <;> simp only [on, Bool.false_eq_true, ite_true, ite_false, bind_ok, uncurry_apply_pair] at ends step
      · cases CardProof.same step
        exact ⟨by rw [ends.1, ← ctrl₁], ends.2.symm, rfl⟩
      · obtain ⟨b, call, one, two, three, -⟩ := ends
        simp only [ctrl₁, call, bind_ok, uncurry_apply_pair, one, two, three] at step
        cases CardProof.same step
        exact ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  -- the row of the controller
  obtain ⟨line, step, run⟩ := ran run
  have step : line = controlRow parent.key node flow full false (finishes r s s₁) bound
      r.controller d x₂ := by
    unfold controlRow
    simp only [scalar.dcqcn_record, bind_ok, DcqcnProof.applied_rate_change_refines] at step
    cases full
    · cases CardProof.same step
      simp
    · cases done : finishes r s s₁ <;>
        by_cases some_ : 0 < (counts x₂).increaseFires + (counts x₂).decreaseCuts <;>
        simp only [done, some_, ite_true, Bool.false_eq_true, ite_false, decide_true, decide_false] at step <;>
        cases CardProof.same step <;> simp [some_]
  subst step
  -- the next turn
  obtain ⟨⟨res, g₂, r₄, k₂⟩, decided, rest⟩ := ran run
  simp only [uncurry_apply_pair] at rest
  pass rest as found
  obtain ⟨-, stands', here, after, reacts⟩ := reacted_spec stands inv cursor same (by rw [una]) acted decided
  -- the row of the sender
  have result : control = none ∧ ∃ q, out = some q ∧ q.timer_ns = u.armed_deadline_ns ∧ q.tick_ns = found ∧
      q.dcqcn = controlRow parent.key node flow full false (finishes r s s₁) bound r.controller d x₂ ∧
      g' = g₂ ∧ r' = r₄ ∧ s' = s₁ ∧
      Rowed full q.record fun x => Shows x parent.key node flow .Timeout priority g r s g₂ r₄ s₁ none none none none none := by
    cases full <;> simp only [Bool.false_eq_true, ite_true, ite_false] at seen
    · subst seen
      cases CardProof.same rest
      exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨v, rfl, view⟩ := seen
      obtain ⟨w, made, rest⟩ := ran rest
      obtain ⟨m, wrote, rest⟩ := ran rest
      cases CardProof.same rest
      refine ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      obtain ⟨x, rfl, shows⟩ := written_spec (row := m) stands' view (by rw [made, bind_ok]; exact wrote)
      exact ⟨x, rfl, shows⟩
  obtain ⟨away, q, rfl, timer, tick, line, rfl, rfl, rfl, row⟩ := result
  refine ⟨away, live, stands', bound, x₂, ⟨next, ?_, by rw [tick]; exact reacts, by rw [here]; exact line, row⟩⟩
  have same : conf r s = conf { r with controller := c' } s := by
    simp [conf, selectiveConfig, senderConfig, prior₀.config]
  have state := state.trans (congrArg (fun q =>
    onClock (applyTimeout q parent.key.time_ns.val (selectiveSenderState g r s))) same.symm)
  rw [onTimeout, ite_eq_left live.1, clock_settle, ← state, after, timer]
  rfl

end SelectiveProof
