import Proof.Nscc.Reply
import Proof.Selective.Timeout

/-!
# The timeout of a sender with NSCC

`selective::timeout` is `NsccSpec.timeout`. The controller takes each packet for lost that now newly waits to be sent again.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image
open SelectiveSpec (SelectiveSenderState minAckSizeBytes liveTimeout totalPackets)
open SelectiveProof (selectiveSenderState conf Moved applied uses_dcqcn Live)
open RoceProof (enabled)
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}
  {n : nscc.NsccSender} {bytes budget : Nat} {q : NsccSpec.Sender}

theorem timeout_config {n n' : nscc.NsccSender} {total before : U64} (run : nscc.NsccSender.timeout n total s before = ok n') :
    n'.config = n.config := by
  unfold nscc.NsccSender.timeout at run
  iterate 3 obtain ⟨_, -, run⟩ := ran run
  cases CardProof.same run; rfl

/-- The bytes that a timeout adds to the budget: those of the packets that did not wait before. -/
def timeoutSpend (r : RoceGenerator) (before after : SelectiveSenderState) : Nat := waiting r after - waiting r before

/-- **`selective::timeout` is `timeout`.** Any timer but the last one that the sender has set changes nothing.
`few`: the budget has room for all packets that are not acknowledged. A pair that has given up has no live timer, so nothing is asked of it. -/
theorem timeout_spec {node : NodeId} {parent : Event} {flow : FlowId} {priority : U8} {stop : U64} {full : Bool}
    {out : Option scalar.selective.SelectiveTimeoutResult} {control : Option nscc.NsccSender} (h : Holds g r s n bytes budget q)
    (run : scalar.selective.timeout g r s (some n) node parent flow priority stop full = ok (.Ok out, g', r', s', control))
    (few : s.exhausted = false → budget + timeoutSpend r (selectiveSenderState g r s)
      (SelectiveSpec.applyTimeout (conf r s) parent.key.time_ns.val (selectiveSenderState g r s)).1 < mostEvents) :
    match out with
    | none => ¬Live g r s parent ∧ g' = g ∧ r' = r ∧ s' = s ∧ control = some n
    | some out => Live g r s parent ∧ ∃ n' q', control = some n' ∧ n'.config = n.config ∧
        Holds g' r' s' n' bytes (budget + timeoutSpend r (selectiveSenderState g r s) (selectiveSenderState g' r' s')) q' ∧
        onClock (NsccSpec.timeout (conf r s) (configOf n.config) parent.key.time_ns.val stop.val s.timer_generation.val q) =
          (q', ⟨none, out.timer_ns.map (·.val)⟩) ∧
        out.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧ Moved g r s g' r' s' ∧ out.dcqcn = none := by
  unfold scalar.selective.timeout at run
  rw [SelectiveProof.live_selective_timeout_refines (g := g), bind_ok] at run
  split at run
  case isFalse dead =>
    cases CardProof.same run
    exact ⟨fun x => dead (by simp [x.1, x.2]), rfl, rfl, rfl, rfl⟩
  rename_i live
  have live : Live g r s parent := by
    rw [Bool.and_eq_true, decide_eq_true_eq] at live
    exact live
  have facts := live.1
  simp only [liveTimeout, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at facts
  obtain ⟨⟨⟨up, out'⟩, -⟩, -⟩ := facts
  have up : s.exhausted = false := up
  replace few := few up
  have out' : s.una_ord.val < s.high_ord.val := out'
  obtain ⟨before, -, run⟩ := ran run
  obtain ⟨bound, -, run⟩ := ran run
  obtain ⟨⟨o, c'⟩, first, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨x', counting, run⟩ := ran run
  obtain ⟨rfl, rfl⟩ := idle_controller h first counting
  -- the timeout of selective recovery
  simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at run
  obtain ⟨⟨p, w⟩, counted, run⟩ := ran run
  obtain ⟨w', counted', shape⟩ := ran counted
  cases CardProof.same shape
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨res, r₁, s₁⟩, expired, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => simp at run
  | Ok u =>
  dsimp only at run
  obtain ⟨⟨k₁, back⟩, told, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨state, inv, cursor, same, gone, una⟩ :=
    SelectiveProof.timeout_applied minAckSizeBytes h.stands.recovered up out' expired
  have pacer₁ : r₁.pacer = r.pacer := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have off₁ : enabled r₁ = false := by
    have := h.off
    obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]; exact this
  -- DCQCN has no part in any of the next steps
  obtain ⟨⟨dc, x₂, froze⟩, step, run⟩ := ran run
  have step : dc = r₁.controller ∧ x₂ = DcqcnProof.zeroAdvance ∧ froze = false := by
    cases over : u.exhausted_now <;>
      simp only [over, uses_dcqcn, off₁, Bool.false_eq_true, ite_true, ite_false, bind_ok, uncurry_apply_pair] at step <;>
      cases CardProof.same step <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := step
  simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false, bind_ok, idle_rate, ite_self] at run
  -- the next turn
  obtain ⟨⟨res, g₂, r₄, k₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  have shape : g' = g₂ ∧ r' = r₄ ∧ s' = s₁ ∧ control = back k₂ ∧
      ∃ x, out = some x ∧ x.timer_ns = u.armed_deadline_ns ∧ x.tick_ns = found ∧ x.dcqcn = none := by
    cases before with
    | none => cases CardProof.same run; exact ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩
    | some v =>
      obtain ⟨_, -, run⟩ := ran run
      obtain ⟨_, -, run⟩ := ran run
      cases CardProof.same run; exact ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, isBack, x, rfl, timer, tick', quiet'⟩ := shape
  -- the controller of NSCC
  have spend : waiting r₁ (selectiveSenderState g r₁ s') - waiting r (selectiveSenderState g r s) =
      timeoutSpend r (selectiveSenderState g r s) (selectiveSenderState g r₁ s') := by
    unfold timeoutSpend; rw [waiting_same pacer₁]
  have few' : budget + timeoutSpend r (selectiveSenderState g r s) (selectiveSenderState g r₁ s') < mostEvents := by
    have same_ : (selectiveSenderState g r₁ s').pendingRepairs =
        (SelectiveSpec.applyTimeout (conf r s) parent.key.time_ns.val (selectiveSenderState g r s)).1.pendingRepairs :=
      congrArg (·.1.pendingRepairs) state
    unfold timeoutSpend waiting
    rw [same_]
    exact few
  obtain ⟨w₀, n', asked, call, after⟩ := timeout_refines h.stands minAckSizeBytes parent.key.time_ns inv same state
    (by rw [spend]; exact few')
  obtain rfl := CardProof.same (counted'.symm.trans asked)
  simp only [scalar.selective.timed_out, call, bind_ok] at told
  cases CardProof.same told
  rw [spend] at after
  obtain ⟨rfl, holds, tick, moved⟩ := reacted_spec h after few' (timeout_config call) cursor same (by rw [una]) decided
  refine ⟨live, n', _, isBack, timeout_config call, holds, ?_, by rw [tick']; exact tick, moved, quiet'⟩
  have alive : liveTimeout q.recovery parent.key.time_ns.val s.timer_generation.val = true := by rw [h.stands.recovery]; exact live.1
  unfold NsccSpec.timeout
  rw [ite_eq_left alive, h.stands.recovery, timer]
  obtain ⟨here, there⟩ := (Prod.mk.injEq ..).mp state
  rw [there, here]
  rfl

end NsccProof
