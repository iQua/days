import Proof.DcqcnHost.Wrapper
import LeanGuard.Days.DcqcnEventLog
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost RustDcqcnHost.dcqcn
open LeanGuard.Days.Dcqcn LeanGuard.Days.DcqcnEventLog
open private DcqcnHostProof.same_controller DcqcnHostProof.valid_alpha
  from Proof.DcqcnHost.Composition

def kind : DcqcnTransitionKind → Kind
  | .Feedback => .feedback
  | .Tick => .tick
  | .Advance => .advance

def key (k : event.EventKey) : DaysExecutor.EventKey :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

/-- Field projection in mechanism_trace.rs:798–819. The writer emits the
    configuration once, from before, after asserting that the two agree. -/
def view (r : DcqcnTransitionRecord) (line : Nat) : Row :=
  ⟨key r.key, r.node.val, r.flow.val, kind r.kind, r.bound_ns.val, r.frozen,
    counts r.advance, cfg r.before.config, state r.before, state r.after, line⟩

theorem record_refines (k : event.EventKey) (node : event.NodeId) (flow : event.FlowId)
    (tag : DcqcnTransitionKind) (bound : U64) (a : DcqcnAdvance) (frozen : Bool)
    (before after : DcqcnController) :
    scalar.dcqcn_record k node flow tag bound a frozen before after =
      ok ⟨k, node, flow, tag, bound, a, frozen, before, after⟩ := by
  rfl

theorem kind_round_trip (tag : DcqcnTransitionKind) :
    ∃ s h, tag.label = ok (toStr s h) ∧ parseKind s = .ok (kind tag) := by
  cases tag with
  | Feedback => exact ⟨"feedback", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  | Tick => exact ⟨"tick", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  | Advance => exact ⟨"advance", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩

theorem bit_round_trip (b : Bool) :
    ∃ n, mechanism_trace.bit b = ok n ∧ parseBit (toString n.val) = .ok b := by
  cases b
  · exact ⟨0#u8, rfl, by decide +kernel⟩
  · exact ⟨1#u8, rfl, by decide +kernel⟩

/-- Select the calls on the supplied record. Feedback and final ticks can
    do the first call and count accumulation separately in Scalar. -/
def operation (r : DcqcnTransitionRecord) : Method × U64 :=
  match r.kind with
  | .Feedback => (.feedback, r.key.time_ns)
  | .Tick | .Advance =>
      if r.frozen then (.settle, r.bound_ns) else (.materialize, r.bound_ns)

def hostCall (r : DcqcnTransitionRecord) : Result (DcqcnAdvance × DcqcnController) :=
  let (m, b) := operation r
  match m with
  | .feedback => hostThen r.before b DcqcnController.on_feedback
  | .materialize => hostMaterialize r.before b
  | .settle => hostThen r.before b DcqcnController.settle

theorem host_refines (r : DcqcnTransitionRecord) (line : Nat) (valid : imageAccepted r.before) :
    ∃ a t, hostCall r = ok (a, t) ∧ t.config = r.before.config ∧
      (state t, counts a) = expected (view r line) ∧ imageAccepted t := by
  have run : hostCall r = (operation r).1.run r.before (operation r).2 := by
    unfold hostCall
    generalize operation r = op
    obtain ⟨m, b⟩ := op
    cases m with
    | feedback => exact (host_same_bound r.before b valid).1
    | settle => exact (host_same_bound r.before b valid).2
    | materialize => exact host_eq r.before b
  have ref : (operation r).1.expected r.before (operation r).2 = expected (view r line) := by
    cases hk : r.kind <;> cases hf : r.frozen <;>
      simp [operation, hk, hf, expected, view, kind, key, Method.expected]
  rw [run, ← ref]
  have step := calls_agree r.before [operation r] valid
  generalize operation r = op at step ⊢
  obtain ⟨m, b⟩ := op
  obtain ⟨a, t, hr, hc, he, hv, _⟩ := step
  exact ⟨a, t, hr, hc, he, hv⟩

def eventValid (r : DcqcnTransitionRecord) : Prop :=
  r.key.phase.val ≤ 1 ∧ r.bound_ns.val = r.key.time_ns.val + r.key.phase.val ∧
  match r.kind with
  | .Feedback => r.key.phase.val = 0 ∧ r.frozen = false
  | .Tick => r.key.phase.val = 1
  | .Advance => r.frozen ∨ r.advance.applied_rate_change = ok true

/-- Only fields known before the call are read. The controller and the
    extracted recorder reconstruct both proposed outputs. -/
def produce (r : DcqcnTransitionRecord) : Result DcqcnTransitionRecord := do
  let (a, t) ← hostCall r
  scalar.dcqcn_record r.key r.node r.flow r.kind r.bound_ns a r.frozen r.before t

theorem produce_iff (r : DcqcnTransitionRecord) :
    produce r = ok r ↔ hostCall r = ok (r.advance, r.after) := by
  unfold produce
  cases hostCall r with
  | ret pair =>
    obtain ⟨a, t⟩ := pair
    cases r
    simp [record_refines]
  | vis => simp
  | div => simp

def accepted (r : DcqcnTransitionRecord) : Prop :=
  imageAccepted r.before ∧ eventValid r ∧ produce r = ok r

theorem require_then {α : Type} (line : Nat) (c : Bool) (msg : String)
    (k : Unit → Except String α) (out : α) :
    (LeanGuard.Shared.require line c msg >>= k) = .ok out ↔ c ∧ k () = .ok out := by
  cases c
  · exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem require_last (line : Nat) (c : Bool) (msg : String) :
    LeanGuard.Shared.require line c msg = .ok () ↔ c := by
  cases c
  · exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  · exact iff_of_true rfl rfl

private theorem check_conditions (r : DcqcnTransitionRecord) (line : Nat) :
    checkRow (view r line) = .ok () ↔
      imageAccepted r.before ∧ validState (cfg r.before.config) (state r.after) ∧
      eventValid r ∧ (state r.after, counts r.advance) = expected (view r line) := by
  rw [image_accepted_iff]
  unfold checkRow
  generalize expected (view r line) = result
  obtain ⟨out, diag⟩ := result
  cases hk : r.kind <;>
    simp [view, key, kind, hk, eventValid, require_then, require_last, applied_rate_change_refines,
      and_assoc]
  intro _ _ _ _ _
  constructor
  · rintro ⟨hs, rfl, change⟩
    exact ⟨change, hs, rfl⟩
  · rintro ⟨change, hs, rfl⟩
    exact ⟨hs, rfl, change⟩

private theorem same_counts {a b : DcqcnAdvance} (h : counts a = counts b) : a = b := by
  cases a; cases b
  simpa only [counts, Counts.mk.injEq, DcqcnAdvance.mk.injEq, UScalar.eq_equiv] using h

/-- The checker's typed row and the writer's configuration assertion together
    are equivalent to the host calls returning the exact machine state and counts. -/
theorem check_record_iff (r : DcqcnTransitionRecord) (line : Nat) :
    checkRow (view r line) = .ok () ∧ r.after.config = r.before.config ↔ accepted r := by
  rw [check_conditions, accepted, produce_iff]
  constructor
  · rintro ⟨⟨valid, _, gate, eq⟩, config⟩
    obtain ⟨a, t, run, fixed, result, _⟩ := host_refines r line valid
    obtain ⟨hs, hc⟩ := Prod.mk.inj (result.trans eq.symm)
    rw [DcqcnHostProof.same_controller (fixed.trans config.symm) hs, same_counts hc] at run
    exact ⟨valid, gate, run⟩
  · rintro ⟨valid, gate, run⟩
    obtain ⟨a, t, hr, fixed, result, final⟩ := host_refines r line valid
    rw [run, ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hv := ((image_accepted_iff r.after).mp final).2
    rw [fixed] at hv
    exact ⟨⟨valid, hv, gate, result⟩, fixed⟩

/-- A live advance has a row precisely when the actual optional wrapper
    returned that event's before-state, counts and updated controller. -/
theorem live_advance_iff (r : DcqcnTransitionRecord) (line : Nat)
    (tag : r.kind = .Advance) (live : r.frozen = false) :
    checkRow (view r line) = .ok () ∧ r.after.config = r.before.config ↔
      imageAccepted r.before ∧ r.key.phase.val ≤ 1 ∧
      r.bound_ns.val = r.key.time_ns.val + r.key.phase.val ∧
      scalar.dcqcn_materialize r.before false r.bound_ns =
        ok (some (r.before, r.advance), r.after) := by
  rw [check_record_iff, accepted, produce_iff]
  refine and_congr_right fun valid => ?_
  obtain ⟨hc, hs⟩ := (image_accepted_iff r.before).mp valid
  have wrap := materialize_host r.before false r.bound_ns (fun _ _ =>
    ⟨hc, DcqcnHostProof.valid_alpha hs⟩)
  have selected : hostCall r = hostMaterialize r.before r.bound_ns := by
    simp [hostCall, operation, tag, live]
  simp only [eventValid, tag, live, Bool.false_eq_true, false_or, selected, hostMaterialize,
    and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  split at wrap
  · simp [wrap, applied_rate_change_refines, counts, zeroAdvance]
    intro change empty
    rw [← empty] at change
    simp at change
  · obtain ⟨a, t, call, _, _, changed, _, _⟩ := wrap
    simp only [call, bind_ok, ok.injEq, Prod.mk.injEq, Option.some.injEq, true_and]
    change (_ ∧ ok (a, t) = ok (r.advance, r.after)) ↔ _
    rw [ok.injEq, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro ⟨rfl, h⟩
      exact ⟨changed, rfl, h⟩

end DcqcnHostProof
