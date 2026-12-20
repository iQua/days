import Proof.Roce.Floor

namespace RoceProof

open PfcControl.Grid (senderConfig status pacer pacerFor senderState machineBound)

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

def windowFloor (g : FlowGeneratorState) (r : RoceGenerator) : Option Nat :=
  if r.window_parked then some g.next_emission.departure_time_ns.val else none

def feedbackTime (g : FlowGeneratorState) (r : RoceGenerator) (now : U64) : Nat :=
  if r.window_parked then max now.val g.next_emission.departure_time_ns.val else gridTick r now

/-- Factor the reference at the entry of restart_roce_pacer. The equation with
    onFeedback below ties this factorization to the unchanged LeanGuard function. -/
def freshRestart (c : SenderConfig) (rate now due : Nat) (withinStop : Bool)
    (floor : Option Nat) (s : SenderState) : SenderState × Option Nat :=
  if s.pacer = .armed || s.nextPsn ≥ c.totalBytes || s.sndUna ≥ c.totalBytes then (s, none)
  else
    match floor with
    | some f =>
      if now ≤ f then
        if windowBound c rate s && !(c.variableWindow && due ≤ f) then (s, none)
        else if withinStop then ({s with pacer := .armed, nextTickNs := some f}, some f)
        else ({s with pacer := .stopped, nextTickNs := some f, status := .stopped}, some f)
      else restart c now withinStop true s
    | none => restart c now withinStop false s

def afterAck (c : SenderConfig) (now ack : Nat) (nack : Bool) (s : SenderState) : SenderState :=
  let una := max s.sndUna ack
  let next := if nack then una else max s.nextPsn una
  withDeadline c {s with sndUna := una, nextPsn := next} (some (now + c.rtoNs))

def freshAck (s : SenderState) (ack : Nat) (nack : Bool) : Prop :=
  if nack then s.sndUna ≤ ack else s.sndUna < ack

def settled (c : SenderConfig) (rate : Nat) (out : SenderState × Option Nat) : SenderResult :=
  ⟨settle c rate out.1 out.1.status, none, out.2⟩

theorem feedback_fresh (c : SenderConfig) (rate now ack due : Nat) (nack : Bool)
    (ce : Option Bool) (withinStop : Bool) (floor : Option Nat) (s : SenderState)
    (h : freshAck s ack nack) :
    onFeedback c rate now ack due nack ce withinStop floor s =
      settled c rate (freshRestart c rate now due withinStop floor (afterAck c now ack nack s)) := by
  have active : ¬ (if nack then ack < s.sndUna else ack ≤ s.sndUna) := by
    unfold freshAck at h
    split_ifs at * <;> omega
  simp only [onFeedback, active, ite_false, settled, freshRestart, afterAck]
  rfl

/-- Only a restart on the existing grid uses division. Only the floor path
    compares the window, and only at or before the floor. -/
def feedbackDomain (g : FlowGeneratorState) (r : RoceGenerator) (now : U64) : Prop :=
  (r.window_parked = false → gridFits r now) ∧
  (canRestart r → r.window_parked = true →
    now.val ≤ g.next_emission.departure_time_ns.val → boundDomain r)

theorem restart_feedback_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (h : feedbackDomain g r now) :
    let expected := freshRestart (senderConfig r) r.controller.current_rate_bps.val now.val
      (controllerDue r.controller) (decide (feedbackTime g r now ≤ stop.val))
      (windowFloor g r) (senderState g r)
    ∃ tick g' r', scalar.restart_roce_pacer g r now stop true = ok (.Ok tick, g', r') ∧
      RestartMatches g r stop expected tick g' r' := by
  by_cases hw : r.window_parked = true
  · by_cases active : canRestart r
    · by_cases ht : now.val ≤ g.next_emission.departure_time_ns.val
      · have run := restart_at_floor g r now stop active hw ht
        have held : heldAt r g.next_emission.departure_time_ns =
            (windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) &&
            !((senderConfig r).variableWindow &&
                controllerDue r.controller ≤ g.next_emission.departure_time_ns.val)) := by
          unfold heldAt dueBy
          rw [(bound_agrees_iff g r).mpr (h.2 active hw ht)]
          rfl
        simp only [freshRestart, restart_blocked_iff, active, not_true_eq_false, ite_false,
          windowFloor, feedbackTime, hw, ite_true, ht, max_eq_right ht,
          decide_eq_true_eq, ← held]
        by_cases bound : heldAt r g.next_emission.departure_time_ns = true
        · simp only [bound, ite_true] at run ⊢
          exact ⟨_, _, _, run, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
        · simp only [bound] at run ⊢
          by_cases inside : g.next_emission.departure_time_ns.val ≤ stop.val
          · simp only [floorTick, inside, ite_true, returned] at run ⊢
            refine ⟨_, _, _, run, rfl, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
            simp [Option.filter, inside]
          · simp only [floorTick, inside, ite_false, returned] at run ⊢
            refine ⟨_, _, _, run, ?_, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
            · simp [senderState, pacerFor, active.1, updateStatus, status]
              rfl
            · simp [Option.filter, inside]
      · have run := restart_after_floor g r now stop active hw (Nat.lt_of_not_ge ht)
        simp only [freshRestart, restart, restart_blocked_iff, active, not_true_eq_false, ite_false,
          windowFloor, feedbackTime, hw, ite_true, ht, max_eq_left (Nat.le_of_not_ge ht),
          decide_eq_true_eq]
        by_cases inside : now.val ≤ stop.val
        · simp only [atTick, inside, ite_true] at run ⊢
          refine ⟨_, _, _, run, rfl, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
          simp [Option.filter, inside]
        · simp only [atTick, inside, ite_false] at run ⊢
          refine ⟨_, _, _, run, ?_, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
          · simp [senderState, pacerFor, active.1, updateStatus, status, timed, reanchor]
          · simp [Option.filter, inside]
    · have run := pacer_idle g r now stop true active
      simp only [freshRestart, restart_blocked_iff, active]
      exact ⟨_, _, _, run, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨tick, g', r', run, _, spec⟩ :=
      restart_grid_refines g r now stop true (.inr (Bool.eq_false_iff.mpr hw))
        (h.1 (Bool.eq_false_iff.mpr hw))
    refine ⟨_, _, _, run, ?_⟩
    simp only [freshRestart, feedbackTime, windowFloor, hw]
    split
    · rename_i he
      simp only [restart, he, ite_true] at spec
      exact spec
    · exact spec

/-- Rechecking a window still closed after a CE echo is equivalent to
    reevaluating the original restart at the updated controller deadline. -/
theorem recheck_when_bound (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (h : canRestart r) (hw : r.window_parked = true)
    (ht : now.val ≤ g.next_emission.departure_time_ns.val) (hb : machineBound r) :
    ∃ out, scalar.recheck_window_park_due g r now stop = ok out ∧
      scalar.restart_roce_pacer g r now stop true = ok (returned out) := by
  refine ⟨_, recheck_all g r now stop, ?_⟩
  rw [restart_at_floor g r now stop h hw ht]
  simp only [heldAt, hb, ht, decide_true, Bool.true_and]
  by_cases hd : dueBy r g.next_emission.departure_time_ns = true <;> simp [hd, returned]

/-- The restart and settlement calls for a fresh ACK or NACK, given the
    post-ACK state at the helper boundary and one controller snapshot.
    The first half of qp::acknowledge writes the frontier, cursor and deadline.
    An echo can change the controller between the calls. The separate
    recheck_when_bound theorem handles a later recheck of a closed window. -/
theorem feedback_tail_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (before : SenderState) (ack : Nat) (nack : Bool) (ce : Option Bool)
    (hf : freshAck before ack nack)
    (ht : senderState g r = afterAck (senderConfig r) now.val ack nack before)
    (h : feedbackDomain g r now) (ha : armedDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    let expected := onFeedback (senderConfig r) r.controller.current_rate_bps.val now.val ack
      (controllerDue r.controller) nack ce (decide (feedbackTime g r now ≤ stop.val))
      (windowFloor g r) before
    ∃ tick g' r' t, scalar.restart_roce_pacer g r now stop true = ok (.Ok tick, g', r') ∧
      scalar.settle_roce_sender g' r' g'.next_emission.status = ok t ∧
      senderState t r' = expected.state ∧ expected.emission = none ∧
      tick.map UScalar.val = expected.stopQuery.filter (· ≤ stop.val) ∧
      t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      t.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
  obtain ⟨tick, g', r', hr, hv⟩ := restart_feedback_refines g r now stop h
  obtain ⟨t, he, hs, hc, hu⟩ := hv.settle_sender ha ho
  dsimp only
  rw [feedback_fresh _ _ _ _ _ _ _ _ _ _ hf, ← ht]
  exact ⟨tick, g', r', t, hr, he, hs, rfl, hv.scheduled, hc, hu⟩

end RoceProof
