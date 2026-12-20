import Proof.Roce.Feedback

namespace RoceProof

open PfcControl.Grid (senderConfig status pacer pacerFor senderState)

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- The recheck gate in qp::feedback. -/
def echoRecheck (r : RoceGenerator) (ce : Option Bool) : Prop :=
  r.window_parked = true ∧ ce = some true ∧
    (senderConfig r).congestionControl = .dcqcn ∧
    r.snd_una.val < r.pacer.total_bytes.val ∧ r.variable_window = true

def rechecked (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64) :
    SenderState × Option Nat :=
  let floor := g.next_emission.departure_time_ns
  let s := senderState g r
  if now.val ≤ floor.val && dueBy r floor then
    if floor.val ≤ stop.val then
      ({s with pacer := .armed, nextTickNs := some floor.val}, some floor.val)
    else
      ({s with pacer := .stopped, nextTickNs := some floor.val, status := .stopped}, some floor.val)
  else (s, none)

theorem recheck_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (h : r.pacer_armed = false) :
    ∃ tick g' r', scalar.recheck_window_park_due g r now stop = ok (tick, g', r') ∧
      RestartMatches g r stop (rechecked g r now stop) tick g' r' := by
  have run := recheck_all g r now stop
  unfold rechecked
  by_cases check : (now.val ≤ g.next_emission.departure_time_ns.val &&
      dueBy r g.next_emission.departure_time_ns) = true
  · simp only [check, ite_true] at run ⊢
    by_cases inside : g.next_emission.departure_time_ns.val ≤ stop.val
    · simp only [floorTick, inside, ite_true] at run ⊢
      refine ⟨_, _, _, run, rfl, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
      simp [Option.filter, inside]
    · simp only [floorTick, inside, ite_false] at run ⊢
      refine ⟨_, _, _, run, ?_, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
      · simp [senderState, pacerFor, h, updateStatus, status]
        rfl
      · simp [Option.filter, inside]
  · simp only [check] at run ⊢
    exact ⟨_, _, _, run, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩

private theorem stale_condition (s : SenderState) (ack : Nat) (nack : Bool)
    (h : ¬freshAck s ack nack) :
    if nack then ack < s.sndUna else ack ≤ s.sndUna := by
  unfold freshAck at h
  split_ifs at * <;> omega

theorem stale_silent_refines (g : FlowGeneratorState) (r : RoceGenerator) (now : U64)
    (ack : Nat) (nack : Bool) (ce : Option Bool) (withinStop : Bool)
    (hf : ¬freshAck (senderState g r) ack nack) (hc : ¬echoRecheck r ce)
    (hs : settleDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ t, scalar.settle_roce_sender g r g.next_emission.status = ok t ∧
      onFeedback (senderConfig r) r.controller.current_rate_bps.val now.val ack
        (controllerDue r.controller) nack ce withinStop (windowFloor g r) (senderState g r) =
        ⟨senderState t r, none, none⟩ := by
  obtain ⟨t, he, hv, _, _⟩ := settle_sender_refines g r hs ho
  refine ⟨t, he, ?_⟩
  rw [hv]
  simp only [onFeedback, stale_condition _ _ _ hf, ite_true, windowFloor]
  by_cases hw : r.window_parked = true
  · simp only [hw, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i hit
      obtain ⟨⟨⟨⟨⟨hecho, hd⟩, hp⟩, hvar⟩, _⟩, _⟩ := hit
      exact False.elim (hc ⟨hw, hecho, hd, hp, hvar⟩)
    · rfl
  · simp only [hw]
    rfl

/-- At the post-echo controller snapshot the deadline recheck and settlement
    calls implement the stale-feedback branch of onFeedback. -/
theorem stale_recheck_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (ack : Nat) (nack : Bool) (ce : Option Bool)
    (hf : ¬freshAck (senderState g r) ack nack) (hc : echoRecheck r ce)
    (hp : r.pacer_armed = false) (ha : armedDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    let expected := onFeedback (senderConfig r) r.controller.current_rate_bps.val now.val ack
      (controllerDue r.controller) nack ce
      (decide (g.next_emission.departure_time_ns.val ≤ stop.val)) (windowFloor g r) (senderState g r)
    ∃ tick g' r' t, scalar.recheck_window_park_due g r now stop = ok (tick, g', r') ∧
      scalar.settle_roce_sender g' r' g'.next_emission.status = ok t ∧
      senderState t r' = expected.state ∧ expected.emission = none ∧
      tick.map UScalar.val = expected.stopQuery.filter (· ≤ stop.val) := by
  obtain ⟨tick, g', r', hr, hv⟩ := recheck_refines g r now stop hp
  obtain ⟨t, he, hs, _, _⟩ := hv.settle_sender ha ho
  obtain ⟨hw, echo, dcqcn, incomplete, variableWin⟩ := hc
  have hi : (senderState g r).sndUna < (senderConfig r).totalBytes := incomplete
  have hv' : (senderConfig r).variableWindow = true := variableWin
  have spec : onFeedback (senderConfig r) r.controller.current_rate_bps.val now.val ack
      (controllerDue r.controller) nack ce
      (decide (g.next_emission.departure_time_ns.val ≤ stop.val)) (windowFloor g r) (senderState g r) =
      settled (senderConfig r) r.controller.current_rate_bps.val (rechecked g r now stop) := by
    simp only [onFeedback, stale_condition _ _ _ hf, windowFloor, hw, ite_true, echo, dcqcn, hi,
      hv', settled, rechecked, dueBy, variableWin, Bool.and_eq_true, decide_eq_true_eq, true_and]
    split_ifs <;> rfl
  dsimp only
  rw [spec]
  exact ⟨tick, g', r', t, hr, he, hs, rfl, hv.scheduled⟩

end RoceProof
