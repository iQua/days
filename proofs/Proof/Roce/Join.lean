import Proof.Roce.Joined
import Proof.Roce.Rows

/-!
# The checker takes the row of the controller at each step of a sender

`checkControllerJoin` compares the row of the DCQCN controller with the step of the sender: a row must be there if the step brings an
echo, ends the flow, or comes after a time at which the rate changes, and no row otherwise. `Tracked` says what the checker knows of
the controller. `Ticks.joins`, `Frames.joins`, `Expires.joins` and `Replies.joins` say that it holds after each step again.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.dcqcn DcqcnProof LeanGuard.Days LeanGuard.Days.Dcqcn
open LeanGuard.Days.Roce (SenderConfig SenderState fresh)
open LeanGuard.Days.RoceEventLog (SenderRow checkControllerJoin rateOf)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {old : Option State} {line : Nat}

/-- What the checker knows of the controller: its state after the last row, and nothing as long as it is new. -/
def Tracked (old : Option State) (r : RoceGenerator) : Prop :=
  old = some (state r.controller) ∨ old = none ∧ state r.controller = pristine (cfg r.controller.config)

theorem Tracked.rate (h : Tracked old r) : rateOf (senderConfig r) old = RoceProof.rate r := by
  rcases h with rfl | ⟨rfl, new⟩
  · rfl
  · exact (congrArg State.currentRateBps new).symm

/-- The controller changes its rate before `b` if and only if one of its two timers is due before `b`. -/
theorem fires_iff {v : Config} {s : State} {b : Nat} (small : b ≤ maxU64) (some_ : v.increaseIntervalNs ≠ 0) :
    0 < (materialize v s b).2.increaseFires + (materialize v s b).2.decreaseCuts ↔ min (increaseDue s) (decreaseDue s) < b := by
  constructor
  · intro fires
    by_contra late
    rw [materialize, dite_eq_left (.inl (Nat.le_of_not_lt late))] at fires
    exact absurd fires (by simp)
  · intro due
    by_contra none_
    have still := idle (v := v) (s := s) (b := b) (by omega)
    have grows : ∀ s a, a.increaseFires + a.decreaseCuts ≤
        (materialize v s b a).2.increaseFires + (materialize v s b a).2.decreaseCuts := by
      intro s a
      fun_induction materialize v s b a <;> simp only at * <;> omega
    rw [materialize, dite_eq_right (by omega)] at none_
    split at none_
    · have := grows (increaseFire v s (increaseDue s)) { increaseFires := 0 + 1 }
      simp only [Nat.zero_add] at this none_
      omega
    · have := grows (decreaseCheck v (alphaThrough v s (decreaseDue s)).1 (decreaseDue s))
        { alphaTicks := 0 + (alphaThrough v s (decreaseDue s)).2, decreaseCuts := 0 + 1 }
      simp only [Nat.zero_add] at this none_
      omega

/-- What a step does to the controller and to its row. `finish`: the step ends the flow. `cut`: the step brings an echo. -/
structure Written (row : SenderRow) (r r' : RoceGenerator) (finish cut : Bool) (bound : U64) (x : Option DcqcnTransitionRecord) :
    Prop where
  config : row.config = senderConfig r ∧ r'.controller.config = r.controller.config
  una : row.before.sndUna = r.snd_una.val
  echo : enabled r = true → ((row.kind = .ack || row.kind = .nack) && row.inputCeEcho = some true &&
    row.after.sndUna < r.pacer.total_bytes.val) = cut
  ends : enabled r = true → (!decide (r.pacer.total_bytes.val ≤ r.snd_una.val) && r.pacer.total_bytes.val ≤ row.after.sndUna) = finish
  off : enabled r = false → finish = false ∧ cut = false
  until_ : row.key.timeNs + min row.key.phase 1 = bound.val
  after : state r'.controller = (reacted r (frozen r) finish cut bound).1
  row : let fires := 0 < (reacted r (frozen r) finish cut bound).2.increaseFires + (reacted r (frozen r) finish cut bound).2.decreaseCuts
    if cut || finish || fires then
      ∃ key node flow b a, node.val = row.nodeId ∧
        x = some ⟨key, node, flow, if cut then .Feedback else .Advance, b, a, finish, r.controller, r'.controller⟩
    else x = none

theorem Written.joins {row : SenderRow} {finish cut : Bool} {bound : U64} {x : Option DcqcnTransitionRecord}
    (h : Written row r r' finish cut bound x) (ready : Ready r) (tracked : Tracked old r) :
    ∃ new, checkControllerJoin row (x.map (controllerRow · line)) old = .ok new ∧ Tracked new r' := by
  have total : row.config.totalBytes = r.pacer.total_bytes.val := by rw [h.config.1]; rfl
  have written := h.row
  have after := h.after
  have still : ∀ {a}, state r'.controller = a → a = state r.controller → Tracked old r' := by
    intro a one two
    unfold Tracked
    rw [one, two, h.config.2]
    exact tracked
  unfold checkControllerJoin
  cases on : enabled r with
  | false =>
    obtain ⟨rfl, rfl⟩ := h.off on
    rw [reacted_off ready on] at written after
    obtain rfl : x = none := by simpa using written
    have none_ : row.config.congestionControl = .none := by rw [h.config.1]; exact (disabled r).mpr on
    exact ⟨old, by simp [none_]; rfl, still after rfl⟩
  | true =>
    have some_ : ¬row.config.congestionControl = .none := by
      rw [h.config.1, disabled r, on]; simp
    have interval : (cfg r.controller.config).increaseIntervalNs ≠ 0 := by
      have valid := ready.valid
      simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at valid
      grind only
    rw [ite_eq_right some_]
    simp only [total, h.una, h.until_, ge_iff_le, h.echo on, h.ends on]
    -- a timer is due: the controller changes its rate, or the step ends the flow or brings an echo
    have due : (!decide (r.pacer.total_bytes.val ≤ r.snd_una.val) &&
        old.any fun c => decide (min (increaseDue c) (decreaseDue c) < bound.val)) = true →
          (cut || finish || decide (0 < (reacted r (frozen r) finish cut bound).2.increaseFires +
            (reacted r (frozen r) finish cut bound).2.decreaseCuts)) = true := by
      intro due
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at due
      rcases tracked with rfl | ⟨rfl, -⟩
      · simp only [Option.any_some, decide_eq_true_eq] at due
        cases cut <;> cases finish <;> simp only [Bool.or_true, Bool.true_or, Bool.or_false, decide_eq_true_eq, Bool.false_or]
        simp only [reacted, frozen, due.1, Bool.false_eq_true, ite_false]
        exact (fires_iff (U64.le_max _) interval).mpr due.2
      · simp at due
    have fires : 0 < (reacted r (frozen r) finish cut bound).2.increaseFires +
        (reacted r (frozen r) finish cut bound).2.decreaseCuts → cut = false → finish = false →
          (!decide (r.pacer.total_bytes.val ≤ r.snd_una.val) &&
            old.any fun c => decide (min (increaseDue c) (decreaseDue c) < bound.val)) = true := by
      rintro fires rfl rfl
      cases over : frozen r with
      | true => simp [reacted, over] at fires
      | false =>
        simp only [reacted, over, Bool.false_eq_true, ite_false] at fires
        have now := (fires_iff (U64.le_max _) interval).mp fires
        rcases tracked with rfl | ⟨rfl, new⟩
        · simp only [frozen] at over
          simp only [over, Option.any_some, decide_eq_true now, Bool.not_false, Bool.and_true]
        · rw [new, asleep] at fires
          simp at fires
    by_cases row_ : (cut || finish || decide (0 < (reacted r (frozen r) finish cut bound).2.increaseFires +
        (reacted r (frozen r) finish cut bound).2.decreaseCuts)) = true
    · rw [ite_eq_left row_] at written
      obtain ⟨key, node, flow, b, a, at_, rfl⟩ := written
      have why : (cut || finish || (!decide (r.pacer.total_bytes.val ≤ r.snd_una.val) &&
          old.any fun c => decide (min (increaseDue c) (decreaseDue c) < bound.val))) = true := by
        cases cut <;> cases finish <;> simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, decide_eq_true_eq] at row_ ⊢
        exact fires row_ rfl rfl
      have rate_ : (state r.controller).currentRateBps = rateOf (senderConfig r) old := tracked.rate.symm
      refine ⟨some (state r'.controller), ?_, .inl rfl⟩
      simp only [Option.map_some, controllerRow, Guard.at_then, why, at_, h.config.1, decide_true,
        show (cfg r.controller.config).maximumRateBps = (senderConfig r).maximumRateBps from rfl,
        show (cfg r.controller.config).initialRateBps = (senderConfig r).initialRateBps from rfl, rate_]
      refine ⟨trivial, trivial, by cases cut <;> rfl, trivial, trivial, trivial, ?_⟩
      rcases tracked with rfl | ⟨rfl, -⟩
      · simp only [Guard.at_then, decide_true, true_and]
        rfl
      · simp only [Guard.at_then, true_and]
        rfl
    · rw [ite_eq_right row_] at written
      subst written
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_false_iff_not] at row_
      obtain ⟨⟨rfl, rfl⟩, quiet⟩ := row_
      refine ⟨old, ?_, still after ?_⟩
      · have early : (!decide (r.pacer.total_bytes.val ≤ r.snd_una.val) &&
            old.any fun c => decide (min (increaseDue c) (decreaseDue c) < bound.val)) = false := by
          rw [Bool.eq_false_iff]
          intro yes
          simpa [quiet] using due yes
        simp only [Option.map_none, Guard.at_then, early, Bool.not_false]
        exact ⟨trivial, trivial, trivial, rfl⟩
      · unfold reacted at quiet ⊢
        split
        · rfl
        · rename_i on
          simp only [on, Bool.false_eq_true, ite_false] at quiet ⊢
          rw [idle (by omega)]

/-! ## The four steps -/

/-- A step without a reply: the controller goes on to the end of the present nanosecond. -/
theorem Advanced.written {parent : Event} {id : FlowId} {halt : Bool} {x : Option DcqcnTransitionRecord} {row : SenderRow}
    (h : Advanced parent id true halt r.controller r'.controller x) (halts : halt = frozen r) (passes : Passes row g r g' r')
    (kind : row.kind ≠ .ack ∧ row.kind ≠ .nack) (una : r'.snd_una = r.snd_una) (key : row.key = EventProof.key parent.key)
    (node : parent.target.val = row.nodeId) (phase : 1 ≤ parent.key.phase.val) (early : parent.key.time_ns.val < maxU64) :
    Written row r r' false false (core.num.U64.saturating_add parent.key.time_ns 1#u64) x := by
  have number : (core.num.U64.saturating_add parent.key.time_ns 1#u64).val = later parent.key.time_ns.val 1 := sat_val _ _
  subst halts
  have same : reacted r (frozen r) false false (core.num.U64.saturating_add parent.key.time_ns 1#u64) =
      if frozen r then (state r.controller, {}) else
        materialize (cfg r.controller.config) (state r.controller) (later parent.key.time_ns.val 1) := by
    simp only [reacted, Bool.false_eq_true, ite_false, number]
  refine ⟨⟨passes.config.1, h.config⟩, by rw [passes.before]; rfl, fun _ => ?_, fun _ => ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp [kind]
  · rw [passes.after, show (senderState g' r').sndUna = r'.snd_una.val from rfl, una]
    cases decide (r.pacer.total_bytes.val ≤ r.snd_una.val) <;> rfl
  · rw [number, key]
    simp only [EventProof.key, later]
    omega
  · rw [same]; exact h.state_
  · rw [same]
    have row_ := h.row
    simp only [true_and] at row_
    simp only [Bool.false_or, Bool.or_self, decide_eq_true_eq]
    by_cases fires : 0 < (if frozen r then (state r.controller, {}) else
        materialize (cfg r.controller.config) (state r.controller) (later parent.key.time_ns.val 1)).2.increaseFires +
      (if frozen r then (state r.controller, {}) else
        materialize (cfg r.controller.config) (state r.controller) (later parent.key.time_ns.val 1)).2.decreaseCuts
    · rw [ite_eq_left fires] at row_ ⊢
      obtain ⟨b, a, -, -, line⟩ := row_
      exact ⟨_, _, _, b, a, node, line⟩
    · rw [ite_eq_right fires] at row_ ⊢
      exact row_

theorem reply_una {c : SenderConfig} {rate_ now ack stop : Nat} {nack : Bool} {s : SenderState} :
    (Roce.onFeedback c rate_ now ack stop nack s).sndUna = max s.sndUna ack := by
  unfold Roce.onFeedback
  split
  · rfl
  · rename_i stale
    simp only [fresh, Bool.or_eq_true, not_or, decide_eq_true_eq] at stale
    change s.sndUna = _
    omega

/-- A reply. -/
theorem Replies.written {node : NodeId} {parent : Event} {flow : FlowId} {h : RoceAckHeader} {nack : Bool} {stop : U64}
    {timers : scalar.qp.Timers} {x : Option DcqcnTransitionRecord} {k : DcqcnAdvance} {row : SenderRow}
    (replies : Replies node parent flow h nack true stop g r timers x g' r' k) (ready : Ready r) (passes : Passes row g r g' r')
    (kind : row.kind = .ack ∨ row.kind = .nack) (echo : row.inputCeEcho = some h.ce_echo) (key : row.key = EventProof.key parent.key)
    (at_ : node.val = row.nodeId) (phase : parent.key.phase = 0#u16) :
    Written row r r' (freeze r h) (feed r h) parent.key.time_ns x := by
  have control := replies.controller
  rw [control_split g h parent.key.time_ns ready] at control
  have una : row.after.sndUna = frontier r h := by
    rw [passes.after, replies.state, reply_una]; rfl
  refine ⟨⟨passes.config.1, replies.moved.config⟩, by rw [passes.before]; rfl, fun on => ?_, fun on => ?_, fun off => ?_, ?_, ?_, ?_⟩
  · rw [una, echo, feed, on]
    rcases kind with kind | kind <;> cases h.ce_echo <;> simp [kind]
  · rw [una, freeze, on, Bool.and_true]
    congr 1
    by_cases h : r.pacer.total_bytes.val ≤ r.snd_una.val <;> simp [h] <;> omega
  · simp [freeze, feed, off]
  · rw [key]; simp [EventProof.key, phase]
  · rw [← control]
  · have line := replies.row
    simp only [replyRow, Bool.true_and] at line
    dsimp only
    rw [← control]
    dsimp only
    split at line
    · rename_i some_
      rw [ite_eq_left some_]
      exact ⟨_, _, _, _, _, at_, line⟩
    · rename_i none_
      rw [ite_eq_right none_]
      exact line

/-- A sender that sends a frame has not finished. -/
theorem Stands.sends (stands : Stands g r) (chosen : (senderState g r).pacer = .waiting) : frozen r = false := by
  have left := (send_live (stands.can_send chosen)).2.1
  have low := stands.order.una
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_of_le_of_lt low left))

/-- A sender whose timeout has come has not finished. -/
theorem Stands.expects (stands : Stands g r) {t : Nat} (due : (senderState g r).rtoDeadlineNs = some t) : frozen r = false := by
  have most := stands.order.total
  refine decide_eq_false (Nat.not_le.mpr (Nat.lt_of_lt_of_le ?_ most))
  change r.snd_una.val < g.bytes_emitted.val
  by_contra none_
  simp [senderState, none_] at due

/-! ## The next state of the checker -/

/-- **The checker accepts each step of a sender with the row of its controller**, and knows both afterwards. The premises are about
what lies outside the two rows:

* `tracked`, `continues`: the checker knows the sender and its controller, or this is the first tick.
* `card`, `names`: the card has sent the frame before this one, and the payloads of a node grow.
* `known`: the checker is told the stop time of the run, or none. -/
theorem Written.accepted {row : SenderRow} {stop : Nat} {known : Option Nat} {track : RoceEventLog.SenderTrack} {finish cut : Bool}
    {bound : U64} {x : Option DcqcnTransitionRecord} (written : Written row r r' finish cut bound x) (ready : Ready r)
    (passes : Passes row g r g' r') (traced : Traced (senderConfig r) stop (senderState g' r'))
    (known_ : known = none ∨ known = some stop)
    (tracked : Tracked ((track.flows.get? (row.nodeId, row.flowId)).bind (·.controller)) r)
    (continues : Guard.Continues row (track.flows.get? (row.nodeId, row.flowId)))
    (card : row.endNs.isSome → track.busyUntil.getD row.nodeId 0 ≤ row.key.timeNs)
    (names : ∀ previous payload, track.lastPayload.get? row.nodeId = some previous → row.emittedPayload = some payload →
      previous < payload) :
    ∃ new after, Tracked new r' ∧ RoceEventLog.checkSenderItem known track row (x.map (controllerRow · line)) = .ok after ∧
      after.flows.get? (row.nodeId, row.flowId) = some ⟨senderConfig r', senderState g' r', new, row.dataClass⟩ := by
  obtain ⟨new, join, tracked'⟩ := written.joins ready tracked
  have rate' := tracked'.rate
  rw [passes.config.2] at rate'
  obtain ⟨after, ok_, known'⟩ := passes.accepted traced known_ rfl continues tracked.rate ⟨join, rate'⟩ card names
  exact ⟨new, after, tracked', ok_, known'⟩

end RoceProof
