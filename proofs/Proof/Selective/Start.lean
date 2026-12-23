import Proof.Selective.Nack
import Proof.Selective.Gate
import Proof.Selective.Admit
import Proof.Roce.Validated

/-! # The start of a selective sender

The validator accepts an image: the sender and the receiver of each selective pair are valid
(`validated_sender`). A stage that waits is released: the shipped calls give the initial state of
the specification at the release instant (`stage_start_refines`). -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status)

private theorem passed {E : Type} {p : Prop} [Decidable p] {e : E} {k : Result (core.result.Result Unit E)}
    (run : (if p then ok (.Err e) else k) = ok (.Ok ())) : ¬p ∧ k = ok (.Ok ()) := by
  split at run
  · simp at run
  · exact ⟨‹_›, run⟩

private theorem passed' {E : Type} {p : Prop} [Decidable p] {e : E} {k : Result (core.result.Result Unit E)}
    (run : (if p then k else ok (.Err e)) = ok (.Ok ())) : p ∧ k = ok (.Ok ()) := by
  split at run
  · exact ⟨‹_›, run⟩
  · simp at run

private theorem either {E : Type} {p : Prop} [Decidable p] {k k' : Result (core.result.Result Unit E)}
    (run : (if p then k else k') = ok (.Ok ())) : p ∧ k = ok (.Ok ()) ∨ ¬p ∧ k' = ok (.Ok ()) := by
  split at run
  · exact .inl ⟨‹_›, run⟩
  · exact .inr ⟨‹_›, run⟩

/-- The validator accepts a sender that waits for its window only with an idle pacer. -/
theorem parked_idle {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} {total : U64}
    (parked : r.window_parked = true) (run : validate.selective.state_status g r s total = ok (.Ok ())) :
    r.pacer_armed = false := by
  cases armed : r.pacer_armed with
  | false => rfl
  | true =>
    exfalso
    unfold validate.selective.state_status at run
    simp only [parked, armed, ite_true] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    split_ifs at run <;> simp at run

attribute [local irreducible] validate.selective.state_status

theorem state_ends {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}
    (run : validate.selective.state g r s = ok (.Ok ())) :
    (∃ total, validate.selective.state_status g r s total = ok (.Ok ())) ∧
      roce_selective.ring_zero_outside s.pending_repairs s.repair_cursor s.high_ord = ok true := by
  unfold validate.selective.state at run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed' run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, ring, run⟩ := bind_eq_ok run
  obtain ⟨rfl, run⟩ := passed' run
  refine ⟨?_, ring⟩
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed' run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, run⟩ := passed run
    obtain ⟨_, run⟩ := passed run
    exact ⟨_, run⟩
  · obtain ⟨_, run⟩ := passed run
    exact ⟨_, run⟩

/-- The controller of a sender that waits for its release has not moved, and its window is open. -/
theorem released_controller {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}
    (run : validate.selective.unreleased g r s = ok (.Ok ())) :
    DcqcnProof.state r.controller = LeanGuard.Days.Dcqcn.pristine (DcqcnProof.cfg r.controller.config) ∧
      r.window_parked = false := by
  unfold validate.selective.unreleased at run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨open', run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨d, made, run⟩ := bind_eq_ok run
  obtain ⟨b, compared, run⟩ := bind_eq_ok run
  obtain ⟨same, -⟩ := passed run
  obtain ⟨d', made', -, start⟩ := RoceProof.pristine_refines r.controller.config
  rw [made, ok.injEq] at made'
  subst made'
  obtain ⟨b', compared', iff⟩ := RoceProof.controller_diff r.controller d
  rw [compared, ok.injEq] at compared'
  subst compared'
  exact ⟨(iff.mp (Bool.eq_false_iff.mpr same)).1.trans start, Bool.eq_false_iff.mpr open'⟩

theorem no_repairs {g r s} (h : SenderInv g r s) (none' : s.pending_repair_count.val = 0) : CursorLeMin s := by
  intro x has
  have count := h.facts.count
  rw [none'] at count
  rw [List.length_eq_zero_iff.mp count.symm] at has
  cases has

/-- **No queued repair of an accepted sender is behind its cursor.** `state` refuses such a repair. -/
theorem state_cursor {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} (h : SenderInv g r s)
    (run : validate.selective.state g r s = ok (.Ok ())) : CursorLeMin s := by
  have words := h.2.2.2.2.2.2.2.1
  have bounds := bitmapWords_bounds h.2.2.2.1 h.2.2.2.2.1
  have ring := ring_zero_outside_sound s.pending_repairs s.repair_cursor s.high_ord (by omega) (state_ends run).2
  intro x has
  rw [sliceSet_weaken_lo ring h.facts.cursorLow (by have := h.facts.span; omega), mem_sliceSet _ _ _ _ ring.1] at has
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp has).1).1

/-- What the validator proves about one selective pair. -/
structure Validated (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (gated : Bool)
    (p : RoceSelectiveReceiverState) : Prop where
  sender : SenderInv g r s
  ready : RoceProof.Ready r
  parked : r.window_parked = true → r.pacer_armed = false
  receiver : ReceiverInv p
  waiting : gated = true → validate.selective.unreleased g r s = ok (.Ok ())

/-- The state is valid when no repair is queued. An image that waits, and an image that starts, has
no queued repair. -/
theorem Validated.live {g r s gated p} (h : Validated g r s gated p) (cursor : CursorLeMin s) : Live g r s :=
  ⟨⟨h.sender, cursor, h.parked⟩, h.ready⟩

theorem Validated.start {g r s gated p} (h : Validated g r s gated p) (idle : s.pending_repair_count.val = 0) :
    Live g r s :=
  h.live (no_repairs h.sender idle)

set_option hygiene false in
/-- One check of the validator returned no error. -/
local macro "rule " fact:ident : tactic => `(tactic| (
  obtain ⟨answer, asked, run⟩ := bind_eq_ok run
  cases answer
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have $fact := asked))

/-- An image that the validator accepted starts in a valid state: the sender, its controller and the
receiver. -/
theorem validated_sender {T B R P : Type} (ft : core.ops.function.FnOnce T (Option U64) Usize)
    (fb : core.ops.function.FnOnce B Unit Bool) (fr : core.ops.function.Fn R (Option U64) U64)
    (fp : core.ops.function.FnOnce P Unit (Option RoceSelectiveReceiverState))
    {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} {gated reverse : Bool} {stop : U64}
    {first : Option U64} {resident : Option PacketDescriptor} {ticks : T} {blocked : B} {timers : R} {peer : P}
    (mode : validate.qp.mode r = ok (.Ok ())) (config : r.controller.config.validate = ok (.Ok ()))
    (check : r.controller.validate_state = ok (.Ok ()))
    (run : validate.selective.validate_sender ft fb fr fp g r s gated stop first resident ticks blocked timers
      reverse peer = ok (.Ok ())) :
    ∃ p, fp.call_once peer () = ok (some p) ∧ Validated g r s gated p := by
  have ready := RoceProof.controller_ready r mode config check
  unfold validate.selective.validate_sender at run
  rule stated
  rule _checked
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  rule _checked
  rule _checked
  rule _checked
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨-, run⟩ := passed' run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  rule timed
  have sender := (validate_selective_state_timeout_admits ready.maximum stated timed).1
  obtain ⟨⟨_, status⟩, _⟩ := state_ends stated
  have parked := fun waits => parked_idle waits status
  rcases either run with ⟨waits, run⟩ | ⟨free, run⟩
  · rule unreleased
    obtain ⟨-, run⟩ := passed' run
    obtain ⟨p, read, run⟩ := bind_eq_ok run
    cases p with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some p =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨p, read, sender, ready, parked,
      (validate_selective_receiver_admits sender.facts.mtu sender.facts.total sender.facts.reorder
        sender.facts.reorderMax run).1, fun _ => unreleased⟩
  · obtain ⟨-, run⟩ := passed' run
    obtain ⟨p, read, run⟩ := bind_eq_ok run
    cases p with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some p =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨p, read, sender, ready, parked,
      (validate_selective_receiver_admits sender.facts.mtu sender.facts.total sender.facts.reorder
        sender.facts.reorderMax run).1, fun waits => absurd waits free⟩

/-- A stage that waits for its release: the sender is the waiting sender of the specification, and
its controller has not moved. -/
structure Waits (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (ackSize : Nat) : Prop where
  live : Live g r s
  view : selectiveSenderState g r s = initialSender (selectiveConfig r s ackSize) 0 true
  fresh : DcqcnProof.state r.controller = LeanGuard.Days.Dcqcn.pristine (DcqcnProof.cfg r.controller.config)
  unparked : r.window_parked = false

theorem Validated.waits {g r s gated p} (h : Validated g r s gated p) (gate : gated = true) (ackSize : Nat) :
    Waits g r s ackSize := by
  obtain ⟨cursor, view⟩ := validate_selective_unreleased_admits (ackSize := ackSize) h.sender (h.waiting gate)
  exact ⟨h.live cursor, view, (released_controller (h.waiting gate)).1, (released_controller (h.waiting gate)).2⟩

/-- The release of a stage that waits, at the instant `now`: the sender becomes the initial sender
of the specification, and its first pacing tick is due at `now`. -/
theorem stage_start_refines {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s : RoceSelectiveSenderState}
    {ackSize : Nat} {host : NodeId} {now : U64} {child : Option ChildEmission} {st : GeneratorStatus}
    (h : Waits g r s ackSize) (kind : g.kind = .Roce r) (kind' : g'.kind = .Roce r')
    (start : scalar.stage.start_roce g host now = ok (child, g'))
    (armed : selective_armed_status r' s = ok st) :
    child = some { target := host, kind := .PacingTimer, payload := r.pacing_timer_payload, time_ns := now } ∧
    selectiveConfig r' s ackSize = selectiveConfig r s ackSize ∧
    selectiveSenderState { g' with next_emission := { g'.next_emission with status := st } } r' s =
      initialSender (selectiveConfig r s ackSize) now.val false ∧
    Live { g' with next_emission := { g'.next_emission with status := st } } r' s := by
  simp only [scalar.stage.start_roce, kind] at start
  obtain ⟨gs, -, start⟩ := bind_eq_ok start
  simp only [ok.injEq, Prod.mk.injEq] at start
  obtain ⟨rfl, rfl⟩ := start
  simp only [FlowGeneratorKind.Roce.injEq] at kind'
  subst kind'
  have facts := h.live.valid.inv.facts
  have valid : ∀ n k, SenderInv {g with next_emission := n, kind := k}
      {r with pacer := {r.pacer with first_pacing_time_ns := now}, pacer_armed := true} s :=
    fun _ _ => facts_iff.mpr {facts with}
  obtain ⟨st', chosen, value⟩ := selective_armed_status_refines (ackSize := ackSize)
    (valid g.next_emission g.kind) h.live.valid.cursor
  rw [armed, ok.injEq] at chosen
  subst chosen
  have rated : r.controller.current_rate_bps.val = r.controller.config.initial_rate_bps.val :=
    congrArg LeanGuard.Days.Dcqcn.State.currentRateBps h.fresh
  refine ⟨rfl, rfl, ?_, ⟨⟨valid _ _, h.live.valid.cursor, fun waits => ?_⟩, ?_⟩⟩
  · have x := h.view
    simp only [selectiveSenderState, initialSender, SelectiveSenderState.mk.injEq, ite_true] at x value
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, -, -, -, a14⟩ := x
    rw [a1, a2] at a3 a4
    have pace : ∀ q, selectivePacer true false q = .armed := by simp [selectivePacer]
    simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a14, pace, reduceCtorEq, ite_false, rated] at value
    simp only [selectiveSenderState, initialSender, SelectiveSenderState.mk.injEq, Bool.false_eq_true, ite_false,
      a1, a2, a3, a4, a5, a6, a7, a8, a9, a14, pace, reduceCtorEq, true_and, and_true]
    exact value
  · exact absurd waits (by simp [h.unparked])
  · exact h.live.ready.follows rfl rfl rfl h.live.ready.alpha h.live.ready.dormant h.live.ready.fixed

/-! ## From one step to the next -/

/-- A tick that arrives finds a valid state and a sender that the window does not park. -/
theorem Live.arrived {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} (l : Live g r s)
    (armed : r.pacer_armed = true) :
    Live g {r with pacer_armed := false} s ∧ r.window_parked = false := by
  have free : r.window_parked = false := by
    cases w : r.window_parked
    · rfl
    · exact absurd (l.valid.parked w) (by simp [armed])
  exact ⟨⟨⟨l.valid.inv, l.valid.cursor, fun _ => rfl⟩, ⟨l.ready.valid, l.ready.alpha, l.ready.dormant, l.ready.fixed⟩⟩, free⟩

/-- A tick keeps the whole sender valid: the next step of any kind starts from its result. -/
theorem Ticked.live {g g' r r' s s' ack node count next sourced next' sourced' step out floored}
    (h : Ticked g g' r r' s s' ack node count next sourced next' sourced' step out floored) (ready : RoceProof.Ready r) :
    Live g' r' s' := by
  obtain ⟨c, p, d, a, w, same⟩ := h.frame.sender
  refine ⟨h.valid, ?_⟩
  subst same
  exact ⟨ready.valid, ready.alpha, ready.dormant, ready.fixed⟩

/-- The last part of a tick that the link lets through, after the choice of the packet. -/
private theorem last_window {c : Config} {b now due : Nat} {w : Bool}
    {t : SelectiveSenderState × Option LeanGuard.Days.Roce.Emission × Option Nat} :
    let u := if hasSendWork c t.1 then
        if w then
          if (t.2.1.isSome && selectiveWindowBound c b t.1 && !(c.sender.variableWindow && decide (due ≤ now + c.sender.pacingIntervalNs)) &&
              (t.1.activeTimer.map ActiveTimer.deadlineNs != some (now + c.sender.pacingIntervalNs))) = true then
            ({ t.1 with pacer := .parked, nextTickNs := none }, some (now + c.sender.pacingIntervalNs), Status.blocked)
          else ({ t.1 with pacer := .armed, nextTickNs := some (now + c.sender.pacingIntervalNs) }, some (now + c.sender.pacingIntervalNs), Status.blocked)
        else ({ t.1 with pacer := .stopped, nextTickNs := some (now + c.sender.pacingIntervalNs) }, some (now + c.sender.pacingIntervalNs), Status.stopped)
      else ({ t.1 with pacer := .parked, nextTickNs := none }, none, Status.blocked)
    waitsOn c (settleSelective c b u.1 u.2.2) = true → selectiveWindowBound c b (settleSelective c b u.1 u.2.2) = true := by
  obtain ⟨sent, emission, armed⟩ := t
  dsimp only
  intro waits
  split at waits
  · rename_i work
    rw [ite_eq_left work]
    cases w with
    | false => exact absurd rfl (settle_waits_at waits).2.2
    | true =>
      simp only [ite_true] at waits ⊢
      split at waits
      · rename_i shut
        rw [ite_eq_left shut]
        simp only [Bool.and_eq_true] at shut
        exact shut.1.1.2
      · exact absurd rfl (settle_waits_at waits).1
  · rename_i none'
    exact absurd (settle_waits_at waits).2.1 none'

/-- **A tick that the link lets through leaves a sender without a next tick only at its closed window**, or when there is nothing
to send. -/
theorem open_window {c : Config} {b now due : Nat} {w : Bool} {x : SelectiveSenderState}
    (waits : waitsOn c (onTick c b now due w x).state = true) : selectiveWindowBound c b (onTick c b now due w x).state = true := by
  unfold onTick at waits ⊢
  dsimp only at waits ⊢
  split at waits
  · rename_i ends
    obtain ⟨-, work, -⟩ := settle_waits_at waits
    have work : hasSendWork c x = true := work
    simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at work
    rw [work.1.1, work.1.2] at ends; cases ends
  rename_i going
  rw [ite_eq_right going]
  split at waits
  · rename_i shut
    rw [ite_eq_left shut]
    exact shut
  rename_i free
  rw [ite_eq_right free]
  exact last_window waits

/-- After a tick that the link lets through, the sender does not wait for the link. -/
theorem Ticked.open_held {g g' r r₀ r' s s' ack node count next sourced next' sourced' step} {now due : Nat} {w : Bool}
    (h : Ticked g g' r₀ r' s s' ack node count next sourced next' sourced' step
      (onTick (selectiveConfig r s ack) (rate r₀) now due w (selectiveSenderState g r₀ s))
      (tickFloor (selectiveConfig r s ack) (rate r₀) now
        (onTick (selectiveConfig r s ack) (rate r₀) now due w (selectiveSenderState g r₀ s))))
    (config : selectiveConfig r' s' ack = selectiveConfig r s ack) : ¬Held g' r' s' := by
  rintro ⟨waits, free⟩
  have waits : waitsOn (selectiveConfig r' s' ack) (selectiveSenderState g' r' s') = true := waits
  rw [h.state, config] at waits
  have none' := h.floor
  unfold SelectiveProof.floor at none'
  rw [free] at none'
  unfold tickFloor at none'
  have bound := open_window waits
  simp only [waitsOn, Bool.and_eq_true, decide_eq_true_eq] at waits
  rw [ite_eq_right (by simp), ite_eq_left ⟨waits.1, waits.2, bound⟩] at none'
  cases none'

/-- After a tick that the link stops, the sender waits exactly if it has data to send. -/
theorem Ticked.blocked_held {g g' r r₀ r' s s' ack node count next sourced next' sourced' step} {b : Nat}
    (h : Ticked g g' r₀ r' s s' ack node count next sourced next' sourced' step
      (onBlockedTick (selectiveConfig r s ack) b (selectiveSenderState g r₀ s)) none)
    (config : selectiveConfig r' s' ack = selectiveConfig r s ack) :
    Held g' r' s' ↔ hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r₀ s) = true := by
  have free : r'.window_parked = false := by
    have := h.floor
    unfold SelectiveProof.floor at this
    cases w : r'.window_parked <;> simp [w] at this ⊢
  change waitsOn (selectiveConfig r' s' ack) (selectiveSenderState g' r' s') = true ∧ _ ↔ _
  rw [h.state, config, and_iff_left free]
  unfold onBlockedTick
  dsimp only
  constructor
  · exact fun waits => (settle_waits_at waits).2.1
  · intro work
    simp only [waitsOn, Bool.and_eq_true, decide_eq_true_eq, settle_work]
    refine ⟨?_, work⟩
    have live : (selectiveSenderState g r₀ s).exhausted = false := by
      simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at work
      exact work.1.1
    rw [settle_parked _ _ {selectiveSenderState g r₀ s with pacer := .parked, nextTickNs := none} _ work (by simp), live]
    simp

end SelectiveProof
