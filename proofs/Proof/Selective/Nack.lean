import Proof.Selective.Ack

/-! # The NACK of a selective sender

`nack_refines`: the shipped `scalar.selective.feedback_nack` is `onNack` of the specification. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open dcqcn (DcqcnController DcqcnAdvance DcqcnTransitionKind DcqcnTransitionRecord)
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status)

/-- `onNack` in the parts that the shipped code computes one by one. -/
theorem onNack_parts (c : Config) (b now due : Nat) (nack : SelectiveNack) (within : Bool) (floor : Option Nat)
    (s : SelectiveSenderState) (sent : nack.targetOrd < s.highOrd)
    (whole : nack.targetPsn = psnOfOrd c.sender.mtuBytes nack.targetOrd) :
    onNack c b now due nack within floor s = some (
      if (s.exhausted || isComplete c s) = true then ⟨settleSelective c b s s.status, none, ⟨none, none⟩, none⟩
      else if (decide (nack.targetOrd < s.unaOrd) || mem nack.targetOrd s.acked ||
          mem nack.targetOrd s.pendingRepairs) = true then
        let y := echoRearm c now due (nack.ceEcho && c.sender.congestionControl = .dcqcn) within floor s
        ⟨settleSelective c b y.1 y.1.status, none, ⟨none, none⟩, y.2⟩
      else if (decide (nack.targetOrd = s.unaOrd) && decide (s.retryCount ≥ c.retryLimit)) = true then
        ⟨settleSelective c b (endUpdate true s).1 .stopped, none, (endUpdate true s).2, none⟩
      else
        let x := nackUpdate c now nack.targetOrd s
        let y := restartFeedback c b now due within floor x.1
        ⟨settleSelective c b y.1 y.1.status, none, x.2, y.2⟩) := by
  unfold onNack
  dsimp only
  rw [ite_eq_right (by simp [whole, sent])]
  by_cases idle : (s.exhausted || isComplete c s) = true
  · rw [ite_eq_left idle, ite_eq_left idle]
  rw [ite_eq_right idle, ite_eq_right idle]
  by_cases stale : (decide (nack.targetOrd < s.unaOrd) || mem nack.targetOrd s.acked ||
      mem nack.targetOrd s.pendingRepairs) = true
  · rw [ite_eq_left stale, ite_eq_left stale]
    unfold echoRearm
    cases floor with
    | none => rfl
    | some f => dsimp only
  rw [ite_eq_right stale, ite_eq_right stale]
  by_cases last : (decide (nack.targetOrd = s.unaOrd) && decide (s.retryCount ≥ c.retryLimit)) = true
  · rw [ite_eq_left last, ite_eq_left last]
    rfl
  rw [ite_eq_right last, ite_eq_right last]
  have full : (insertOrd nack.targetOrd s.pendingRepairs).isEmpty = false := by
    cases empty : insertOrd nack.targetOrd s.pendingRepairs with
    | cons a l => rfl
    | nil =>
      have := mem_insertOrd nack.targetOrd nack.targetOrd s.pendingRepairs
      rw [empty] at this
      simp [mem] at this
  have work : hasSendWork c (nackUpdate c now nack.targetOrd s).1 = true := by
    have idle : (s.exhausted || isComplete c s) = false := Bool.eq_false_iff.mpr idle
    simp only [Bool.or_eq_false_iff] at idle
    change (!s.exhausted && !isComplete c s && (!(insertOrd nack.targetOrd s.pendingRepairs).isEmpty || _)) = true
    rw [idle.1, idle.2, full]; rfl
  have open' : selectiveWindowBound c b (nackUpdate c now nack.targetOrd s).1 = false := by
    change ((insertOrd nack.targetOrd s.pendingRepairs).isEmpty && _ && _) = false
    rw [full]; rfl
  have pick : restartFeedback c b now due within floor (nackUpdate c now nack.targetOrd s).1 =
      let x := (nackUpdate c now nack.targetOrd s).1
      if x.pacer = .armed then (x, none)
      else match floor with
        | some f => if now ≤ f then
            if within then ({ x with pacer := .armed, nextTickNs := some f }, some f)
            else ({ x with pacer := .stopped, nextTickNs := some f, status := .stopped }, some f)
          else restartSelective c now within true x
        | none => restartSelective c now within false x := by
    unfold restartFeedback
    dsimp only
    rw [work, open']
    by_cases armed : (nackUpdate c now nack.targetOrd s).1.pacer = .armed
    · rw [ite_eq_left armed, ite_eq_left (by rw [armed]; rfl)]
    · rw [ite_eq_right armed, ite_eq_right (by simpa using armed)]
      cases floor <;> rfl
  rw [pick]
  rfl

theorem note_plain {α : Type} {f : Option DcqcnTransitionRecord → α} {y : α} {full fed : Bool} {k : DcqcnAdvance}
    {record : DcqcnTransitionKind → Result DcqcnTransitionRecord} (run : (if full then
        if fed then do
          let kind ← if fed then ok DcqcnTransitionKind.Feedback else ok DcqcnTransitionKind.Advance
          let made ← record kind
          ok (f (some made))
        else do
          let b ← DcqcnAdvance.applied_rate_change k
          if b then do
            let kind ← if fed then ok DcqcnTransitionKind.Feedback else ok DcqcnTransitionKind.Advance
            let made ← record kind
            ok (f (some made))
          else ok (f none)
      else ok (f none)) = ok y) : ∃ o, y = f o := by
  split_ifs at run
  · obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact ⟨_, (ok_eq run).symm⟩
  · obtain ⟨b, -, run⟩ := bind_eq_ok run
    split_ifs at run
    · obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      exact ⟨_, (ok_eq run).symm⟩
    · exact ⟨_, (ok_eq run).symm⟩
  · exact ⟨_, (ok_eq run).symm⟩

/-- The status that the last call of the step starts from. -/
theorem parked_step (ended : Bool) (g : FlowGeneratorState) :
    (if ended then ok (g, GeneratorStatus.Stopped) else ok (g, g.next_emission.status)) =
      (ok (g, if ended then GeneratorStatus.Stopped else g.next_emission.status) :
        Result (FlowGeneratorState × GeneratorStatus)) := by
  cases ended <;> rfl

/-- The echo after the last retry: the code asks for the mode only once. -/
theorem echo_step_last {α : Type} {f : Bool → α} {y : α} {echo done ended mode : Bool} {p : Result Bool}
    (known : p = ok done) (run : (if echo then do
        let b ← p
        if b then ok (f false) else do
          let b2 ← if ended then ok false else ok mode
          ok (f b2)
      else ok (f false)) = ok y) :
    y = f (echo && !done && !ended && mode) := by
  simp only [known, bind_ok] at run
  cases echo <;> cases done <;> cases ended <;> simp_all

set_option hygiene false in
/-- The last steps of every branch. -/
local macro "nack_end" : tactic => `(tactic| (
  simp only [uncurry_apply_pair, parked_step, bind_ok] at run
  obtain ⟨G, settled, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  have ends : o.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, t⟩ ∧ g' = {G with kind := .Roce r2} ∧
      r' = r2 ∧ s' = s1 := by
    cases before with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨rfl, rfl, rfl, rfl⟩
    | some b =>
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨rfl, rfl, rfl, rfl⟩
  clear run))

set_option hygiene false in
/-- The steps after the choice of the pacer, for a sender that goes on. -/
local macro "nack_tail" look:term : tactic => `(tactic| (
  obtain ⟨_, step, run⟩ := bind_eq_ok run
  first
    | obtain rfl := echo_step (known _ _ _ _) step
    | obtain rfl := echo_step_with (known _ _ _ _) step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨g2, r2, k2, t⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨d, two, looked⟩ := feed_look $look step
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, step, run⟩ := bind_eq_ok run
  obtain ⟨dtr, rfl⟩ := note_plain (f := fun z => (r2, packet, z)) step
  nack_end))

theorem nack_refines {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}
    {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : RoceAckHeader} {cls : U8}
    {stop : U64} {full : Bool} {o : SelectiveFeedbackResult} (ack : Nat) (l : Live g r s)
    (run : feedback_nack g r s node parent packet hdr cls stop full = ok (.Ok o, g', r', s')) :
    let c := selectiveConfig r s ack
    let x := selectiveSenderState g r s
    let now := parent.key.time_ns.val
    ∃ within out, onNack c (rate r') now (due r') (nackOf r hdr) within (floor g r) x = some out ∧
      Reacted g g' r r' s s' stop.val within o.timers.tick_ns out ∧
      ⟨o.timers.superseded_ns.map UScalar.val, o.timers.timer_ns.map UScalar.val⟩ = out.timerChange ∧
      Controlled r r'.controller (reactTo r (!s.exhausted && s'.exhausted && RoceProof.enabled r)
        (hdr.ce_echo && !isComplete c out.state && !s'.exhausted && RoceProof.enabled r) now
        (if isComplete c x || s.exhausted then DcqcnProof.state r.controller
          else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
            (DcqcnProof.state r.controller) now).1)) := by
  intro c x now
  unfold feedback_nack at run
  obtain ⟨⟨n, g1⟩, counted, run⟩ := bind_eq_ok run
  simp only [uncurry_apply_pair] at run
  cases n with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok n =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have counted : ∃ n, g1 = {g with feedback := {g.feedback with arrivals := n}} := noted counted
  obtain ⟨n, rfl⟩ := counted
  obtain ⟨before, -, run⟩ := bind_eq_ok run
  rw [is_complete_refines (ackSize := ack) l.valid.inv] at run
  simp only [bind_ok] at run
  obtain ⟨⟨s0, fixed⟩, choice, run⟩ := bind_eq_ok run
  have choice : s0 = s ∧ fixed = (isComplete c x || s.exhausted) := by
    cases done : isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) <;>
      simp only [done, Bool.false_eq_true, ite_false, ite_true, ok.injEq, Prod.mk.injEq] at choice <;>
      simp [← choice.1, ← choice.2]
  obtain ⟨rfl, rfl⟩ := choice
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨a, c0⟩, advanced, run⟩ := bind_eq_ok run
  obtain ⟨control, late⟩ := advance_refines l.ready advanced
  simp only [uncurry_apply_pair] at run
  obtain ⟨advance, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨u, r1, s1⟩, applied, run⟩ := bind_eq_ok run
  simp only [uncurry_apply_pair] at run
  cases u with
  | Err e => simp at run
  | Ok u =>
  cases u with
  | none => simp at run
  | some u =>
  dsimp only at run
  have l1 : Live {g with feedback := {g.feedback with arrivals := n}} r s0 :=
    ⟨⟨facts_iff.mpr {l.valid.inv.facts with}, l.valid.cursor, l.valid.parked⟩, l.ready⟩
  have moved := control.live l1
  obtain ⟨⟨sent, whole⟩, did⟩ := nack_applied ack moved.valid applied
  rw [control.selective] at whole did
  have after := did.applied.live did.inv did.cursor moved
  have config := (did.applied.config ack).trans (control.selective ack)
  have mode : RoceProof.enabled r1 = RoceProof.enabled r := by
    obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := did.applied; rfl
  have held : r1.controller = c0 := by
    obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := did.applied; rfl
  let X := selectiveSenderState {g with feedback := {g.feedback with arrivals := n}} r1 s1
  have known : ∀ d f a w, is_complete {r1 with
      controller := d, pacer := {r1.pacer with first_pacing_time_ns := f}, pacer_armed := a, window_parked := w} s1 =
        ok (isComplete c X) := by
    intro d f a w
    have := is_complete_refines (ackSize := ack) did.inv
    rw [config] at this
    exact this
  have done : isComplete c X = isComplete c x := by
    change decide (s1.una_ord.val ≥ _) = decide (s0.una_ord.val ≥ _)
    rw [did.una]
  let N := nackOf r hdr
  let I := x.exhausted || isComplete c x
  let S := decide (N.targetOrd < x.unaOrd) || mem N.targetOrd x.acked || mem N.targetOrd x.pendingRepairs
  let L := decide (N.targetOrd = x.unaOrd) && decide (x.retryCount ≥ c.retryLimit)
  have scheduled : u.scheduled_repair = (!I && !S && !L) := did.scheduled
  have final : u.exhausted_now = (!I && !S && L) := did.ended
  have parts : ∀ b due within f, onNack c b now due N within f x = some (
      if I = true then ⟨settleSelective c b x x.status, none, ⟨none, none⟩, none⟩
      else if S = true then
        let y := echoRearm c now due (N.ceEcho && c.sender.congestionControl = .dcqcn) within f x
        ⟨settleSelective c b y.1 y.1.status, none, ⟨none, none⟩, y.2⟩
      else if L = true then ⟨settleSelective c b (endUpdate true x).1 .stopped, none, (endUpdate true x).2, none⟩
      else
        let z := nackUpdate c now N.targetOrd x
        let y := restartFeedback c b now due within f z.1
        ⟨settleSelective c b y.1 y.1.status, none, z.2, y.2⟩) := fun b due within f =>
    onNack_parts c b now due N within f x sent whole
  have calm : ¬u.exhausted_now = true → ¬u.scheduled_repair = true → (I || S) = true := by
    intro a b
    rw [final] at a
    rw [scheduled] at b
    revert a b
    cases I <;> cases S <;> cases L <;> simp
  by_cases over : u.exhausted_now = true
  · rw [ite_eq_left over, mode_test] at run
    simp only [bind_ok] at run
    obtain ⟨_, step, run⟩ := bind_eq_ok run
    obtain ⟨d0, k0, rfl, one⟩ := settle_step step
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, step, run⟩ := bind_eq_ok run
    obtain rfl := echo_step_last (known _ _ _ _) step
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨g2, r2, k2, t⟩, step, run⟩ := bind_eq_ok run
    obtain ⟨d, two, looked⟩ := feed_look look_plain step
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, step, run⟩ := bind_eq_ok run
    obtain ⟨dtr, rfl⟩ := note_step (f := fun z => (r2, packet, z)) step
    nack_end
    obtain ⟨arm, dead, state, sup⟩ := did.final over
    have silent : (hdr.ce_echo && !isComplete c X && !s1.exhausted && RoceProof.enabled r1) = false := by
      rw [dead]; simp
    rw [silent] at two looked
    obtain ⟨rfl, rfl, rfl⟩ := looked.off (by simp)
    simp only [Bool.false_eq_true, ite_false] at two
    subst two
    obtain ⟨timers, rfl, rfl, rfl⟩ := ends
    rw [dead] at settled
    simp only [ite_true] at settled
    rw [final] at over
    have which : I = false ∧ S = false ∧ L = true := by
      revert over
      cases I <;> cases S <;> cases L <;> simp
    have alive : s0.exhausted = false := by
      have := which.1
      simp only [I, Bool.or_eq_false_iff] at this
      exact this.1
    have open' : (isComplete c x || s0.exhausted) = false := by
      rw [Bool.or_comm]; exact which.1
    rw [held] at one
    obtain ⟨closed, still, -⟩ := control_steps (froze := RoceProof.enabled r1) (fed := false) control
      (fun _ => late open') (fun _ => rfl) (fun no => by cases no) one rfl
    have inv' : SenderInv {g with feedback := {g.feedback with arrivals := n}} {r1 with controller := d} s' :=
      facts_iff.mpr {did.inv.facts with rate := (by rw [closed.config, ← control.config, ← held]; exact did.inv.facts.rate)}
    have live' : Live {g with feedback := {g.feedback with arrivals := n}} {r1 with controller := d} s' := by
      refine ⟨⟨inv', did.cursor, after.valid.parked⟩, ?_⟩
      obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := did.applied
      exact closed.ready.follows rfl rfl rfl closed.ready.alpha closed.ready.dormant closed.ready.fixed
    have config' : selectiveConfig {r1 with controller := d} s' ack = c := by
      obtain ⟨⟨_, _, _, rfl, -⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩ := did.applied
      exact closed.selective ack
    have arm' := did.applied.armed
    obtain ⟨view, fine⟩ := settles_end (r1 := {r1 with controller := d}) (x := x) (cancel := true) ack inv' did.cursor dead
      (state_armed.trans (by rw [arm'])) (fun on => next_armed (arm'.symm.trans on)) ⟨_, _, state⟩ settled
      (.Roce {r1 with controller := d})
    rw [config'] at view
    refine ⟨false, _, parts _ _ _ _, ?_⟩
    rw [which.1, which.2.1, which.2.2]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    refine ⟨⟨view, ?_, fun q no => (by cases no), ⟨⟨fine, did.cursor, live'.valid.parked⟩, live'.ready⟩, rfl, config_any config', held_off view (config_any config' 0) (view ▸ dead_waits _ dead)⟩, ?_, ?_⟩
    · rw [timers]
      exact (armedTick_kept (before := x) (settle_armed _ _ (endUpdate true x).1 _)).symm
    · rw [timers]
      dsimp only
      rw [sup, arm]
      rfl
    · rw [alive, dead, ← mode]
      simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false, Bool.true_and]
      rw [alive] at closed
      exact closed
  have same_end : s1.exhausted = s0.exhausted := by
    by_cases repair : u.scheduled_repair = true
    · rw [(did.repair repair).2.1]
      rw [repair] at scheduled
      cases off : s0.exhausted with
      | false => rfl
      | true =>
        have : I = true := by change (s0.exhausted || _) = true; rw [off]; rfl
        rw [this] at scheduled; cases scheduled
    · rw [(did.same (by
        exact calm over repair)).2.1]
  let C := hdr.ce_echo && !isComplete c X && !s1.exhausted && RoceProof.enabled r1
  have C_live : C = true → isComplete c X = false ∧ s1.exhausted = false ∧ RoceProof.enabled r = true := by
    intro yes
    simp only [C, Bool.and_eq_true, Bool.not_eq_true', mode] at yes
    exact ⟨yes.1.1.2, yes.1.2, yes.2⟩
  have quiet : C = true → (isComplete c x || s0.exhausted) = false := by
    intro yes
    obtain ⟨a, b, -⟩ := C_live yes
    rw [← done, a, ← same_end, b]; rfl
  have steps : ∀ {d}, (if C then ∃ a, DcqcnController.on_feedback r1.controller parent.key.time_ns = ok (a, d)
        else d = r1.controller) →
      Controlled r d (reactTo r false C now (if (isComplete c x || s0.exhausted) = true then DcqcnProof.state r.controller
          else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
            (DcqcnProof.state r.controller) now).1)) ∧
        rate {r1 with controller := d} = rate r1 ∧ due {r1 with controller := d} ≤ due r1 := by
    intro d two
    rw [held] at two
    obtain ⟨a, b, e⟩ := control_steps (froze := false) (d0 := c0) control (fun yes => late (quiet yes)) (fun no => by cases no)
      (fun yes => by
        have := (C_live yes).2.2
        cases kind : r.congestion_control <;> simp [RoceProof.enabled, senderConfig, kind] at this ⊢) rfl two
    refine ⟨a, ?_, ?_⟩
    · change d.current_rate_bps.val = r1.controller.current_rate_bps.val
      rw [held]; exact b
    · change DcqcnProof.due d ≤ DcqcnProof.due r1.controller
      rw [held]; exact e rfl
  have live1 : ∀ {d y}, Controlled r d y →
      Live {g with feedback := {g.feedback with arrivals := n}} {r1 with controller := d} s1 := by
    intro d y h
    refine Controlled.live (x := y) ⟨h.config.trans (by rw [held]; exact control.config.symm), h.view, ?_⟩ after
    obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := did.applied
    exact h.ready.follows rfl rfl rfl h.ready.alpha h.ready.dormant h.ready.fixed
  let Y : Nat → Bool → SelectiveSenderState × Option Nat := fun sooner within =>
    if u.scheduled_repair then restartFeedback c (rate r1) now sooner within
      (floor {g with feedback := {g.feedback with arrivals := n}} r1) X
    else echoRearm c now sooner C within (floor {g with feedback := {g.feedback with arrivals := n}} r1) X
  have finish : ∀ {d g2 r2 t within G}, (if C then ∃ a, DcqcnController.on_feedback r1.controller parent.key.time_ns = ok (a, d)
        else d = r1.controller) →
      Chosen {g with feedback := {g.feedback with arrivals := n}} g2 r1 r2 d s1 stop.val within t (Y (due r2) within) →
      settle_selective_sender g2 r2 s1 (if s1.exhausted then .Stopped else g2.next_emission.status) = ok G →
      (o.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, t⟩ ∧ g' = {G with kind := .Roce r2} ∧ r' = r2 ∧ s' = s1) →
      ∃ within out, onNack c (rate r') now (due r') N within (floor g r) x = some out ∧
        Reacted g g' r r' s0 s' stop.val within o.timers.tick_ns out ∧
        ⟨o.timers.superseded_ns.map UScalar.val, o.timers.timer_ns.map UScalar.val⟩ = out.timerChange ∧
        Controlled r r'.controller (reactTo r (!s0.exhausted && s'.exhausted && RoceProof.enabled r)
          (hdr.ce_echo && !isComplete c out.state && !s'.exhausted && RoceProof.enabled r) now
          (if isComplete c x || s0.exhausted then DcqcnProof.state r.controller
            else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
              (DcqcnProof.state r.controller) now).1)) := by
    rintro d g2 r2 t within G two chosen settled ⟨timers, rfl, rfl, rfl⟩
    obtain ⟨moved', pace, -⟩ := steps two
    obtain ⟨view, live', tick⟩ := chosen.settled ack (moved'.config.trans (by rw [held]; exact control.config.symm))
      (fun live => by rw [live]; rfl) settled
    rw [config] at view tick
    have kept : selectiveConfig r' s' ack = c := by
      refine Eq.trans ?_ config
      obtain ⟨_, _, _, eq⟩ := chosen.sender
      rw [eq]
      exact congrArg (fun z => Config.mk z ack s'.reorder_packets.val s'.retry_limit.val)
        (RoceProof.same_config r1 d (moved'.config.trans (by rw [held]; exact control.config.symm)))
    have ctl : r'.controller = d := by obtain ⟨_, _, _, eq⟩ := chosen.sender; rw [eq]
    have paced : rate r' = rate r1 := by rw [← pace]; change r'.controller.current_rate_bps.val = _; rw [ctl]
    have same' : isComplete c (settleSelective c (rate r') (Y (due r') within).1 (Y (due r') within).1.status) =
        isComplete c X := by
      rw [← chosen.state]; rfl
    refine ⟨within, ⟨settleSelective c (rate r') (Y (due r') within).1 (Y (due r') within).1.status, none,
      ⟨u.superseded_deadline_ns.map UScalar.val, u.armed_deadline_ns.map UScalar.val⟩, (Y (due r') within).2⟩, ?_, ?_, ?_, ?_⟩
    · rw [parts]
      by_cases repair : u.scheduled_repair = true
      · obtain ⟨parks, -, state, time⟩ := did.repair repair
        have state : X = (nackUpdate c now N.targetOrd x).1 := state
        have time : _ = (nackUpdate c now N.targetOrd x).2 := time
        have still : floor {g with feedback := {g.feedback with arrivals := n}} r1 = floor g r := by
          unfold floor; rw [parks]
        rw [repair] at scheduled
        have no : I = false ∧ S = false ∧ L = false := by
          revert scheduled
          cases I <;> cases S <;> cases L <;> simp
        rw [no.1, no.2.1, no.2.2]
        simp only [Bool.false_eq_true, ite_false]
        rw [← state, ← time, paced]
        have pick : Y (due r') within = restartFeedback c (rate r1) now (due r') within (floor g r) X := by
          simp only [Y, repair, ite_true, still]
        rw [← pick]
      · have quiet' : (I || S) = true := calm over repair
        obtain ⟨eq, eq', sup, arm⟩ := did.same quiet'
        have still : floor {g with feedback := {g.feedback with arrivals := n}} r1 = floor g r := by
          unfold floor; rw [eq]
        have X_is : X = x := by
          change selectiveSenderState _ r1 s' = _
          rw [eq, eq']; rfl
        have pick : Y (due r') within = echoRearm c now (due r') C within (floor g r) x := by
          simp only [Y, repair, ite_false, still, X_is, Bool.false_eq_true]
        rw [pick, sup, arm]
        by_cases idle : I = true
        · have : C = false := Bool.eq_false_iff.mpr fun yes => by
            have := quiet yes
            rw [Bool.or_comm] at this
            have idle : (s0.exhausted || isComplete c x) = true := idle
            rw [this] at idle; cases idle
          rw [ite_eq_left idle, this, echoRearm_off]
          rfl
        · have stale : S = true := by
            revert quiet' idle; cases I <;> simp
          rw [ite_eq_right idle, ite_eq_left stale]
          have : C = (N.ceEcho && c.sender.congestionControl = .dcqcn) := by
            have idle : (s0.exhausted || isComplete c x) = false := Bool.eq_false_iff.mpr idle
            simp only [Bool.or_eq_false_iff] at idle
            simp only [C, done, same_end, idle.1, idle.2, mode, Bool.not_false, Bool.and_true]
            rfl
          rw [this]
          rfl
    · refine ⟨view, ?_, chosen.stop, live', rfl, config_any (ack := ack) kept, ?_⟩
      · rw [timers]
        refine tick.trans (armedTick_before ?_)
        rw [state_armed, state_armed, did.applied.armed]
      by_cases waits : waitsOn (selectiveConfig r s0 0) (settleSelective c (rate r') (Y (due r') within).1 (Y (due r') within).1.status) = true
      case neg => exact held_off view (config_any (ack := ack) kept 0) waits
      have rested : Rested c (Y (due r') within).1 := settle_waits waits
      obtain ⟨window, is⟩ := chosen.rests (by rw [config_any (ack := ack) config 0]; exact rested)
      by_cases repair : u.scheduled_repair = true
      · obtain ⟨parks, -⟩ := did.repair repair
        refine held_on view (config_any (ack := ack) kept 0) (window.trans parks) fun free => ?_
        have none' : floor {g with feedback := {g.feedback with arrivals := n}} r1 = none := by
          unfold floor; rw [parks, free]; rfl
        simp only [Y, repair, ite_true, none'] at rested
        exact absurd rested (restartFeedback_never _ _ _ _ _ _)
      · have is : _ = X := is
        obtain ⟨eq, eq', -⟩ := did.same (calm over repair)
        refine held_on view (config_any (ack := ack) kept 0) (window.trans (by rw [eq])) fun _ => ?_
        have X_is : X = x := by
          change selectiveSenderState _ r1 s' = _
          rw [eq, eq']; rfl
        exact state_waits.mpr (by rw [is, X_is] at rested; exact rested)
    · rw [timers]
    · dsimp only
      rw [same', ctl, ← mode]
      rw [show (!s0.exhausted && s'.exhausted && RoceProof.enabled r1) = false from by
        rw [same_end]; cases s0.exhausted <;> rfl]
      exact moved'
  rw [ite_eq_right over] at run
  by_cases repair : u.scheduled_repair = true
  · rw [ite_eq_left repair] at run
    by_cases armed : r1.pacer_armed = true
    · rw [ite_eq_left armed] at run
      nack_tail look_plain
      have free : r1.window_parked = false := Bool.eq_false_iff.mpr fun yes => by
        rw [after.valid.parked yes] at armed; cases armed
      obtain ⟨rfl, rfl, rfl⟩ := looked.off (by
        rw [show ({r1 with controller := d} : RoceGenerator).window_parked = false from free]; simp)
      have chosen := chosen_keep (stop := stop.val) r1.window_parked after (live1 (steps two).1) id (.inl rfl)
      refine finish (within := false) two ?_ settled ends
      rw [show Y _ false = (X, none) from by
        simp only [Y, repair, ite_true, restartFeedback, show X.pacer = .armed from state_armed.mpr armed, decide_true,
          Bool.true_or]]
      exact chosen
    · rw [ite_eq_right armed] at run
      obtain ⟨⟨v, g3, r3⟩, restarted, run⟩ := bind_eq_ok run
      simp only [uncurry_apply_pair] at run
      cases v with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨shape, idle⟩ := restart_shape after true restarted
      have shaped := shape
      obtain ⟨-, ⟨f, p, w, rfl⟩, -⟩ := shaped
      nack_tail (look_tick idle)
      have facts := steps (d := d) two
      have fixed : C = false → d = r1.controller := by
        intro no
        have two' : (if C then _ else d = r1.controller) := two
        rw [no] at two'
        exact two'
      obtain ⟨within, chosen⟩ := chosen_restart ack after
        ((live1 facts.1).moved shape.generator ⟨f, p, w, rfl⟩ shape.parked)
        (did.repair repair).2.1 facts.2.2 fixed restarted looked
      refine finish (within := within) two ?_ settled ends
      rw [config] at chosen
      simp only [Y, repair, ite_true]
      exact chosen
  · rw [ite_eq_right repair] at run
    nack_tail look_plain
    obtain ⟨within, chosen⟩ := chosen_echo ack after (live1 (steps two).1) (fun yes => (C_live yes).2.1) looked
    refine finish (within := within) two ?_ settled ends
    rw [config] at chosen
    simp only [Y, repair]
    exact chosen

end SelectiveProof
