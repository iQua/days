import Proof.Selective.Choice

/-! # The ACK of a selective sender

`ack_refines`: the shipped `scalar.selective.feedback_ack` is `onAck` of the specification. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open dcqcn (DcqcnController DcqcnAdvance)
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status)

/-- The look at a parked tick after an echo. -/
theorem look_plain {g : FlowGeneratorState} {r : RoceGenerator} {d : DcqcnController} {now stop : U64}
    {v : FlowGeneratorState × RoceGenerator × Option U64} (run : (if r.variable_window then
        if r.window_parked then do
          let (t, g', r') ← scalar.recheck_window_park_due g { r with controller := d } now stop
          ok (g', r', t)
        else ok (g, { r with controller := d }, none)
      else ok (g, { r with controller := d }, none)) = ok v) :
    Looked g v.1 { r with controller := d } v.2.1 true now.val stop.val none v.2.2 := by
  by_cases vary : r.variable_window = true
  · by_cases parked : r.window_parked = true
    · rw [ite_eq_left vary, ite_eq_left parked] at run
      obtain ⟨⟨t, g', r'⟩, looked, run⟩ := bind_eq_ok run
      simp only [uncurry_apply_pair, ok.injEq] at run
      subst run
      exact recheck_refines (r := { r with controller := d }) parked looked
    · rw [ite_eq_left vary, ite_eq_right parked, ok.injEq] at run
      subst run
      exact ⟨fun no => by simp [parked] at no, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · rw [ite_eq_right vary, ok.injEq] at run
    subst run
    exact ⟨fun no => by simp [vary] at no, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The same look after a restart: a tick that the restart armed stays. -/
theorem look_tick {g : FlowGeneratorState} {r : RoceGenerator} {d : DcqcnController} {now stop : U64}
    {val : Option U64} {v : FlowGeneratorState × RoceGenerator × Option U64}
    (idle : r.window_parked = true → val = none) (run : (if r.variable_window then
        if r.window_parked then
          match val with
          | none => do
            let (t, g', r') ← scalar.recheck_window_park_due g { r with controller := d } now stop
            ok (g', r', t)
          | some _ => ok (g, { r with controller := d }, val)
        else ok (g, { r with controller := d }, val)
      else ok (g, { r with controller := d }, val)) = ok v) :
    Looked g v.1 { r with controller := d } v.2.1 true now.val stop.val val v.2.2 := by
  by_cases parked : r.window_parked = true
  · obtain rfl := idle parked
    exact look_plain run
  · have run : ok (g, { r with controller := d }, val) = ok v := by
      simpa only [parked, Bool.false_eq_true, ite_false, ite_self] using run
    rw [ok.injEq] at run
    subst run
    exact ⟨fun no => by simp [parked] at no, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The echo and the look, as one step. -/
theorem feed_look {fed : Bool} {c : DcqcnController} {now stop : U64} {k : DcqcnAdvance} {g : FlowGeneratorState}
    {r : RoceGenerator} {before : Option U64}
    {p : DcqcnController → Result (FlowGeneratorState × RoceGenerator × Option U64)}
    {y : FlowGeneratorState × RoceGenerator × DcqcnAdvance × Option U64}
    (look : ∀ {d v}, p d = ok v → Looked g v.1 { r with controller := d } v.2.1 true now.val stop.val before v.2.2)
    (run : (if fed then do
        let (a, d) ← DcqcnController.on_feedback c now
        let i ← k.alpha_ticks + a.alpha_ticks
        let i1 ← k.increase_fires + a.increase_fires
        let i2 ← k.decrease_cuts + a.decrease_cuts
        let (g, r, t) ← p d
        ok (g, r, ({ alpha_ticks := i, increase_fires := i1, decrease_cuts := i2 } : DcqcnAdvance), t)
      else ok (g, { r with controller := c }, k, before)) = ok y) :
    ∃ d, (if fed then ∃ a, DcqcnController.on_feedback c now = ok (a, d) else d = c) ∧
      Looked g y.1 { r with controller := d } y.2.1 fed now.val stop.val before y.2.2.2 := by
  have step := feed_step run
  cases fed with
  | true =>
    simp only [ite_true] at step ⊢
    obtain ⟨a, d, made, looked⟩ := step
    exact ⟨d, ⟨a, made⟩, look looked⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at step ⊢
    subst step
    exact ⟨c, rfl, .same _ _ _ _ _⟩

theorem froze_only {y : Bool} {old total una : U64} {r : RoceGenerator} (run : (if old < total then
      if una ≥ total then
        RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq r.congestion_control .Dcqcn else ok false
    else ok false) = ok y) :
    y = (decide (old.val < total.val) && decide (total.val ≤ una.val) && RoceProof.enabled r) := by
  simp only [mode_test, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv] at run
  by_cases open' : old.val < total.val
  · by_cases full : total.val ≤ una.val <;> simp only [open', full, ite_true, ite_false, ok.injEq] at run <;>
      simp [open', full, ← run]
  · simp only [open', ite_false, ok.injEq] at run
    simp [open', ← run]

theorem stage_only {r : RoceGenerator} {s : RoceSelectiveSenderState} {old total ord : U64} {is_stage : Bool}
    {y : RocePacer × RoceSelectiveSenderState × Option (U64 × U64 × U64)} (run : (if old < total then
        if r.snd_una ≥ total then
          if is_stage then do
            let bytes ← roce_selective.size_of_ord r.pacer.mtu_bytes r.pacer.total_bytes ord
            let (o3, i) ← match s.first_send_time_ns with
              | none => ok (none, 0#u64)
              | some t => ok (s.first_send_time_ns, t)
            ok (r.pacer, { s with first_send_time_ns := o3 }, some (r.snd_una, i, bytes))
          else ok (r.pacer, s, none)
        else ok (r.pacer, s, none)
      else ok (r.pacer, s, none)) = ok y) : ∃ o, y = (r.pacer, s, o) := by
  split_ifs at run
  · obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases first : s.first_send_time_ns <;>
      simp only [first, bind_ok, uncurry_apply_pair, ok.injEq] at run <;>
      exact ⟨_, by rw [← run, ← first]⟩
  all_goals exact ⟨_, (ok_eq run).symm⟩

/-- The same echo where no tick can be parked. -/
theorem feed_only {fed vary : Bool} {c : DcqcnController} {now : U64} {k : DcqcnAdvance}
    {y : DcqcnController × DcqcnAdvance} (run : (if fed then do
        let (a, d) ← DcqcnController.on_feedback c now
        let i ← k.alpha_ticks + a.alpha_ticks
        let i1 ← k.increase_fires + a.increase_fires
        let i2 ← k.decrease_cuts + a.decrease_cuts
        let e ← if vary then ok d else ok d
        ok (e, ({ alpha_ticks := i, increase_fires := i1, decrease_cuts := i2 } : DcqcnAdvance))
      else ok (c, k)) = ok y) :
    if fed then ∃ a, DcqcnController.on_feedback c now = ok (a, y.1) else y.1 = c := by
  cases fed with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ok.injEq] at run ⊢
    rw [← run]
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨a, d⟩, made, run⟩ := bind_eq_ok run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    simp only [ite_self, bind_ok, ok.injEq] at run
    rw [← run]
    exact ⟨a, made⟩

theorem total_le_frontier {mtu total : Nat} (some : 0 < mtu) : total ≤ totalPackets mtu total * mtu := by
  unfold totalPackets
  have := Nat.lt_div_mul_add (a := total + mtu - 1) some
  omega

/-- The code compares bytes, and the specification compares ordinals. -/
theorem complete_bytes {g r s} (h : Facts g r s) (ack : Nat) :
    isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) =
      decide (r.pacer.total_bytes.val ≤ r.snd_una.val) := by
  have una := h.una
  change decide (s.una_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) = _
  rw [decide_eq_decide]
  constructor
  · intro done
    have full := Nat.le_trans (total_le_frontier (total := r.pacer.total_bytes.val) h.mtu) (Nat.mul_le_mul_right _ done)
    rw [una, frontierBytes]
    omega
  · intro done
    by_contra more
    have := frontier_mul_lt_total h.mtu (Nat.lt_of_not_le more)
    unfold frontierBytes at una
    omega

theorem Chosen.settled {g g' r r' d s stop within t y G} {parked : GeneratorStatus} (ack : Nat)
    (h : Chosen g g' r r' d s stop within t y) (config : d.config = r.controller.config)
    (keeps : s.exhausted = false → parked = g'.next_emission.status)
    (run : settle_selective_sender g' r' s parked = ok G) :
    let y' := settleSelective (selectiveConfig r s ack) (rate r') y.1 y.1.status
    selectiveSenderState {G with kind := .Roce r'} r' s = y' ∧ Live {G with kind := .Roce r'} r' s ∧
      t.map UScalar.val = armedTick (selectiveSenderState g r s) y' := by
  obtain ⟨view, inv⟩ := settles h.live.valid.inv h.live.valid.cursor ack keeps run (.Roce r')
  have same : selectiveConfig r' s ack = selectiveConfig r s ack := by
    obtain ⟨a, p, w, rfl⟩ := h.sender
    unfold selectiveConfig
    exact congrArg (fun z => Config.mk z ack s.reorder_packets.val s.retry_limit.val) (RoceProof.same_config r d config)
  rw [same, h.state] at view
  exact ⟨view, ⟨⟨inv, h.live.valid.cursor, h.live.valid.parked⟩, h.live.ready⟩, by rw [armedTick_settle]; exact h.tick⟩

theorem armedTick_before {a b y : SelectiveSenderState} (same : a.pacer = .armed ↔ b.pacer = .armed) :
    armedTick a y = armedTick b y := by
  simp only [armedTick, ne_eq, same]

theorem echoRearm_off (c : Config) (now sooner : Nat) (within : Bool) (f : Option Nat) (x : SelectiveSenderState) :
    echoRearm c now sooner false within f x = (x, none) := by
  cases f <;> simp [echoRearm]

theorem noted {g g1 : FlowGeneratorState} {node : NodeId} {n : Unit}
    (run : scalar.qp.note_feedback g node = ok (.Ok n, g1)) :
    ∃ n, g1 = {g with feedback := {g.feedback with arrivals := n}} := by
  unfold scalar.qp.note_feedback at run
  obtain ⟨o, -, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some o =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq,
      Prod.mk.injEq] at run
    exact ⟨_, run.2.symm⟩

theorem ackUpdate_rise {g r s} (h : Facts g r s) (c : Config) (now : Nat) (a : SelectiveAck)
    (low : a.cackOrd ≤ s.high_ord.val) :
    s.una_ord.val ≤ (ackUpdate c now a (selectiveSenderState g r s)).1.unaOrd :=
  Nat.le_trans (Nat.le_max_left _ _) (closed_base s.una_ord.val a.cackOrd s.high_ord.val a.triggerOrd a.sackBaseOrd
    a.sackBitmap _ (sliceSet_sorted s.acked s.una_ord.val s.high_ord.val) (Nat.max_le.mpr ⟨h.order, low⟩))

set_option hygiene false in
/-- The steps after the choice of the pacer, which three of the four branches write. -/
local macro "ack_tail" look:term : tactic => `(tactic| (
  obtain ⟨_, step, run⟩ := bind_eq_ok run
  obtain rfl := froze_step step
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, step, run⟩ := bind_eq_ok run
  obtain ⟨d0, k0, rfl, one⟩ := settle_step step
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, step, run⟩ := bind_eq_ok run
  first
    | obtain rfl := echo_step (known d0 _ _ _) step
    | obtain rfl := echo_step_with (known d0 _ _ _) step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨g2, r2, k2, t⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨d, two, looked⟩ := feed_look $look step
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, step, run⟩ := bind_eq_ok run
  obtain ⟨dtr, rfl⟩ := note_step (f := fun z => (r2, packet, z)) step
  simp only [uncurry_apply_pair] at run
  obtain ⟨G, settled, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, step, run⟩ := bind_eq_ok run
  obtain ⟨stage, rfl⟩ := stage_step step
  simp only [uncurry_apply_pair] at run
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

theorem ack_refines {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}
    {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : RoceSelectiveAckHeader} {cls : U8}
    {stop : U64} {is_stage full : Bool} {o : SelectiveFeedbackResult} (ack : Nat) (l : Live g r s)
    (run : feedback_ack g r s node parent packet hdr cls stop is_stage full = ok (.Ok o, g', r', s')) :
    let c := selectiveConfig r s ack
    let x := selectiveSenderState g r s
    let now := parent.key.time_ns.val
    ∃ within out, onAck c (rate r') now (due r') (ackOf r hdr) within (floor g r) x = some out ∧
      Reacted g g' r r' s s' stop.val within o.timers.tick_ns out ∧
      ⟨o.timers.superseded_ns.map UScalar.val, o.timers.timer_ns.map UScalar.val⟩ = out.timerChange ∧
      Controlled r r'.controller (reactTo r (!isComplete c x && isComplete c out.state && RoceProof.enabled r)
        (hdr.ce_echo && !isComplete c out.state && !s.exhausted && RoceProof.enabled r) now
        (if isComplete c x || s.exhausted then DcqcnProof.state r.controller
          else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
            (DcqcnProof.state r.controller) now).1)) := by
  intro c x now
  unfold feedback_ack at run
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
  obtain ⟨whole, legal, old, parks, inv, cur, same, ended, going⟩ := ack_applied ack moved.valid applied
  have after := same.live inv cur moved
  have config := (same.config ack).trans (control.selective ack)
  have mode : RoceProof.enabled r1 = RoceProof.enabled r := by
    obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := same; rfl
  have held : r1.controller = c0 := by
    obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := same; rfl
  have pacer : r1.pacer = r.pacer := by
    obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := same; rfl
  let X := selectiveSenderState {g with feedback := {g.feedback with arrivals := n}} r1 s1
  have known : ∀ d f a w, is_complete {r1 with
      controller := d, pacer := {r1.pacer with first_pacing_time_ns := f}, pacer_armed := a, window_parked := w} s1 =
        ok (isComplete c X) := by
    intro d f a w
    have := is_complete_refines (ackSize := ack) inv
    rw [config] at this
    exact this
  have exhausted : s1.exhausted = s0.exhausted := by
    cases off : s0.exhausted with
    | true => rw [(ended off).2.1, off]
    | false => exact congrArg SelectiveSenderState.exhausted (going off).1 |>.trans off
  have rise : s0.una_ord.val ≤ s1.una_ord.val := by
    cases off : s0.exhausted with
    | true => rw [(ended off).2.1]
    | false =>
      have up := ackUpdate_rise moved.valid.inv.facts c now (ackOf r hdr) (by
        simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at legal
        exact legal.1.1.1.1.1)
      exact up.trans (le_of_eq (congrArg SelectiveSenderState.unaOrd (going off).1).symm)
  have done0 : isComplete c x = decide (r.pacer.total_bytes.val ≤ r.snd_una.val) := complete_bytes l.valid.inv.facts ack
  have done1 : isComplete c X = decide (r.pacer.total_bytes.val ≤ r1.snd_una.val) := by
    have := complete_bytes inv.facts ack
    rw [config, pacer] at this
    exact this
  have stays : isComplete c x = true → isComplete c X = true := fun done =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true done) rise)
  have old : u.old_snd_una = r.snd_una := old
  let F := decide (u.old_snd_una.val < r.pacer.total_bytes.val) && decide (r.pacer.total_bytes.val ≤ r1.snd_una.val) &&
    RoceProof.enabled r1
  let C := hdr.ce_echo && !isComplete c X && !s1.exhausted && RoceProof.enabled r1
  have F_is : F = (!isComplete c x && isComplete c X && RoceProof.enabled r) := by
    simp only [F, old, done0, done1, mode]
    congr 2
    by_cases low : r.snd_una.val < r.pacer.total_bytes.val
    · simp [low]
    · simp [low, Nat.le_of_not_lt low]
  have F_ends : F = true → isComplete c x = false ∧ isComplete c X = true := by
    intro yes
    rw [F_is] at yes
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at yes
    exact yes.1
  have C_live : C = true → isComplete c X = false ∧ s1.exhausted = false ∧ RoceProof.enabled r = true := by
    intro yes
    simp only [C, Bool.and_eq_true, Bool.not_eq_true', mode] at yes
    exact ⟨yes.1.1.2, yes.1.2, yes.2⟩
  have quiet : (F || C) = true → (isComplete c x || s0.exhausted) = false := by
    intro yes
    rcases Bool.or_eq_true_iff.mp yes with yes | yes
    · obtain ⟨a, b⟩ := F_ends yes
      cases off : s0.exhausted with
      | false => rw [a]; rfl
      | true =>
        have : isComplete c X = isComplete c x := by rw [done1, done0, (ended off).1]
        rw [this, a] at b; cases b
    · obtain ⟨a, b, -⟩ := C_live yes
      rw [← exhausted, b]
      cases done : isComplete c x with
      | false => rfl
      | true => rw [stays done] at a; cases a
  have C_is : C = (hdr.ce_echo && !isComplete c X && !s0.exhausted && RoceProof.enabled r) := by
    simp only [C, exhausted, mode]
  have steps : ∀ {d0 d}, (if F then ∃ a, DcqcnController.settle r1.controller parent.key.time_ns = ok (a, d0)
        else d0 = r1.controller) →
      (if C then ∃ a, DcqcnController.on_feedback d0 parent.key.time_ns = ok (a, d) else d = d0) →
      Controlled r d (reactTo r F C now (if (isComplete c x || s0.exhausted) = true then DcqcnProof.state r.controller
          else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
            (DcqcnProof.state r.controller) now).1)) ∧
        rate {r1 with controller := d} = rate r1 ∧ (F = false → due {r1 with controller := d} ≤ due r1) := by
    intro d0 d one two
    rw [held] at one
    obtain ⟨a, b, e⟩ := control_steps control (fun yes => late (quiet yes))
      (fun yes => Bool.eq_false_iff.mpr fun no => by
        have := (F_ends yes).2
        rw [(C_live no).1] at this; cases this)
      (fun yes => by
        have := (C_live yes).2.2
        cases kind : r.congestion_control <;> simp [RoceProof.enabled, senderConfig, kind] at this ⊢) one two
    refine ⟨a, ?_, ?_⟩
    · change d.current_rate_bps.val = r1.controller.current_rate_bps.val
      rw [held]; exact b
    · change _ → DcqcnProof.due d ≤ DcqcnProof.due r1.controller
      rw [held]; exact e
  have live1 : ∀ {d y}, Controlled r d y →
      Live {g with feedback := {g.feedback with arrivals := n}} {r1 with controller := d} s1 := by
    intro d y h
    refine Controlled.live (x := y) ⟨h.config.trans (by rw [held]; exact control.config.symm), h.view, ?_⟩ after
    obtain ⟨⟨_, _, _, rfl, -⟩, -⟩ := same
    exact h.ready.follows rfl rfl rfl h.ready.alpha h.ready.dormant h.ready.fixed
  let Y : Nat → Bool → SelectiveSenderState × Option Nat := fun sooner within =>
    if u.una_advanced then restartFeedback c (rate r1) now sooner within
      (floor {g with feedback := {g.feedback with arrivals := n}} r1) X
    else echoRearm c now sooner C within (floor {g with feedback := {g.feedback with arrivals := n}} r1) X
  have finish : ∀ {d0 d g2 r2 t within G}, (if F then ∃ a, DcqcnController.settle r1.controller parent.key.time_ns = ok (a, d0)
        else d0 = r1.controller) →
      (if C then ∃ a, DcqcnController.on_feedback d0 parent.key.time_ns = ok (a, d) else d = d0) →
      Chosen {g with feedback := {g.feedback with arrivals := n}} g2 r1 r2 d s1 stop.val within t (Y (due r2) within) →
      settle_selective_sender g2 r2 s1 g2.next_emission.status = ok G →
      (o.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, t⟩ ∧ g' = {G with kind := .Roce r2} ∧ r' = r2 ∧ s' = s1) →
      ∃ within out, onAck c (rate r') now (due r') (ackOf r hdr) within (floor g r) x = some out ∧
        Reacted g g' r r' s0 s' stop.val within o.timers.tick_ns out ∧
        ⟨o.timers.superseded_ns.map UScalar.val, o.timers.timer_ns.map UScalar.val⟩ = out.timerChange ∧
        Controlled r r'.controller (reactTo r (!isComplete c x && isComplete c out.state && RoceProof.enabled r)
          (hdr.ce_echo && !isComplete c out.state && !s0.exhausted && RoceProof.enabled r) now
          (if isComplete c x || s0.exhausted then DcqcnProof.state r.controller
            else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
              (DcqcnProof.state r.controller) now).1)) := by
    rintro d0 d g2 r2 t within G one two chosen settled ⟨timers, rfl, rfl, rfl⟩
    obtain ⟨moved', pace, -⟩ := steps one two
    obtain ⟨view, live', tick⟩ := chosen.settled ack (moved'.config.trans (by rw [held]; exact control.config.symm))
      (fun _ => rfl) settled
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
    · have still : floor {g with feedback := {g.feedback with arrivals := n}} r1 = floor g r := by
        unfold floor; rw [parks]
      cases off : s0.exhausted with
      | true =>
        obtain ⟨-, eq, no, sup, arm⟩ := ended off
        have idle : C = false := Bool.eq_false_iff.mpr fun yes => by
          have := (C_live yes).2.1
          rw [exhausted, off] at this; cases this
        have X_is : X = x := by
          obtain ⟨eq', -⟩ := ended off
          change selectiveSenderState _ r1 s' = _
          rw [eq, eq']; rfl
        have Y_is : Y (due r') within = (x, none) := by
          simp only [Y, no, Bool.false_eq_true, ite_false, idle, X_is]
          exact echoRearm_off _ _ _ _ _ _
        rw [Y_is, sup, arm]
        unfold onAck
        dsimp only
        rw [ite_eq_right (by
          have h1 := whole; have h2 := legal
          rw [control.selective] at h1 h2
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, not_not, Bool.not_eq_false]
          exact ⟨h1, h2⟩), ite_eq_left (by exact off)]
        rfl
      | false =>
        obtain ⟨state, time, more⟩ := going off
        rw [control.selective] at whole legal state time
        rw [onAck_parts c (rate r') now (due r') (ackOf r hdr) within (floor g r) x whole legal off]
        have state : X = (ackUpdate c now (ackOf r hdr) x).1 := state
        have time : _ = (ackUpdate c now (ackOf r hdr) x).2 := time
        have echo : C = ((ackOf r hdr).ceEcho && c.sender.congestionControl = .dcqcn && !isComplete c X) := by
          rw [C_is, off]
          change (hdr.ce_echo && !isComplete c X && !false && RoceProof.enabled r) =
            (hdr.ce_echo && RoceProof.enabled r && !isComplete c X)
          cases hdr.ce_echo <;> cases isComplete c X <;> cases RoceProof.enabled r <;> rfl
        dsimp only
        rw [← state, ← time, ← echo, paced]
        have pick : Y (due r') within = if X.unaOrd > x.unaOrd then restartFeedback c (rate r1) now (due r') within (floor g r) X
            else echoRearm c now (due r') C within (floor g r) X := by
          simp only [Y, more, still, decide_eq_true_eq]
          rfl
        rw [← pick]
    · refine ⟨view, ?_, chosen.stop, live', rfl, config_any (ack := ack) kept, ?_⟩
      · rw [timers]
        refine tick.trans (armedTick_before ?_)
        rw [state_armed, state_armed, same.armed]
      by_cases waits : waitsOn (selectiveConfig r s0 0) (settleSelective c (rate r') (Y (due r') within).1 (Y (due r') within).1.status) = true
      case neg => exact held_off view (config_any (ack := ack) kept 0) waits
      have rested : Rested c (Y (due r') within).1 := settle_waits waits
      obtain ⟨window, is⟩ := chosen.rests (by rw [config_any (ack := ack) config 0]; exact rested)
      refine held_on view (config_any (ack := ack) kept 0) (window.trans parks) fun free => ?_
      have is : _ = X := is
      have ready : Rested c X := by rw [← is]; exact rested
      have alive : s0.exhausted = false := by
        have := ready.2.1
        simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact exhausted ▸ this.1.1
      obtain ⟨state, -, more⟩ := going alive
      rw [control.selective] at state
      have state : X = (ackUpdate c now (ackOf r hdr) x).1 := state
      have slow : ¬u.una_advanced = true := fun yes => by
        have none' : floor {g with feedback := {g.feedback with arrivals := n}} r1 = none := by
          unfold floor; rw [parks, free]; rfl
        simp only [Y, yes, ite_true, none'] at rested
        exact restartFeedback_never _ _ _ _ _ _ rested
      refine state_waits.mpr ⟨fun on => ready.1 (by rw [state]; exact on), ?_, fun stop => ready.2.2 (by rw [state]; exact stop)⟩
      refine ack_work (now := now) (ack := ackOf r hdr) ?_ (state ▸ ready.2.1)
      have low : ¬ X.unaOrd > x.unaOrd := fun up => slow (more.trans (decide_eq_true up))
      rw [state] at low
      exact Nat.le_antisymm (Nat.le_of_not_lt low) (state ▸ rise)
    · rw [timers]
    · dsimp only
      rw [same', ← F_is, ← C_is, ctl]
      exact moved'
  by_cases advance' : u.una_advanced = true
  · rw [ite_eq_left advance'] at run
    by_cases armed : r1.pacer_armed = true
    · rw [ite_eq_left armed] at run
      ack_tail look_plain
      have free : r1.window_parked = false := Bool.eq_false_iff.mpr fun yes => by
        rw [after.valid.parked yes] at armed; cases armed
      obtain ⟨rfl, rfl, rfl⟩ := looked.off (by
        rw [show ({r1 with controller := d} : RoceGenerator).window_parked = false from free]; simp)
      have chosen := chosen_keep (stop := stop.val) r1.window_parked after (live1 (steps one two).1) id (.inl rfl)
      refine finish (within := false) one two ?_ settled ends
      rw [show Y _ false = (X, none) from by
        simp only [Y, advance', ite_true, restartFeedback, show X.pacer = .armed from state_armed.mpr armed, decide_true,
          Bool.true_or]]
      exact chosen
    · rw [ite_eq_right armed, has_send_work_refines (ackSize := ack) inv, config] at run
      simp only [bind_ok] at run
      have armed' : X.pacer ≠ .armed := fun yes => armed (state_armed.mp yes)
      by_cases work : hasSendWork c X = true
      · rw [ite_eq_left work] at run
        have open' : F = false := Bool.eq_false_iff.mpr fun yes => by
          have := (F_ends yes).2
          simp [hasSendWork, this] at work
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
        ack_tail (look_tick idle)
        have facts := steps (d0 := d0) (d := d) one two
        have fixed : C = false → d = r1.controller := by
          intro no
          have one' : (if F then _ else d0 = r1.controller) := one
          have two' : (if C then _ else d = d0) := two
          rw [open'] at one'
          rw [no] at two'
          exact two'.trans one'
        obtain ⟨within, chosen⟩ := chosen_restart ack after
          ((live1 facts.1).moved shape.generator ⟨f, p, w, rfl⟩ shape.parked)
          (by
            have : X.exhausted = false := by
              simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at work
              exact work.1.1
            exact this) (facts.2.2 open') fixed restarted looked
        refine finish (within := within) one two ?_ settled ends
        rw [config] at chosen
        simp only [Y, advance', ite_true]
        exact chosen
      · rw [ite_eq_right work] at run
        obtain ⟨_, step, run⟩ := bind_eq_ok run
        obtain rfl := froze_only step
        obtain ⟨_, step, run⟩ := bind_eq_ok run
        obtain ⟨d0, k0, rfl, one⟩ := settle_step step
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, step, run⟩ := bind_eq_ok run
        obtain rfl := echo_step (known d0 _ _ _) step
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨d, k2⟩, step, run⟩ := bind_eq_ok run
        have two := feed_only step
        simp only [uncurry_apply_pair] at run two
        obtain ⟨_, step, run⟩ := bind_eq_ok run
        obtain ⟨dtr, rfl⟩ := note_step (f := fun z => (packet, z)) step
        simp only [uncurry_apply_pair] at run
        obtain ⟨G, settled, run⟩ := bind_eq_ok run
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨_, step, run⟩ := bind_eq_ok run
        obtain ⟨stage, rfl⟩ := stage_only step
        simp only [uncurry_apply_pair] at run
        have ends : o.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, none⟩ ∧
            g' = {G with kind := .Roce {r1 with controller := d, window_parked := false}} ∧
            r' = {r1 with controller := d, window_parked := false} ∧ s' = s1 := by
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
        have chosen := chosen_keep (stop := stop.val) false after (live1 (steps one two).1) (fun no => by cases no)
          (.inr (by rw [config_any (ack := ack) config 0]; exact Bool.eq_false_iff.mpr work))
        refine finish (within := false) one two ?_ settled ends
        rw [show Y _ false = (X, none) from by
          simp only [Y, advance', ite_true, restartFeedback, Bool.eq_false_iff.mpr work, Bool.not_false, Bool.or_true]]
        exact chosen
  · rw [ite_eq_right advance'] at run
    ack_tail look_plain
    obtain ⟨within, chosen⟩ := chosen_echo ack after (live1 (steps one two).1) (fun yes => (C_live yes).2.1) looked
    refine finish (within := within) one two ?_ settled ends
    rw [config] at chosen
    simp only [Y, advance', ite_false]
    exact chosen

end SelectiveProof
