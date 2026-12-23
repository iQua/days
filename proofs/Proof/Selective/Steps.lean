import Proof.Selective.Timeout

/-! # The common part of the feedback of an ACK and of a NACK

After it chooses the pacer, the shipped code settles or feeds the congestion controller, looks
again at a tick that the window parked, writes its records and settles the state. The code repeats
these steps in every branch, with different tuples; each lemma here is one step, for all tuples. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open dcqcn (DcqcnController DcqcnAdvance DcqcnTransitionKind DcqcnTransitionRecord)
open PfcControl.Grid (senderConfig status)

variable {α : Type}

theorem ok_eq {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- The last byte is acknowledged now, and there is a congestion controller to settle. -/
theorem froze_step {f : Bool → α} {y : α} {old total una : U64} {r : RoceGenerator} (run : (if old < total then do
      let b ← if una ≥ total then
        RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq r.congestion_control .Dcqcn else ok false
      ok (f b)
    else ok (f false)) = ok y) :
    y = f (decide (old.val < total.val) && decide (total.val ≤ una.val) && RoceProof.enabled r) := by
  simp only [mode_test, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv] at run
  by_cases open' : old.val < total.val
  · by_cases full : total.val ≤ una.val <;> simp only [open', full, ite_true, ite_false, bind_ok, ok.injEq] at run <;>
      simp [open', full, ← run]
  · simp only [open', ite_false, ok.injEq] at run
    simp [open', ← run]

theorem settle_step {f : DcqcnController → DcqcnAdvance → α} {y : α} {froze : Bool} {c : DcqcnController}
    {now : U64} {k : DcqcnAdvance} (run : (if froze then do
        let (settled, d) ← DcqcnController.settle c now
        let i ← k.alpha_ticks + settled.alpha_ticks
        let i1 ← k.increase_fires + settled.increase_fires
        let i2 ← k.decrease_cuts + settled.decrease_cuts
        ok (f d { alpha_ticks := i, increase_fires := i1, decrease_cuts := i2 })
      else ok (f c k)) = ok y) :
    ∃ d k', y = f d k' ∧ if froze then ∃ a, DcqcnController.settle c now = ok (a, d) else d = c := by
  cases froze with
  | false => simp only [Bool.false_eq_true, ite_false, ok.injEq] at run ⊢; exact ⟨_, _, run.symm, rfl⟩
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨a, d⟩, made, run⟩ := bind_eq_ok run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    simp only [ok.injEq] at run
    exact ⟨_, _, run.symm, _, made⟩

/-- The echo reaches the controller of a sender that has more to do. -/
theorem echo_step {f : Bool → α} {y : α} {echo done ended : Bool} {p : Result Bool} {r : RoceGenerator}
    (known : p = ok done) (run : (if echo then do
        let b ← p
        if b then ok (f false) else do
          let b2 ← if ended then ok false else
            RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq r.congestion_control .Dcqcn
          ok (f b2)
      else ok (f false)) = ok y) :
    y = f (echo && !done && !ended && RoceProof.enabled r) := by
  simp only [known, bind_ok, mode_test] at run
  cases echo <;> cases done <;> cases ended <;> simp_all

theorem echo_step_with {f : RoceGenerator → Bool → α} {y : α} {echo done ended : Bool} {p : Result Bool}
    {r : RoceGenerator} (known : p = ok done) (run : (if echo then do
        let b ← p
        if b then ok (f r false) else do
          let (rg, b2) ← if ended then ok (r, false) else do
            let c ← RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq r.congestion_control .Dcqcn
            ok (r, c)
          ok (f rg b2)
      else ok (f r false)) = ok y) :
    y = f r (echo && !done && !ended && RoceProof.enabled r) := by
  simp only [known, bind_ok, mode_test] at run
  cases echo <;> cases done <;> cases ended <;> simp_all

theorem feed_step {fed : Bool} {c : DcqcnController} {now : U64} {k : DcqcnAdvance}
    {p : DcqcnController → Result (FlowGeneratorState × RoceGenerator × Option U64)}
    {z y : FlowGeneratorState × RoceGenerator × DcqcnAdvance × Option U64} (run : (if fed then do
        let (a, d) ← DcqcnController.on_feedback c now
        let i ← k.alpha_ticks + a.alpha_ticks
        let i1 ← k.increase_fires + a.increase_fires
        let i2 ← k.decrease_cuts + a.decrease_cuts
        let (g, r, t) ← p d
        ok (g, r, ({ alpha_ticks := i, increase_fires := i1, decrease_cuts := i2 } : DcqcnAdvance), t)
      else ok z) = ok y) :
    if fed then ∃ a d, DcqcnController.on_feedback c now = ok (a, d) ∧ p d = ok (y.1, y.2.1, y.2.2.2) else y = z := by
  cases fed with
  | false => simpa only [Bool.false_eq_true, ite_false, ok.injEq, eq_comm] using run
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨a, d⟩, made, run⟩ := bind_eq_ok run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨g, r, t⟩, looked, run⟩ := bind_eq_ok run
    simp only [uncurry_apply_pair, ok.injEq] at run
    subst run
    exact ⟨a, d, made, looked⟩

theorem note_step {f : Option DcqcnTransitionRecord → α} {y : α} {full fed froze : Bool} {k : DcqcnAdvance}
    {record : DcqcnTransitionKind → Result DcqcnTransitionRecord} (run : (if full then
        if fed then do
          let kind ← if fed then ok DcqcnTransitionKind.Feedback else ok DcqcnTransitionKind.Advance
          let made ← record kind
          ok (f (some made))
        else if froze then do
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

theorem stage_step {r : RoceGenerator} {s : RoceSelectiveSenderState} {old total ord : U64} {is_stage : Bool}
    {y : RoceGenerator × RoceSelectiveSenderState × Option (U64 × U64 × U64)} (run : (if old < total then do
        let (rp, rs, o) ← if r.snd_una ≥ total then
            if is_stage then do
              let bytes ← roce_selective.size_of_ord r.pacer.mtu_bytes r.pacer.total_bytes ord
              let (o3, i) ← match s.first_send_time_ns with
                | none => ok (none, 0#u64)
                | some t => ok (s.first_send_time_ns, t)
              ok (r.pacer, { s with first_send_time_ns := o3 }, some (r.snd_una, i, bytes))
            else ok (r.pacer, s, none)
          else ok (r.pacer, s, none)
        ok ({ r with pacer := rp }, rs, o)
      else ok (r, s, none)) = ok y) : ∃ o, y = (r, s, o) := by
  split_ifs at run
  · obtain ⟨⟨_, _, _⟩, looked, run⟩ := bind_eq_ok run
    obtain ⟨_, -, looked⟩ := bind_eq_ok looked
    cases first : s.first_send_time_ns with
    | none =>
      simp only [first, bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at looked
      obtain ⟨rfl, rfl, rfl⟩ := looked
      simp only [uncurry_apply_pair, ok.injEq] at run
      exact ⟨_, by rw [← run, ← first]⟩
    | some t =>
      simp only [first, bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at looked
      obtain ⟨rfl, rfl, rfl⟩ := looked
      simp only [uncurry_apply_pair, ok.injEq] at run
      exact ⟨_, by rw [← run, ← first]⟩
  · simp only [bind_ok, uncurry_apply_pair, ok.injEq] at run
    exact ⟨_, run.symm⟩
  · simp only [bind_ok, uncurry_apply_pair, ok.injEq] at run
    exact ⟨_, run.symm⟩
  · exact ⟨_, (ok_eq run).symm⟩

end SelectiveProof
