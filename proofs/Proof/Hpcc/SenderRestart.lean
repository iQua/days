import Proof.Hpcc.Sender

/-!
# The shipped restarts of an HPCC sender

A timeout, a link that opens again, a credit return and a reply all end with `restart_pacer`. This
file proves that function once (`restarted`), and then the timeout (`timeout_spec`) and the restart
of a flow that waited for its link (`restart_spec`).
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime
open HpccSpec (Flow Sender Pacer Status)
open Run

/-- The Rust flags, status and time of a sender in the middle of a step stand for the pacer `p`. -/
structure SenderPaced (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (p : Pacer) : Prop where
  armed : q.pacer_armed = true → p = .armed g.next_emission.departure_time_ns.val
  one : q.pacer_armed = true → q.window_parked = false
  held : q.pacer_armed = false → q.window_parked = true →
    g.next_emission.status = .Blocked ∧ p = .held g.next_emission.departure_time_ns.val
  open' : q.pacer_armed = false → q.window_parked = false →
    g.next_emission.status = .Stopped ∧ p = .stopped g.next_emission.departure_time_ns.val ∨
      (q.snd_una.val < q.pacer.total_bytes.val → g.next_emission.status = .Blocked) ∧ p = .idle

theorem SenderHolds.paced {hops g q history} (h : SenderHolds hops g q history) :
    SenderPaced g q (senderOf g q history).pacer := by
  have status := h.status
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  have una : (senderOf g q history).una = q.snd_una.val := rfl
  have pacer : (senderOf g q history).pacer =
    pacerOf g.next_emission.status g.next_emission.departure_time_ns q := rfl
  unfold Sender.status at status
  refine ⟨fun a => by simp [senderOf, pacerOf, a], h.one, fun a w => ?_, fun a w => ?_⟩
  · have p : (senderOf g q history).pacer = .held g.next_emission.departure_time_ns.val := by
      simp [senderOf, pacerOf, a, w]
    refine ⟨?_, p⟩
    have := h.sender.held _ p
    have := h.sender.una_next
    rw [ite_eq_right (by omega), p] at status
    cases st : g.next_emission.status <;> rw [st] at status <;> cases status
  · cases st : g.next_emission.status
    case Stopped => exact .inl ⟨rfl, by simp [senderOf, pacerOf, a, w, st]⟩
    case Blocked => exact .inr ⟨fun _ => rfl, by simp [senderOf, pacerOf, a, w, st]⟩
    all_goals
      have p : (senderOf g q history).pacer = .idle := by simp [senderOf, pacerOf, a, w, st]
      refine .inr ⟨fun more => ?_, p⟩
      rw [ite_eq_right (by omega), p, st] at status; cases status

/-- What `restart_pacer` and `feedback_resume` leave behind for the specified sender `s`. -/
structure SenderRestarted (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) (p : Pacer) (s : Sender) (tick : Option U64)
    (g' : image.FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  is : senderWith g' q' history s.pacer = s
  paced : SenderPaced g' q' s.pacer
  finished : q'.pacer_armed = false → q'.window_parked = false →
    ¬ q'.snd_una.val < q'.pacer.total_bytes.val → s.pacer = .idle
  tick : tick.map (·.val) = HpccSpec.scheduled (senderWith g q history p) s
  still : SenderStill g q g' q'
  deadline : q'.rto_deadline_ns = q.rto_deadline_ns

theorem scheduled_armed {b s : Sender} {t} (h : b.pacer = .armed t) : HpccSpec.scheduled b s = none := by
  unfold HpccSpec.scheduled; rw [h]

theorem scheduled_other {b s : Sender} (h : ∀ t, b.pacer ≠ .armed t) :
    HpccSpec.scheduled b s = s.pacer.due := by
  unfold HpccSpec.scheduled; split
  · rename_i t e; exact absurd e (h t)
  · rfl

/-- `released_credit` is the credit of the wait for the window. -/
theorem released {g q p history} {floor now i : U64} {c : U128} (hf : (flowOf q).Valid) (wait : now - floor = ok i)
    (run : scalar.hpcc.released_credit { q with window_parked := false } i = ok c) (after : floor.val ≤ now.val) :
    c.val = (senderWith g q history p).waited (flowOf q) floor.val now.val := by
  obtain ⟨i', wait', iv⟩ := u64_sub now floor after
  cases same (wait.symm.trans wait')
  obtain ⟨c', run', value⟩ := released_credit_refines { q with window_parked := false } i
  cases same (run.symm.trans run')
  have small := hf.wire
  have part : HpccSpec.packetPayloadBytes q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val ≤ q.pacer.mtu_bytes.val :=
    Nat.min_le_left ..
  simp only [flowOf] at small
  rw [value, iv]
  exact ite_eq_left (by simp only; omega)

/-- `restart_pacer`. After a reply, a sender that waits for the window keeps its floor. -/
theorem restarted {g q g' q' now stop feedback tick p} {history}
    (hf : (flowOf q).Valid) (paced : SenderPaced g q p) (fresh : Bool)
    (goes : feedback = true → q.window_parked = false → q.pacer_armed = false →
      ¬ (flowOf q).total ≤ q.next_psn.val → ¬ (flowOf q).total ≤ q.snd_una.val → fresh = true)
    (run : scalar.hpcc.restart_pacer g q now stop feedback = ok (.Ok tick, g', q')) :
    SenderRestarted g q history p
      (if feedback then (senderWith g q history p).release (flowOf q) now.val stop.val fresh
        else (senderWith g q history p).restart (flowOf q) now.val stop.val) tick g' q' := by
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  unfold scalar.hpcc.restart_pacer at run
  -- A tick is already scheduled.
  cases a : q.pacer_armed
  case true =>
    rw [a] at run; simp only [ite_true] at run; cases same run
    have p' := paced.armed a
    have free := paced.one a
    have s : (if feedback then (senderWith g q history p).release (flowOf q) now.val stop.val fresh
        else (senderWith g q history p).restart (flowOf q) now.val stop.val) = senderWith g q history p := by
      rw [p']
      cases feedback
      · rfl
      · simp only [ite_true, Sender.release, Sender.rest]
        split <;> rfl
    rw [s]
    exact ⟨rfl, ⟨fun _ => p', fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩,
      fun h => (by cases h), by rw [scheduled_armed p']; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩, rfl⟩
  rw [a] at run
  simp only [Bool.false_eq_true, ite_false] at run
  have loose : ∀ t, (senderWith g q history p).pacer ≠ .armed t := by
    intro t e
    have e : p = .armed t := e
    cases w : q.window_parked
    · rcases paced.open' a w with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at e <;> cases e
    · rw [(paced.held a w).2] at e; cases e
  -- Nothing to send.
  have rest (done : (flowOf q).total ≤ q.next_psn.val ∨ (flowOf q).total ≤ q.snd_una.val)
      (run : ok ((core.result.Result.Ok none : core.result.Result (Option U64) scalar.ExecutionError), g,
        { q with pacer_armed := false, window_parked := false }) = ok (.Ok tick, g', q')) :
      SenderRestarted g q history p
        (if feedback then (senderWith g q history p).release (flowOf q) now.val stop.val fresh
          else (senderWith g q history p).restart (flowOf q) now.val stop.val) tick g' q' := by
    cases same run
    have s : (if feedback then (senderWith g q history p).release (flowOf q) now.val stop.val fresh
        else (senderWith g q history p).restart (flowOf q) now.val stop.val) =
        senderWith g q history ((senderWith g q history p).rest (flowOf q)) := by
      cases feedback
      · simp only [Bool.false_eq_true, ite_false]
        unfold Sender.restart
        split
        · rename_i t e; exact absurd e (loose t)
        · exact ite_eq_left done
      · exact ite_eq_left done
    rw [s]
    have r : (senderWith g q history p).rest (flowOf q) = .idle ∧
          (q.snd_una.val < q.pacer.total_bytes.val → g.next_emission.status = .Blocked) ∨
        (senderWith g q history p).rest (flowOf q) = .stopped g.next_emission.departure_time_ns.val ∧
          g.next_emission.status = .Stopped ∧ ¬ (flowOf q).total ≤ q.snd_una.val := by
      unfold Sender.rest
      cases w : q.window_parked
      · rcases paced.open' a w with ⟨h, k⟩ | ⟨h, k⟩
        · by_cases fin : (flowOf q).total ≤ q.snd_una.val
          · exact .inl ⟨by rw [k]; exact ite_eq_left fin, fun h => by omega⟩
          · exact .inr ⟨by rw [k]; exact ite_eq_right fin, h, fin⟩
        · exact .inl ⟨by rw [k], h⟩
      · exact .inl ⟨by rw [(paced.held a w).2], fun _ => (paced.held a w).1⟩
    refine ⟨rfl, ⟨fun h => (by cases h), fun h => rfl, fun _ h => (by cases h), fun _ _ => ?_⟩,
      fun _ _ h => ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · rcases r with ⟨x, y⟩ | ⟨x, y, _⟩
      · exact .inr ⟨y, x⟩
      · exact .inl ⟨y, x⟩
    · rcases r with ⟨x, _⟩ | ⟨_, _, z⟩
      · exact x
      · exact absurd h (by simpa [total] using z)
    · rw [scheduled_other loose]
      rcases r with ⟨x, _⟩ | ⟨x, _⟩ <;> (show _ = Pacer.due _; rw [x]; rfl)
  by_cases d1 : q.next_psn ≥ q.pacer.total_bytes
  · rw [ite_eq_left d1] at run; exact rest (.inl ((UScalar.le_equiv _ _).mp d1)) run
  rw [ite_eq_right d1] at run
  by_cases d2 : q.snd_una ≥ q.pacer.total_bytes
  · rw [ite_eq_left d2] at run; exact rest (.inr ((UScalar.le_equiv _ _).mp d2)) run
  rw [ite_eq_right d2] at run
  have d1 : ¬ (flowOf q).total ≤ q.next_psn.val := fun e => d1 ((UScalar.le_equiv _ _).mpr e)
  have d2 : ¬ (flowOf q).total ≤ q.snd_una.val := fun e => d2 ((UScalar.le_equiv _ _).mpr e)
  have more : ¬ ((flowOf q).total ≤ (senderWith g q history p).next ∨ (flowOf q).total ≤ (senderWith g q history p).una) :=
    fun h => h.elim d1 d2
  clear rest
  -- A tick at `t`, or a stop because `t` is after the end of the simulation.
  have up {t a : U64} {c : U128} (early : t ≤ stop) {s : Sender}
      (is : s = { senderWith g q history p with credit := c.val, anchor := a.val, pacer := HpccSpec.schedule stop.val t.val })
      (run : ok ((core.result.Result.Ok (some t) : core.result.Result (Option U64) scalar.ExecutionError),
          { g with next_emission := { g.next_emission with departure_time_ns := t } },
          { q with
            pacer := { q.pacer with first_pacing_time_ns := a, credit_quanta := c }
            pacer_armed := true
            window_parked := false }) = ok (.Ok tick, g', q')) : SenderRestarted g q history p s tick g' q' := by
    cases same run
    have p' : HpccSpec.schedule stop.val t.val = .armed t.val := ite_eq_left ((UScalar.le_equiv _ _).mp early)
    rw [p'] at is; subst is
    exact ⟨rfl, ⟨fun _ => rfl, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩,
      fun h => (by cases h), by rw [scheduled_other loose]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩, rfl⟩
  have down {t a : U64} {c : U128} (late : ¬ t ≤ stop) {s : Sender}
      (is : s = { senderWith g q history p with credit := c.val, anchor := a.val, pacer := HpccSpec.schedule stop.val t.val })
      (run : ok ((core.result.Result.Ok none : core.result.Result (Option U64) scalar.ExecutionError),
          { g with next_emission := { g.next_emission with
              status := image.GeneratorStatus.Stopped, departure_time_ns := t } },
          { q with
            pacer := { q.pacer with first_pacing_time_ns := a, credit_quanta := c }
            pacer_armed := false
            window_parked := false }) = ok (.Ok tick, g', q')) : SenderRestarted g q history p s tick g' q' := by
    cases same run
    have p' : HpccSpec.schedule stop.val t.val = .stopped t.val :=
      ite_eq_right (mt (UScalar.le_equiv _ _).mpr late)
    rw [p'] at is; subst is
    exact ⟨rfl, ⟨fun h => (by cases h), fun _ => rfl, fun _ h => (by cases h), fun _ _ => .inl ⟨rfl, rfl⟩⟩,
      fun _ _ h => absurd (by simpa [total] using d2) h, by rw [scheduled_other loose]; rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  -- The grid.
  have onGrid {q1 : hpcc.HpccGenerator} (pac : q1.pacer = q.pacer) {o t}
      (calc' : scalar.hpcc.restart_time_ns q1 now = ok o) (some' : o = some t) :
      t.val = HpccSpec.grid (flowOf q) q.pacer.first_pacing_time_ns.val now.val := by
    obtain ⟨o', calc2, value⟩ := restart_time_ns_refines q1 now (by rw [pac]; exact hf.interval)
    cases same (calc'.symm.trans calc2); subst some'
    rw [pac] at value
    unfold HpccSpec.grid
    split at value
    · rename_i h; rw [ite_eq_left h]; simpa using value
    · rename_i h; rw [ite_eq_right h]
      simp only at value
      split at value
      · exact Option.some.inj value
      · cases value
  have again : (senderWith g q history p).restart (flowOf q) now.val stop.val = { senderWith g q history p with
      pacer := HpccSpec.schedule stop.val (HpccSpec.grid (flowOf q) q.pacer.first_pacing_time_ns.val now.val) } := by
    unfold Sender.restart
    split
    · rename_i t e; exact absurd e (loose t)
    · exact ite_eq_right more
  cases w : q.window_parked
  case false =>
    have way : (if feedback then (senderWith g q history p).release (flowOf q) now.val stop.val fresh
        else (senderWith g q history p).restart (flowOf q) now.val stop.val) =
        (senderWith g q history p).restart (flowOf q) now.val stop.val := by
      cases feedback
      · rfl
      · simp only [ite_true]
        unfold Sender.release
        rw [ite_eq_right more, goes rfl w a d1 d2]
        rcases paced.open' a w with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
    rw [way, again]
    have fin {q1 q2 : hpcc.HpccGenerator} (pac : q1.pacer = q.pacer)
        (q2v : q2 = { q with pacer_armed := false, window_parked := false })
        (run : (do
          let o ← scalar.hpcc.restart_time_ns q1 now
          let r ← core.option.Option.ok_or o (scalar.ExecutionError.GeneratorTimeOverflow g.flow)
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            if val ≤ stop then
              ok ((core.result.Result.Ok (some val) : core.result.Result (Option U64) scalar.ExecutionError),
                { g with next_emission := { g.next_emission with departure_time_ns := val } },
                { q with pacer_armed := true, window_parked := false })
            else ok (core.result.Result.Ok none,
                { g with next_emission := { g.next_emission with
                    status := image.GeneratorStatus.Stopped, departure_time_ns := val } }, q2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option U64) (core.convert.FromSame scalar.ExecutionError) residual
            ok (r1, g, q2)) = ok (.Ok tick, g', q')) :
        SenderRestarted g q history p { senderWith g q history p with
          pacer := HpccSpec.schedule stop.val
            (HpccSpec.grid (flowOf q) q.pacer.first_pacing_time_ns.val now.val) } tick g' q' := by
      subst q2v
      obtain ⟨o, one, run⟩ := bound run
      obtain ⟨t, made, run⟩ | ⟨e, run⟩ := asked run
      rotate_left
      · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
      dsimp only at run
      have tv := onGrid pac one made
      by_cases early : t ≤ stop
      · rw [ite_eq_left early] at run
        exact up (a := q.pacer.first_pacing_time_ns) (c := q.pacer.credit_quanta) early (by rw [← tv]; rfl) run
      · rw [ite_eq_right early] at run
        exact down (a := q.pacer.first_pacing_time_ns) (c := q.pacer.credit_quanta) early (by rw [← tv]; rfl) run
    rw [w] at run
    cases feedback <;> simp only [Bool.false_eq_true, ite_true, ite_false] at run
    · exact fin (by rfl) (by rfl) run
    · exact fin (by rfl) (by clear * - a w; cases q; simp_all) run
  case true =>
    obtain ⟨blocked, p'⟩ := paced.held a w
    rw [w] at run
    cases feedback
    case false =>
      simp only [Bool.false_eq_true, ite_false] at run ⊢
      rw [again]
      obtain ⟨o, one, run⟩ := bound run
      obtain ⟨t, made, run⟩ | ⟨e, run⟩ := asked run
      rotate_left
      · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
      dsimp only at run
      have tv := onGrid (by rfl) one made
      by_cases early : t ≤ stop
      · rw [ite_eq_left early] at run
        exact up (a := q.pacer.first_pacing_time_ns) (c := q.pacer.credit_quanta) early (by rw [← tv]; rfl) run
      · rw [ite_eq_right early] at run
        exact down (a := q.pacer.first_pacing_time_ns) (c := q.pacer.credit_quanta) early (by rw [← tv]; rfl) run
    simp only [ite_true] at run ⊢
    have freed : (senderWith g q history p).release (flowOf q) now.val stop.val fresh =
        if (senderWith g q history p).closed then senderWith g q history p
        else if now.val ≤ g.next_emission.departure_time_ns.val then { senderWith g q history p with
            pacer := HpccSpec.schedule stop.val g.next_emission.departure_time_ns.val }
        else { senderWith g q history p with
            credit := (senderWith g q history p).waited (flowOf q) g.next_emission.departure_time_ns.val now.val
            anchor := now.val, pacer := HpccSpec.schedule stop.val now.val } := by
      unfold Sender.release
      rw [ite_eq_right more, p']
    rw [freed]
    obtain ⟨b, closed, run⟩ := bound run
    have closed : (senderWith g q history p).closed = b := by
      rw [window_bound_refines] at closed; exact same closed
    rw [closed]
    cases b
    case true =>
      simp only [ite_true] at run ⊢
      cases same run
      exact ⟨rfl, ⟨fun h => absurd h (by simp [a]), fun h => absurd h (by simp [a]), fun _ _ => ⟨blocked, p'⟩,
          fun _ h => absurd h (by simp [w])⟩,
        fun _ h => absurd h (by simp [w]), by rw [scheduled_other loose, p']; rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    by_cases floor : now ≤ g.next_emission.departure_time_ns
    · rw [ite_eq_left floor] at run
      rw [ite_eq_left ((UScalar.le_equiv _ _).mp floor)]
      by_cases early : g.next_emission.departure_time_ns ≤ stop
      · rw [ite_eq_left early] at run
        exact up (a := q.pacer.first_pacing_time_ns) (c := q.pacer.credit_quanta) early rfl run
      · rw [ite_eq_right early] at run
        exact down (a := q.pacer.first_pacing_time_ns) (c := q.pacer.credit_quanta) early rfl run
    · rw [ite_eq_right floor] at run
      rw [ite_eq_right (mt (UScalar.le_equiv _ _).mpr floor)]
      obtain ⟨i, wait, run⟩ := bound run
      obtain ⟨c, credit, run⟩ := bound run
      rw [← released hf wait credit (by have := mt (UScalar.le_equiv _ _).mpr floor; omega)]
      by_cases early : now ≤ stop
      · rw [ite_eq_left early] at run
        exact up (a := now) early rfl run
      · rw [ite_eq_right early] at run
        exact down (a := now) early rfl run

/-! ## The restart of a flow that waited for its link -/

/-- Every step of an HPCC sender after a restart: the stored sender is valid and is `s`. -/
theorem restarted_settle {hops : Nat} {g q g1 q1 g2 tick p s} {history}
    (valid : s.Valid (flowOf q) hops) (hf : (flowOf q).Valid) (r : SenderRestarted g q history p s tick g1 q1)
    (quiet : s.deadline = none → q.rto_deadline_ns.val = 0)
    (token : g.next_emission.payload = q.pacing_timer_payload)
    (run : scalar.hpcc.settle_sender g1 q1 g1.next_emission.status = ok g2) (kind : image.FlowGeneratorKind) :
    senderOf { g2 with kind := kind } q1 history = s ∧ SenderHolds hops { g2 with kind := kind } q1 history ∧
      SenderStill g q { g2 with kind := kind } q1 := by
  have f := r.still.flowOf
  have una : s.una = q1.snd_una.val := by rw [← r.is]; rfl
  have core := settle (by rw [f]; exact hf) (by rw [f]; exact valid) run r.is r.paced.armed
    (fun x y => (r.paced.held x y).2)
    (fun x y z => by
      rcases r.paced.open' x y with ⟨h, k⟩ | ⟨h, k⟩
      · exact .inl ⟨h, k⟩
      · exact .inr ⟨h (by rw [una] at z; exact z), k⟩)
    (fun x y z => r.finished x y (by rw [una] at z; exact z)) (fun x y => (r.paced.held x y).1) r.paced.one
    (fun h => by rw [r.deadline]; exact quiet h) (by rw [r.still.payload, r.still.token]; exact token) kind
  exact ⟨core.1, core.2.1, r.still.trans core.2.2⟩

/-- **The restart after a pause or a credit return.** `restart_one` calls these two functions for
each HPCC flow that waited for the link. -/
theorem restart_spec {hops : Nat} {g q g1 q1 g2 now stop tick} {history}
    (valid : SenderHolds hops g q history)
    (run : scalar.hpcc.restart_pacer g q now stop false = ok (.Ok tick, g1, q1))
    (store : scalar.hpcc.settle_sender g1 q1 g1.next_emission.status = ok g2) :
    let s := (senderOf g q history).restart (flowOf q) now.val stop.val
    senderOf { g2 with kind := .Hpcc q1 } q1 history = s ∧
      tick.map (·.val) = HpccSpec.scheduled (senderOf g q history) s ∧
      SenderHolds hops { g2 with kind := .Hpcc q1 } q1 history ∧ SenderStill g q { g2 with kind := .Hpcc q1 } q1 := by
  intro s
  have r := restarted (history := history) valid.flow valid.paced true (fun h => by cases h) run
  simp only [Bool.false_eq_true, ite_false] at r
  have core := restarted_settle (HpccSpec.restart_valid valid.sender) valid.flow r
    (fun h => valid.quiet (by
      rw [show (Sender.restart _ _ _ _).deadline = (senderOf g q history).deadline from by
        unfold Sender.restart; (repeat' split) <;> rfl] at h
      exact h)) valid.token store (.Hpcc q1)
  exact ⟨core.1, r.tick, core.2.1, core.2.2⟩

/-! ## The retransmission timeout -/

/-- `live_timeout` accepts the timer event only if it is the current deadline of a sender with bytes
in flight. The other events change nothing. -/
theorem live_spec {g q parent live} {history}
    (run : scalar.hpcc.live_timeout g q parent = ok live) :
    live = true ↔ (senderOf g q history).deadline = some parent.key.time_ns.val ∧
      parent.payload = q.pacing_timer_payload := by
  unfold scalar.hpcc.live_timeout at run
  have rto : (q.rto_ns != 0#u64) = true ↔ q.rto_ns.val ≠ 0 := by
    simp [bne_iff_ne, UScalar.eq_equiv]
  have dead : (senderOf g q history).deadline = if q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val then
    some q.rto_deadline_ns.val else none := rfl
  rw [dead]
  by_cases r : (q.rto_ns != 0#u64) = true
  · rw [ite_eq_left r] at run
    by_cases o : q.snd_una < g.bytes_emitted
    · rw [ite_eq_left o] at run
      rw [ite_eq_left ⟨rto.mp r, (UScalar.lt_equiv _ _).mp o⟩]
      by_cases d : q.rto_deadline_ns = parent.key.time_ns
      · rw [ite_eq_left d] at run
        rw [d]
        simp only [event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at run
        have := same run
        rw [← this]
        simp [UScalar.eq_equiv, eq_comm]
      · rw [ite_eq_right d] at run
        rw [← same run]
        simp [show ¬ q.rto_deadline_ns.val = parent.key.time_ns.val from fun e => d (UScalar.eq_of_val_eq e)]
    · rw [ite_eq_right o] at run
      rw [ite_eq_right fun h => o ((UScalar.lt_equiv _ _).mpr h.2), ← same run]; simp
  · rw [ite_eq_right r] at run
    rw [ite_eq_right fun h => r (rto.mpr h.1), ← same run]; simp

/-- **The timeout.** A sender whose deadline is now goes back to the first byte that is not
acknowledged. -/
theorem timeout_spec {hops : Nat} {g q parent g' q' flow stop deadline tick} {history}
    (valid : SenderHolds hops g q history) (live : scalar.hpcc.live_timeout g q parent = ok true)
    (run : scalar.hpcc.timeout g q flow parent.key.time_ns stop = ok (.Ok (deadline, tick), g', q')) :
    let s := (senderOf g q history).timeout (flowOf q) parent.key.time_ns.val stop.val
    senderOf g' q' history = s ∧ s.deadline = some deadline.val ∧
      tick.map (·.val) = HpccSpec.scheduled (senderOf g q history) s ∧
      SenderHolds hops g' q' history ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' := by
  intro s
  have due := ((live_spec (history := history) live).mp rfl).1
  have out := valid.sender.deadline.mp (by rw [due]; rfl)
  have rto : q.rto_ns.val ≠ 0 := out.1
  have open' : q.snd_una.val < g.bytes_emitted.val := out.2
  unfold scalar.hpcc.timeout at run
  obtain ⟨o, add, run⟩ := bound run
  obtain ⟨t, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  have tv : t.val = parent.key.time_ns.val + q.rto_ns.val := plus ((same add).trans made)
  obtain ⟨⟨r, g1, q1⟩, one, run⟩ := bound run
  obtain ⟨k, good, run⟩ | ⟨e, run⟩ := tried run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  rw [good] at one
  obtain ⟨g2, store, run⟩ := bound run
  have paced := valid.paced
  have r := restarted (q := { q with next_psn := q.snd_una, rto_deadline_ns := t })
    (p := (senderOf g q history).pacer) (history := history) valid.flow
    ⟨paced.armed, paced.one, paced.held, paced.open'⟩ true (fun h => by cases h) one
  simp only [Bool.false_eq_true, ite_false] at r
  have eq : (senderWith g { q with next_psn := q.snd_una, rto_deadline_ns := t } history (senderOf g q history).pacer).restart
      (flowOf q) parent.key.time_ns.val stop.val = s := by
    simp only [s, Sender.timeout]
    congr 1
    simp only [senderWith, senderOf, rto, open', ne_eq, not_false_eq_true, and_self, ite_true, tv]
    rfl
  have f : flowOf { q with next_psn := q.snd_una, rto_deadline_ns := t } = flowOf q := rfl
  rw [f, eq] at r
  have sd : s.deadline = some t.val := by
    simp only [s, Sender.timeout, tv]
    unfold Sender.restart; (repeat' split) <;> rfl
  have core := restarted_settle (s := s) (q := { q with next_psn := q.snd_una, rto_deadline_ns := t })
    (HpccSpec.timeout_valid valid.sender (by rw [due]; rfl)) valid.flow r
    (fun h => by rw [sd] at h; cases h) valid.token store (.Hpcc q1)
  cases same run
  have still := core.2.2
  exact ⟨core.1, sd, r.tick, core.2.1, rfl, ⟨still.flow, still.rng, still.arrivals, still.payload,
    still.config, still.mtu, still.total, still.interval, still.overhead, still.rto, still.token⟩⟩

end HpccProof
