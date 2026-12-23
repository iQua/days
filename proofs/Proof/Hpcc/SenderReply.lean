import Proof.Hpcc.SenderRestart

/-!
# The shipped reply and start of an HPCC sender

`feedback_spec` covers every ACK and NACK that the host accepts: new bytes, a duplicate, the ACK
that ends the flow, and a late ACK of a finished flow.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime
open HpccSpec (Flow Sender Pacer Status)
open Run

/-- The telemetry that a reply carries, as the samples of the specification. -/
def samplesOf (links : Slice (event.LinkId × U64)) (hops : Slice hpcc.HpccIntHop) :
    Option (List HpccSpec.LinkSample) :=
  HpccSpec.reconstructSamples (links.val.map fun p => (p.1.val, p.2.val)) (hops.val.map hopOf)

theorem samples_length {links hops samples} (h : samplesOf links hops = some samples) :
    samples.length = links.val.length := by
  unfold samplesOf HpccSpec.reconstructSamples at h
  split at h
  · cases h
  · rename_i len
    simp only at h
    split at h
    · cases h
      simp only [List.length_map, ne_eq, not_not] at len
      simp [List.length_zip, len]
    · cases h

theorem Run.most {a b c : U64} (run : lift (core.cmp.impls.OrdU64.max a b) = ok c) : c.val = max a.val b.val := by
  cases same run
  simp only [core.cmp.impls.OrdU64.max]
  split <;> scalar_tac

/-- The state between the parts of a reply: the pacer flags, the fixed fields and the emission
record are untouched. -/
structure SenderMoved (q q' : hpcc.HpccGenerator) : Prop where
  config : q'.config = q.config
  pacer : q'.pacer = q.pacer
  overhead : q'.int_wire_bytes = q.int_wire_bytes
  rto : q'.rto_ns = q.rto_ns
  token : q'.pacing_timer_payload = q.pacing_timer_payload
  armed : q'.pacer_armed = q.pacer_armed
  parked : q'.window_parked = q.window_parked

theorem SenderMoved.trans {a b c} (h : SenderMoved a b) (k : SenderMoved b c) : SenderMoved a c :=
  ⟨k.config.trans h.config, k.pacer.trans h.pacer, k.overhead.trans h.overhead, k.rto.trans h.rto,
    k.token.trans h.token, k.armed.trans h.armed, k.parked.trans h.parked⟩

theorem SenderMoved.still {g q q'} (h : SenderMoved q q') : SenderStill g q g q' :=
  ⟨rfl, rfl, rfl, rfl, h.config, by rw [h.pacer], by rw [h.pacer], by rw [h.pacer], h.overhead, h.rto, h.token⟩

/-- `feedback_advance`. -/
theorem advanced {g q q' flow ack nack now fresh cancelled timer} {history}
    (run : scalar.hpcc.feedback_advance g.bytes_emitted q flow ack nack now =
      ok (.Ok (fresh, cancelled, timer), q')) (p : Pacer)
    (quiet : (senderOf g q history).deadline = none → q.rto_deadline_ns.val = 0) :
    let s := senderWith g q history p
    let moved := if s.fresh ack.val nack then s.advance (flowOf q) now.val ack.val nack else s
    fresh = s.fresh ack.val nack ∧ senderWith g q' history p = moved ∧ SenderMoved q q' ∧
      cancelled.map (·.val) = (if fresh then s.deadline else none) ∧
      timer.map (·.val) = (if fresh then moved.deadline else none) ∧
      (moved.deadline = none → q'.rto_deadline_ns.val = 0) ∧ q'.snd_una.val = moved.una ∧
      q.snd_una.val ≤ q'.snd_una.val := by
  intro s moved
  unfold scalar.hpcc.feedback_advance at run
  have una : s.una = q.snd_una.val := rfl
  have dead : s.deadline = if q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val then
    some q.rto_deadline_ns.val else none := rfl
  have test : (if ack > q.snd_una then ok true else if nack = true then ok (decide (ack = q.snd_una)) else ok false) =
      ok (s.fresh ack.val nack) := by
    unfold Sender.fresh
    rw [una]
    have lt := UScalar.lt_equiv q.snd_una ack
    have eq := UScalar.eq_equiv ack q.snd_una
    by_cases h : ack > q.snd_una
    · rw [ite_eq_left h]; simp [lt.mp h]
    · rw [ite_eq_right h]
      have h : ¬ q.snd_una.val < ack.val := mt lt.mpr h
      cases nack
      · simp [h]
      · by_cases e : ack = q.snd_una <;> simp [h, e, mt eq.mpr]
  obtain ⟨b, isFresh, run⟩ := bound run
  have isFresh := same (isFresh.symm.trans test)
  subst isFresh
  by_cases fr : s.fresh ack.val nack = true
  case neg =>
    rw [ite_eq_right fr] at run; cases same run
    have m : moved = s := ite_eq_right fr
    rw [m]
    have fr' : s.fresh ack.val nack = false := by simpa using fr
    refine ⟨fr'.symm, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp, quiet, rfl, Nat.le_refl _⟩
  rw [ite_eq_left fr] at run
  have m : moved = s.advance (flowOf q) now.val ack.val nack := ite_eq_left fr
  rw [m, fr]
  obtain ⟨i, large, run⟩ := bound run
  obtain ⟨i1, larger, run⟩ := bound run
  obtain ⟨i2, pick, run⟩ := bound run
  have iv := most large
  have i1v := most larger
  have i2v : i2.val = if nack then max q.snd_una.val ack.val else max q.next_psn.val (max q.snd_una.val ack.val) := by
    cases nack
    · rw [← same pick, i1v, iv]; rfl
    · rw [← same pick, iv]; rfl
  clear pick large larger
  -- The three ways to store the deadline.
  have leaf (due : U64) (hc : cancelled.map (·.val) = s.deadline)
      (ht : timer.map (·.val) = (s.advance (flowOf q) now.val ack.val nack).deadline)
      (hd : (if q.rto_ns.val ≠ 0 ∧ i.val < g.bytes_emitted.val then some due.val else none) =
        (s.advance (flowOf q) now.val ack.val nack).deadline)
      (hq : (s.advance (flowOf q) now.val ack.val nack).deadline = none → due.val = 0)
      (eq : ({ q with next_psn := i2, snd_una := i, rto_deadline_ns := due } : hpcc.HpccGenerator) = q')
      (eq2 : true = fresh) :
      fresh = true ∧ senderWith g q' history p = s.advance (flowOf q) now.val ack.val nack ∧ SenderMoved q q' ∧
      cancelled.map (·.val) = (if fresh then s.deadline else none) ∧
      timer.map (·.val) = (if fresh then (s.advance (flowOf q) now.val ack.val nack).deadline else none) ∧
      ((s.advance (flowOf q) now.val ack.val nack).deadline = none → q'.rto_deadline_ns.val = 0) ∧
      q'.snd_una.val = (s.advance (flowOf q) now.val ack.val nack).una ∧ q.snd_una.val ≤ q'.snd_una.val := by
    subst eq eq2
    refine ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hc, ht, hq, iv, by simp only; omega⟩
    simp only [senderWith, senderOf]
    rw [hd, iv, i2v]
    rfl
  have adv : (s.advance (flowOf q) now.val ack.val nack).deadline =
      if q.rto_ns.val ≠ 0 ∧ i.val < g.bytes_emitted.val then some (now.val + q.rto_ns.val) else none := by
    rw [iv]; rfl
  by_cases r : q.rto_ns = 0#u64
  · rw [ite_eq_left r] at run
    have r : q.rto_ns.val = 0 := by rw [r]; rfl
    have none1 : s.deadline = none := by rw [dead]; exact ite_eq_right fun h => h.1 r
    have none2 : (s.advance (flowOf q) now.val ack.val nack).deadline = none := by
      rw [adv]; exact ite_eq_right fun h => h.1 r
    have e := same run
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨⟨e1, e2, e3⟩, e4⟩ := e
    exact leaf q.rto_deadline_ns (by rw [← e2, none1]; rfl) (by rw [← e3, none2]; rfl)
      (by rw [none2]; exact ite_eq_right fun h => h.1 r) (fun _ => quiet none1) e4 e1
  rw [ite_eq_right r] at run
  have r : q.rto_ns.val ≠ 0 := fun e => r (UScalar.eq_of_val_eq e)
  obtain ⟨old, was, run⟩ := bound run
  have oldv : old.map (·.val) = s.deadline := by
    rw [dead]
    by_cases o : q.snd_una < g.bytes_emitted
    · rw [ite_eq_left o] at was
      rw [ite_eq_left ⟨r, (UScalar.lt_equiv _ _).mp o⟩, ← same was]; rfl
    · rw [ite_eq_right o] at was
      rw [ite_eq_right fun h => o ((UScalar.lt_equiv _ _).mpr h.2), ← same was]; rfl
  by_cases o : i < g.bytes_emitted
  · rw [ite_eq_left o] at run
    have o := (UScalar.lt_equiv _ _).mp o
    obtain ⟨x, add, run⟩ := bound run
    obtain ⟨t, made, run⟩ | ⟨e, run⟩ := asked run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    have tv : t.val = now.val + q.rto_ns.val := plus ((same add).trans made)
    have e := same run
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨⟨e1, e2, e3⟩, e4⟩ := e
    rw [ite_eq_left ⟨r, o⟩, ← tv] at adv
    exact leaf t (by rw [← e2, oldv]) (by rw [← e3, adv]; rfl) (by rw [adv]; exact ite_eq_left ⟨r, o⟩)
      (fun h => by rw [adv] at h; cases h) e4 e1
  · rw [ite_eq_right o] at run
    have o : ¬ i.val < g.bytes_emitted.val := mt (UScalar.lt_equiv _ _).mpr o
    rw [ite_eq_right fun h => o h.2] at adv
    have e := same run
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨⟨e1, e2, e3⟩, e4⟩ := e
    exact leaf 0#u64 (by rw [← e2, oldv]) (by rw [← e3, adv]; rfl) (by rw [adv]; exact ite_eq_right fun h => o h.2)
      (fun _ => rfl) e4 e1

/-- `feedback_control`. -/
theorem controlled {g q q' links hops packet ack before} {history history' : alloc.vec.Vec hpcc.HpccHistoryEntry}
    (hf : (flowOf q).Valid) (order : before.val ≤ q.snd_una.val)
    (run : scalar.hpcc.feedback_control q history links hops packet ack before = ok (.Ok (), q', history'))
    (p : Pacer) :
    ∃ samples, (¬ (flowOf q).total ≤ q.snd_una.val → samplesOf links hops = some samples) ∧
      (senderWith g q history.val p).learn (flowOf q) ack.val samples = some (senderWith g q' history'.val p) ∧
      SenderMoved q q' ∧ q'.next_psn = q.next_psn ∧ q'.snd_una = q.snd_una ∧ q'.rto_deadline_ns = q.rto_deadline_ns := by
  unfold scalar.hpcc.feedback_control at run
  by_cases d1 : before ≥ q.pacer.total_bytes
  · rw [ite_eq_left d1] at run; cases same run
    have d1 : (flowOf q).total ≤ before.val := (UScalar.le_equiv _ _).mp d1
    have d2 : (flowOf q).total ≤ q.snd_una.val := by omega
    exact ⟨[], fun h => absurd d2 h, ite_eq_left d2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rw [ite_eq_right d1] at run
  by_cases d2 : q.snd_una ≥ q.pacer.total_bytes
  · rw [ite_eq_left d2] at run; cases same run
    have d2 : (flowOf q).total ≤ q.snd_una.val := (UScalar.le_equiv _ _).mp d2
    exact ⟨[], fun h => absurd d2 h, ite_eq_left d2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rw [ite_eq_right d2] at run
  have d2 : ¬ (flowOf q).total ≤ q.snd_una.val := fun e => d2 ((UScalar.le_equiv _ _).mpr e)
  obtain ⟨o, read, run⟩ := bound run
  obtain ⟨v, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  obtain ⟨o', read', value⟩ := reconstruct_samples_refines links hops
  rw [← same (read.symm.trans read'), made] at value
  obtain ⟨st, state, run⟩ := bound run
  have state := same state
  obtain ⟨⟨o1, h1⟩, step, run⟩ := bound run
  obtain ⟨st', made', run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  obtain ⟨o2, h2, step', value'⟩ := on_ack_refines q.config st history ack q.next_psn (alloc.vec.Vec.deref v)
    hf.control
  have both := same (step.symm.trans step')
  simp only [Prod.mk.injEq] at both
  rw [← both.1, ← both.2, made', show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]] at value'
  obtain ⟨q2, put, run⟩ := bound run
  have put := same put
  have e := same run
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨e1, e2⟩ := e
  subst e1 e2 put state
  refine ⟨v.val.map sampleOf, fun _ => value.symm, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  unfold Sender.learn
  rw [ite_eq_right (by exact d2)]
  have value' : HpccSpec.onAck (flowOf q).control (controlOf q history.val) ack.val q.next_psn.val
      (v.val.map sampleOf) = some (stateOf st' h1.val) := value'.symm
  show (HpccSpec.onAck (flowOf q).control (controlOf q history.val) ack.val q.next_psn.val _).map _ = _
  rw [value']
  rfl

/-- `feedback_resume`. -/
theorem resumed {g q g' q' now stop tick p} {history} {fresh : Bool} (hf : (flowOf q).Valid) (paced : SenderPaced g q p)
    (run : scalar.hpcc.feedback_resume g q fresh now stop = ok (.Ok tick, g', q')) :
    SenderRestarted g q history p ((senderWith g q history p).release (flowOf q) now.val stop.val fresh) tick g' q' := by
  unfold scalar.hpcc.feedback_resume at run
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  -- The call that `feedback_resume` replaces in the simple cases.
  have call (goes : q.window_parked = false → q.pacer_armed = false → ¬ (flowOf q).total ≤ q.next_psn.val →
        ¬ (flowOf q).total ≤ q.snd_una.val → fresh = true)
      (run : scalar.hpcc.restart_pacer g q now stop true = ok (.Ok tick, g', q')) :
      SenderRestarted g q history p ((senderWith g q history p).release (flowOf q) now.val stop.val fresh) tick g' q' := by
    have r := restarted (history := history) hf paced fresh (fun _ => goes) run
    simpa only [ite_true] using r
  cases a : q.pacer_armed
  case true =>
    rw [a] at run; simp only [ite_true] at run
    have free := paced.one a
    refine call (fun _ h => absurd h (by simp [a])) ?_
    unfold scalar.hpcc.restart_pacer
    rw [a]; simp only [ite_true]
    rw [← run]
    have e : ({ q with pacer_armed := true, window_parked := false } : hpcc.HpccGenerator) = q := by
      clear * - a free; cases q; simp_all
    rw [← e]
  rw [a] at run
  simp only [Bool.false_eq_true, ite_false] at run
  by_cases d1 : q.next_psn ≥ q.pacer.total_bytes
  · rw [ite_eq_left d1] at run
    refine call (fun _ _ h => absurd ((UScalar.le_equiv _ _).mp d1) h) ?_
    unfold scalar.hpcc.restart_pacer
    rw [a]; simp only [Bool.false_eq_true, ite_false]; rw [ite_eq_left d1]; exact run
  rw [ite_eq_right d1] at run
  by_cases d2 : q.snd_una ≥ q.pacer.total_bytes
  · rw [ite_eq_left d2] at run
    refine call (fun _ _ _ h => absurd ((UScalar.le_equiv _ _).mp d2) h) ?_
    unfold scalar.hpcc.restart_pacer
    rw [a]; simp only [Bool.false_eq_true, ite_false]; rw [ite_eq_right d1, ite_eq_left d2]; exact run
  rw [ite_eq_right d2] at run
  have more : ¬ ((flowOf q).total ≤ (senderWith g q history p).next ∨ (flowOf q).total ≤ (senderWith g q history p).una) :=
    fun h => h.elim (mt (UScalar.le_equiv _ _).mpr d1) (mt (UScalar.le_equiv _ _).mpr d2)
  cases fresh
  case true =>
    simp only [ite_true, bind_ok] at run
    exact call (fun _ _ _ _ => rfl) run
  simp only [Bool.false_eq_true, ite_false] at run
  -- A reply that brings nothing new.
  have keep (release : (senderWith g q history p).release (flowOf q) now.val stop.val false = senderWith g q history p)
      (loose : ∀ t, (senderWith g q history p).pacer ≠ .armed t) (still' : p.due = none)
      (run : ok ((core.result.Result.Ok none : core.result.Result (Option U64) scalar.ExecutionError), g, q) =
        ok (.Ok tick, g', q')) :
      SenderRestarted g q history p ((senderWith g q history p).release (flowOf q) now.val stop.val false) tick g' q' := by
    cases same run
    rw [release]
    exact ⟨rfl, paced, fun _ _ h => absurd (.inr (Nat.le_of_not_lt h)) more,
      by rw [scheduled_other loose]; exact still'.symm, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  cases w : q.window_parked
  case false =>
    rw [w] at run
    simp only [Bool.false_eq_true, ite_false, bind_ok] at run
    rcases paced.open' a w with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;>
      refine keep ?_ (fun t e => by cases e) rfl run <;> exact ite_eq_right more
  case true =>
    have p' := (paced.held a w).2
    rw [w] at run
    simp only [ite_true] at run
    obtain ⟨b, unpark, run⟩ := bound run
    obtain ⟨c, closed, unpark⟩ := bound unpark
    have unpark := same unpark
    have closed : (senderWith g q history p).closed = c := by
      rw [window_bound_refines] at closed; exact same closed
    cases c
    · rw [← unpark] at run
      simp only [ite_true, decide_true, Bool.false_eq_true, not_false_eq_true] at run
      exact call (fun h => by rw [w] at h; cases h) run
    · rw [← unpark] at run
      simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at run
      subst p'
      refine keep ?_ (fun t e => by cases e) rfl run
      unfold Sender.release
      rw [ite_eq_right more]
      exact ite_eq_left closed

theorem release_deadline {f now stop fresh} (s : Sender) : (s.release f now stop fresh).deadline = s.deadline := by
  unfold Sender.release Sender.restart
  (repeat' split) <;> rfl

/-- **An ACK or a NACK.** The telemetry is read only while the flow is not finished, with the
bytes that this reply acknowledges. The sender is valid afterwards for some number of hops, which is `hops` if `links`, the path of
the flow, has this length. -/
theorem feedback_refines {hops : Nat} {g q g' q' links int packet header nack now stop out}
    {history history' : alloc.vec.Vec hpcc.HpccHistoryEntry}
    (valid : SenderHolds hops g q history.val)
    (run : scalar.hpcc.feedback g q history links int packet header nack now stop =
      ok (.Ok out, g', q', history')) :
    ∃ samples r,
      (¬ (flowOf q).total ≤ max q.snd_una.val header.acknowledgment.val → samplesOf links int = some samples) ∧
      (senderOf g q history.val).reply (flowOf q) now.val stop.val header.acknowledgment.val nack samples = some r ∧
      senderOf g' q' history'.val = r.sender ∧
      out.superseded_ns.map (·.val) = r.cancelled ∧ out.timer_ns.map (·.val) = r.timer ∧
      out.tick_ns.map (·.val) = r.tick ∧ out.snd_una_before = q.snd_una ∧
      header.acknowledgment.val ≤ g.bytes_emitted.val ∧
      (∃ n, SenderHolds n g' q' history'.val ∧ (links.val.length = hops → n = hops)) ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' := by
  unfold scalar.hpcc.feedback at run
  by_cases bad : header.acknowledgment > g.bytes_emitted
  · rw [ite_eq_left bad] at run; cases same run
  rw [ite_eq_right bad] at run
  have good : header.acknowledgment.val ≤ g.bytes_emitted.val := by
    have := mt (UScalar.lt_equiv _ _).mpr bad; omega
  obtain ⟨⟨r1, q1⟩, one, run⟩ := bound run
  obtain ⟨⟨fresh, cancelled, timer⟩, ok1, run⟩ | ⟨e, run⟩ := tried run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  obtain ⟨⟨r2, q2, h2⟩, two, run⟩ := bound run
  obtain ⟨⟨⟩, ok2, run⟩ | ⟨e, run⟩ := tried run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  obtain ⟨⟨r3, g3, q3⟩, three, run⟩ := bound run
  obtain ⟨tick, ok3, run⟩ | ⟨e, run⟩ := tried run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  rw [ok1] at one; rw [ok2] at two; rw [ok3] at three
  obtain ⟨g4, store, run⟩ := bound run
  have paced := valid.paced
  obtain ⟨freshv, movedv, move1, cancelv, timerv, quiet1, una1, order⟩ :=
    advanced (g := g) (history := history.val) one (senderOf g q history.val).pacer valid.quiet
  have full : senderWith g q history.val (senderOf g q history.val).pacer = senderOf g q history.val := rfl
  rw [full] at freshv movedv cancelv timerv quiet1 una1
  have f1 := (move1.still (g := g)).flowOf
  obtain ⟨samples, path1, learn, move2, _, una2, dead2⟩ :=
    controlled (g := g) (by rw [f1]; exact valid.flow) order two (senderOf g q history.val).pacer
  have move := move1.trans move2
  have f2 := (move.still (g := g)).flowOf
  rw [f1, movedv] at learn
  have paced2 : SenderPaced g q2 (senderOf g q history.val).pacer := by
    refine ⟨fun a => paced.armed (by rw [← move.armed]; exact a),
      fun a => (move.parked.trans (paced.one (by rw [← move.armed]; exact a))),
      fun a w => paced.held (by rw [← move.armed]; exact a) (by rw [← move.parked]; exact w),
      fun a w => (paced.open' (by rw [← move.armed]; exact a) (by rw [← move.parked]; exact w)).imp id
        fun h => ⟨fun m => h.1 ?_, h.2⟩⟩
    rw [una2, move.pacer] at m; omega
  have r := resumed (history := h2.val) (by rw [f2]; exact valid.flow) paced2 three
  rw [f2] at r
  let l := senderWith g q2 h2.val (senderOf g q history.val).pacer
  have reply : (senderOf g q history.val).reply (flowOf q) now.val stop.val header.acknowledgment.val nack samples =
      some ⟨l.release (flowOf q) now.val stop.val fresh, cancelled.map (·.val), timer.map (·.val), tick.map (·.val)⟩ := by
    unfold Sender.reply
    simp only
    rw [learn, Option.map_some, r.tick, cancelv, timerv, freshv]
    rfl
  have small : (flowOf q).total ≤ HpccSpec.maxU64 := by
    have := q.pacer.total_bytes.hBounds
    simp only [flowOf, HpccSpec.maxU64]; scalar_tac
  have una : (senderOf g q history.val).una = q.snd_una.val := rfl
  have moved2 : q2.snd_una.val = max q.snd_una.val header.acknowledgment.val := by
    rw [una2, una1]
    split
    · rfl
    · rename_i h
      have h : (senderOf g q history.val).fresh header.acknowledgment.val nack = false := by simpa using h
      simp only [Sender.fresh, Bool.or_eq_false_iff, decide_eq_false_iff_not, una] at h
      rw [una]; omega
  obtain ⟨n, ok2, path⟩ := HpccSpec.reply_valid valid.flow valid.sender small good reply
  have core := restarted_settle (hops := n) (history := h2.val) (g := g) (q := q2) (by rw [f2]; exact ok2)
    (by rw [f2]; exact valid.flow) r (fun h => by rw [dead2]; exact quiet1 (by
      obtain ⟨c, eq, _⟩ := HpccSpec.learned learn
      rw [release_deadline, eq] at h; exact h))
    (by rw [move.token]; exact valid.token) store (.Hpcc q3)
  cases same run
  have still := (move.still (g := g)).trans core.2.2
  exact ⟨samples, _, fun h => path1 (by rw [f1, ← una2, moved2]; exact h), reply, core.1, rfl, rfl, rfl, rfl, good,
    ⟨n, core.2.1, fun len => path fun h => by rw [samples_length (path1 (by rw [f1, ← una2, moved2]; exact h)), len]⟩, rfl,
    ⟨still.flow, still.rng, still.arrivals, still.payload, still.config, still.mtu, still.total,
      still.interval, still.overhead, still.rto, still.token⟩⟩

/-- `feedback_refines` for a path of the length that the history has. -/
theorem feedback_spec {hops : Nat} {g q g' q' links int packet header nack now stop out}
    {history history' : alloc.vec.Vec hpcc.HpccHistoryEntry}
    (valid : SenderHolds hops g q history.val) (path : links.val.length = hops)
    (run : scalar.hpcc.feedback g q history links int packet header nack now stop =
      ok (.Ok out, g', q', history')) :
    ∃ samples r,
      (¬ (flowOf q).total ≤ max q.snd_una.val header.acknowledgment.val → samplesOf links int = some samples) ∧
      (senderOf g q history.val).reply (flowOf q) now.val stop.val header.acknowledgment.val nack samples = some r ∧
      senderOf g' q' history'.val = r.sender ∧
      out.superseded_ns.map (·.val) = r.cancelled ∧ out.timer_ns.map (·.val) = r.timer ∧
      out.tick_ns.map (·.val) = r.tick ∧ out.snd_una_before = q.snd_una ∧
      header.acknowledgment.val ≤ g.bytes_emitted.val ∧
      SenderHolds hops g' q' history'.val ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' := by
  obtain ⟨samples, r, reads, one, two, three, four, five, six, seven, ⟨n, holds, len⟩, rest⟩ := feedback_refines valid run
  exact ⟨samples, r, reads, one, two, three, four, five, six, seven, len path ▸ holds, rest⟩

/-! ## The start of a stage -/

/-- **The start.** A stage of a collective starts a flow that has bytes to send and no tick yet. -/
theorem start_spec {hops : Nat} {g q host now out g'} {history}
    (valid : SenderHolds hops g q history) (kind : g.kind = .Hpcc q)
    (idle : (senderOf g q history).pacer = .idle) (more : ¬ (flowOf q).total ≤ q.snd_una.val)
    (run : scalar.stage.start_roce g host now = ok (out, g')) :
    ∃ q', g'.kind = .Hpcc q' ∧ senderOf g' q' history = (senderOf g q history).start now.val ∧
      out = some ⟨host, .PacingTimer, q.pacing_timer_payload, now⟩ ∧
      SenderHolds hops g' q' history ∧ SenderStill g q g' q' := by
  unfold scalar.stage.start_roce at run
  rw [kind] at run
  obtain ⟨st, status, run⟩ := bound run
  let q' : hpcc.HpccGenerator :=
    { q with pacer := { q.pacer with first_pacing_time_ns := now }, pacer_armed := true }
  have e := same run
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst e1 e2
  have spec := HpccSpec.start_valid (now := now.val) valid.sender
  have ready := armed_ready (q := q') g history valid.flow status
  refine ⟨q', rfl, rfl, rfl, ⟨valid.flow, spec, ?_, fun _ => ?_, valid.quiet, valid.outstanding,
    valid.unacknowledged, rfl⟩, ⟨rfl, rfl, rfl, valid.token.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · show statusOf st = _
    rw [ready]
    exact (ite_eq_right (by exact more)).symm
  · show q.window_parked = false
    have idle : pacerOf g.next_emission.status g.next_emission.departure_time_ns q = .idle := idle
    unfold pacerOf at idle
    cases w : q.window_parked
    · rfl
    · cases a : q.pacer_armed <;> simp [a, w] at idle

end HpccProof
