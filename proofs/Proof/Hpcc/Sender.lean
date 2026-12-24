import Proof.Hpcc.SenderLaws
import Proof.Hpcc.Host

/-!
# The shipped HPCC sender steps are the specified ones

`SenderSpec.lean` defines the steps of an HPCC sender. This file reads the sender of the
specification from the Rust state (`senderOf`), says when a Rust state is valid (`SenderHolds`), and
proves that each shipped step of `executor/src/scalar/hpcc.rs` that returns gives the state and
the outputs of the specification, and a valid state again. No theorem assumes that a number fits
its machine word: a call that returned has checked that.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime
open HpccSpec (Flow Sender Pacer Status)

/-! ## Reading a call that returned -/

namespace Run

theorem bound {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => cases e; simp at h
  | div => simp at h

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- A `?` that did not return an error had a value. -/
theorem went {α E : Type} {r : core.result.Result α E} {v : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok x => cases same run; rfl
  | Err e => cases same run

theorem present {α E : Type} {o : Option α} {e : E} {r : core.result.Result α E} {v : α}
    (some' : core.option.Option.ok_or o e = ok r)
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : o = some v := by
  cases went run
  cases o with
  | none => cases same some'
  | some x => cases same some'; rfl

/-- A `?` that found an error returned an error. -/
theorem broken {α β E F : Type} {from' : core.convert.From F E} {r : core.result.Result Never E}
    {k : core.result.Result α F → Result β} {b : β}
    (run : (do let x ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α from' r
               k x) = ok b) : ∃ e, k (.Err e) = ok b := by
  cases r with
  | Ok x => cases x
  | Err e =>
    obtain ⟨x, made, run⟩ := bound run
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at made
    obtain ⟨v, _, made⟩ := bound made
    exact ⟨v, same made ▸ run⟩

/-- `ok_or(e)?` had a value, or the call returned an error. -/
theorem asked {α β E : Type} {o : Option α} {e : E}
    {m : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β} {b : β}
    (run : (do
      let r ← core.option.Option.ok_or o e
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      m cf) = ok b) : (∃ v, o = some v ∧ m (.Continue v) = ok b) ∨ ∃ r, m (.Break r) = ok b := by
  obtain ⟨r, some', run⟩ := bound run
  obtain ⟨cf, went', run⟩ := bound run
  cases cf with
  | Continue v => exact .inl ⟨v, present some' went', run⟩
  | Break r => exact .inr ⟨r, run⟩

/-- `result?` had a value, or the call returned an error. -/
theorem tried {α β E : Type} {r : core.result.Result α E}
    {m : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β} {b : β}
    (run : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      m cf) = ok b) : (∃ v, r = .Ok v ∧ m (.Continue v) = ok b) ∨ ∃ r, m (.Break r) = ok b := by
  obtain ⟨cf, went', run⟩ := bound run
  cases cf with
  | Continue v => exact .inl ⟨v, went went', run⟩
  | Break r => exact .inr ⟨r, run⟩

theorem plus {x y z : U64} (run : U64.checked_add x y = some z) : z.val = x.val + y.val := by
  have value := U64.checked_add_bv_spec x y
  rw [run] at value
  exact value.2.1

end Run
open Run

/-! ## The sender of the specification -/

def flowOf (q : hpcc.HpccGenerator) : Flow where
  control := cfgOf q.config
  mtu := q.pacer.mtu_bytes.val
  total := q.pacer.total_bytes.val
  interval := q.pacer.pacing_interval_ns.val
  overhead := q.int_wire_bytes.val
  rto := q.rto_ns.val

def controlOf (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) : HpccSpec.State where
  windowBytes := q.window_bytes.val
  referenceWindowBytes := q.reference_window_bytes.val
  currentRateBps := q.current_rate_bps.val
  lastUpdateSeq := q.last_update_seq.val
  smoothedUQ32 := q.smoothed_u_q32.val
  incStage := q.inc_stage.val
  history := history.map histEntryOf

/-- The pacer of a sender whose emission record has this status and time. A finished flow has
status `Finished` and no stopped tick. -/
def pacerOf (status : image.GeneratorStatus) (time : U64) (q : hpcc.HpccGenerator) : Pacer :=
  if q.pacer_armed then .armed time.val
  else if q.window_parked then .held
  else match status with
    | .Stopped => .stopped time.val
    | _ => .idle

/-- The sender between two calls, and also between the parts of a call. -/
def senderOf (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) : Sender where
  control := controlOf q history
  una := q.snd_una.val
  next := q.next_psn.val
  sent := g.bytes_emitted.val
  packets := g.packets_emitted.val
  deadline := if q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val then
    some q.rto_deadline_ns.val else none
  last := q.pacer.first_pacing_time_ns.val
  pacer := pacerOf g.next_emission.status g.next_emission.departure_time_ns q

def statusOf : image.GeneratorStatus → Status
  | .Scheduled => .scheduled
  | .Blocked => .blocked
  | .Finished => .finished
  | .Stopped => .stopped

/-! ## Valid states -/

/-- A Rust sender whose flow crosses `hops` switches is valid. -/
structure SenderHolds (hops : Nat) (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) : Prop where
  flow : (flowOf q).Valid
  sender : (senderOf g q history).Valid (flowOf q) hops
  /-- The stored status is the one of the specification. -/
  status : statusOf g.next_emission.status = (senderOf g q history).status (flowOf q)
  /-- A sender with a tick does not wait for the window. -/
  one : q.pacer_armed = true → q.window_parked = false
  /-- Without a timeout the stored deadline is zero. -/
  quiet : (senderOf g q history).deadline = none → q.rto_deadline_ns.val = 0
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - q.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - q.snd_una.val
  token : g.next_emission.payload = q.pacing_timer_payload

/-- What no step of a sender changes. -/
structure SenderStill (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (g' : image.FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  flow : g'.flow = g.flow
  rng : g'.rng_state = g.rng_state
  arrivals : g'.feedback.arrivals = g.feedback.arrivals
  payload : g'.next_emission.payload = g.next_emission.payload
  config : q'.config = q.config
  mtu : q'.pacer.mtu_bytes = q.pacer.mtu_bytes
  total : q'.pacer.total_bytes = q.pacer.total_bytes
  interval : q'.pacer.pacing_interval_ns = q.pacer.pacing_interval_ns
  overhead : q'.int_wire_bytes = q.int_wire_bytes
  rto : q'.rto_ns = q.rto_ns
  token : q'.pacing_timer_payload = q.pacing_timer_payload

theorem SenderStill.refl {g q} : SenderStill g q g q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SenderStill.trans {a p b q c r} (h : SenderStill a p b q) (k : SenderStill b q c r) : SenderStill a p c r :=
  ⟨k.flow.trans h.flow, k.rng.trans h.rng, k.arrivals.trans h.arrivals, k.payload.trans h.payload,
    k.config.trans h.config, k.mtu.trans h.mtu, k.total.trans h.total, k.interval.trans h.interval,
    k.overhead.trans h.overhead, k.rto.trans h.rto, k.token.trans h.token⟩

theorem SenderStill.flowOf {g g' q q'} (h : SenderStill g q g' q') : flowOf q' = HpccProof.flowOf q := by
  simp only [HpccProof.flowOf, h.config, h.mtu, h.total, h.interval, h.overhead, h.rto]

theorem SenderHolds.rate {hops g q history} (h : SenderHolds hops g q history) : 0 < q.current_rate_bps.val :=
  HpccSpec.rate_pos h.sender h.flow.control

/-! ## The turn of the next packet -/

theorem closed_eq (g q history) : (senderOf g q history).closed =
    HpccSpec.windowBound q.next_psn.val q.snd_una.val q.window_bytes.val := rfl

theorem closed_of {g q b history} (run : hpcc.window_bound q.next_psn q.snd_una q.window_bytes = ok b) :
    (senderOf g q history).closed = b := by
  rw [window_bound_refines] at run; exact same run

/-- **The test of the pacing.** The code compares two products and does not divide. -/
theorem turn_has_come_refines (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (now : U64) (history) (hf : (flowOf q).Valid)
    (rate : 0 < q.current_rate_bps.val) :
    scalar.hpcc.turn_has_come g q now = ok (decide ((senderOf g q history).turn (flowOf q) ≤ now.val)) := by
  have key := HpccSpec.turn_le (s := senderOf g q history) (now := now.val) hf rate
  unfold scalar.hpcc.turn_has_come
  by_cases fresh : g.bytes_emitted = 0#u64
  · rw [ite_eq_left (show (senderOf g q history).sent = 0 by simp [senderOf, fresh])] at key
    rw [ite_eq_left fresh]
    exact congrArg ok (decide_eq_decide.mpr ((UScalar.le_equiv _ _).trans key.symm))
  · rw [ite_eq_right (show ¬ (senderOf g q history).sent = 0 from fun z => fresh (UScalar.eq_of_val_eq z))] at key
    rw [ite_eq_right fresh]
    obtain ⟨w, sum, wv⟩ := u64_add q.pacer.mtu_bytes q.int_wire_bytes (by rw [U64.max_eq]; exact hf.wire)
    obtain ⟨c, cost, cv⟩ := u128_mul (core.convert.num.FromU128U64.from w) (core.convert.num.FromU128U64.from hpcc.BITS_PER_BYTE_NS)
      (by rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]; exact u64_mul_fits_u128 _ _)
    obtain ⟨m, paid, mv⟩ := u128_mul (core.convert.num.FromU128U64.from q.current_rate_bps)
      (core.convert.num.FromU128U64.from (core.num.U64.saturating_sub now q.pacer.first_pacing_time_ns))
      (by rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]; exact u64_mul_fits_u128 _ _)
    simp only [sum, lift, bind_ok, cost, paid]
    refine congrArg ok (decide_eq_decide.mpr ((UScalar.le_equiv _ _).trans (Iff.trans ?_ key.symm)))
    rw [cv, mv]
    simp only [core.convert.num.FromU128U64.from_val_eq, u64_saturating_sub_val, wv, bits_per_byte_ns_val]
    rfl

/-- **The time of the next tick.** The call has no result only if a time does not fit its machine word. -/
theorem next_tick_ns_refines (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (now : U64) (history) (hf : (flowOf q).Valid)
    (rate : 0 < q.current_rate_bps.val) :
    ∃ o, scalar.hpcc.next_tick_ns g q now = ok o ∧ (∀ t, o = some t → t.val = (senderOf g q history).aim (flowOf q) now.val) ∧
      (now.val + (flowOf q).look ≤ U64.max → (senderOf g q history).turn (flowOf q) ≤ U64.max → o ≠ none) := by
  unfold scalar.hpcc.next_tick_ns
  rw [turn_has_come_refines g q now history hf rate, bind_ok]
  by_cases come : (senderOf g q history).turn (flowOf q) ≤ now.val
  · rw [decide_eq_true come]
    exact ⟨some now, rfl, fun t eq => by cases eq; exact (HpccSpec.aim_now come).symm, fun _ _ => by simp⟩
  rw [decide_eq_false come]
  simp only [Bool.false_eq_true, ite_false]
  rw [HpccSpec.aim_else (Nat.lt_of_not_le come)]
  have look : (flowOf q).look = q.config.base_rtt_ns.val := by unfold HpccSpec.Flow.look; rfl
  rw [look]
  clear look
  simp only [scalar.hpcc.look_ns, lift, bind_ok]
  have sum := U64.checked_add_bv_spec now q.config.base_rtt_ns
  cases later : U64.checked_add now q.config.base_rtt_ns with
  | none =>
    rw [later] at sum
    exact ⟨none, by simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual], fun _ h => (nomatch h),
      fun h => absurd h (Nat.not_le_of_lt sum)⟩
  | some late =>
  rw [later] at sum
  have latev : late.val = now.val + q.config.base_rtt_ns.val := sum.2.1
  have least (x : U64) : (core.cmp.impls.OrdU64.min x late).val = min x.val (now.val + q.config.base_rtt_ns.val) := by
    rw [core.cmp.impls.OrdU64.min_val, latev]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  unfold HpccSpec.Sender.turn
  by_cases fresh : g.bytes_emitted = 0#u64
  · rw [ite_eq_left fresh, ite_eq_left (show (senderOf g q history).sent = 0 by simp [senderOf, fresh])]
    exact ⟨_, rfl, fun t eq => by cases eq; exact least _, fun _ _ => by simp⟩
  rw [ite_eq_right fresh, ite_eq_right (show ¬ (senderOf g q history).sent = 0 from fun z => fresh (UScalar.eq_of_val_eq z))]
  obtain ⟨w, wire, wv⟩ := u64_add q.pacer.mtu_bytes q.int_wire_bytes (by rw [U64.max_eq]; exact hf.wire)
  obtain ⟨o, period, value⟩ := pacing_interval_ns_refines w q.current_rate_bps
  have gapv : HpccSpec.pacingIntervalNs w.val q.current_rate_bps.val =
      if (senderOf g q history).gap (flowOf q) ≤ HpccSpec.maxU64 then some ((senderOf g q history).gap (flowOf q)) else none := by
    unfold HpccSpec.pacingIntervalNs
    have := hf.mtu
    have wv : w.val = (flowOf q).mtu + (flowOf q).overhead := wv
    rw [ite_eq_right (by omega), wv]
    rfl
  rw [gapv] at value
  simp only [wire, period, bind_ok]
  cases o with
  | none =>
    refine ⟨none, by simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual], fun _ h => (nomatch h), fun _ fits => ?_⟩
    split at value
    · cases value
    · rename_i over; rw [U64.max_eq] at fits; exact absurd (Nat.le_trans (Nat.le_add_left _ _) fits) over
  | some gap =>
  split at value
  swap
  · cases value
  have gapv := Option.some.inj value
  simp only [bind_ok]
  have sum := U64.checked_add_bv_spec q.pacer.first_pacing_time_ns gap
  cases due : U64.checked_add q.pacer.first_pacing_time_ns gap with
  | none =>
    rw [due] at sum
    refine ⟨none, by simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual], fun _ h => (nomatch h), fun _ fits => ?_⟩
    rw [← gapv] at fits
    exact absurd fits (Nat.not_le_of_lt sum)
  | some turn =>
    rw [due] at sum
    have turnv : turn.val = (senderOf g q history).last + (senderOf g q history).gap (flowOf q) := by
      rw [← gapv]; exact sum.2.1
    refine ⟨some (core.cmp.impls.OrdU64.min turn late), by simp only [bind_ok], fun t eq => ?_, fun _ _ => (by simp)⟩
    rw [← Option.some.inj eq, least, turnv]

/-- **Whether a tick at `now` sends a packet.** -/
theorem ready_refines (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (now : U64) (history) (hf : (flowOf q).Valid)
    (rate : 0 < q.current_rate_bps.val) : scalar.hpcc.ready g q now = ok ((senderOf g q history).ready (flowOf q) now.val) := by
  unfold scalar.hpcc.ready Sender.ready
  by_cases more : q.next_psn < q.pacer.total_bytes
  · rw [ite_eq_left more, window_bound_refines, bind_ok, ← closed_eq g q history, turn_has_come_refines g q now history hf rate,
      decide_eq_true (show (senderOf g q history).next < (flowOf q).total from (UScalar.lt_equiv _ _).mp more)]
    cases (senderOf g q history).closed <;> rfl
  · rw [ite_eq_right more,
      decide_eq_false (show ¬ (senderOf g q history).next < (flowOf q).total from mt (UScalar.lt_equiv _ _).mpr more)]
    rfl

/-! ## The status -/

/-- **The status of a sender with a tick.** -/
theorem armed_status_refines (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (history) (hf : (flowOf q).Valid)
    (rate : 0 < q.current_rate_bps.val) : scalar.hpcc.armed_status g q =
      ok (if (senderOf g q history).ready (flowOf q) g.next_emission.departure_time_ns.val then .Scheduled else .Blocked) := by
  unfold scalar.hpcc.armed_status
  rw [ready_refines g q _ history hf rate, bind_ok]
  split <;> rfl

theorem armed_ready {g q st} (history) (hf : (flowOf q).Valid) (rate : 0 < q.current_rate_bps.val)
    (run : scalar.hpcc.armed_status g q = ok st) :
    statusOf st = if (senderOf g q history).ready (flowOf q) g.next_emission.departure_time_ns.val then .scheduled else .blocked := by
  rw [← same ((armed_status_refines g q history hf rate).symm.trans run)]
  split <;> rfl

/-- What `settle_sender` stores. -/
theorem settled {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} (run : scalar.hpcc.settle_sender g q = ok g') :
    ∃ st out, (if q.pacer.total_bytes.val ≤ q.snd_una.val then st = .Finished
        else if q.pacer_armed then scalar.hpcc.armed_status g q = ok st else st = g.next_emission.status) ∧
      out.val = g.bytes_emitted.val - q.snd_una.val ∧
      g' = { g with
        next_emission := { g.next_emission with status := st }
        feedback := { g.feedback with outstanding_bytes := out, unacknowledged_bytes := out } } := by
  unfold scalar.hpcc.settle_sender at run
  obtain ⟨g1, mark, run⟩ := bound run
  obtain ⟨out, sub, run⟩ := bound run
  have value := UScalar.sub_equiv g1.bytes_emitted q.snd_una
  rw [sub] at value
  simp only [Result.match.ok] at value
  by_cases fin : q.snd_una ≥ q.pacer.total_bytes
  · rw [ite_eq_left fin] at mark; cases same mark
    exact ⟨.Finished, out, by rw [ite_eq_left ((UScalar.le_equiv _ _).mp fin)], by simp only at value; omega, (same run).symm⟩
  · rw [ite_eq_right fin] at mark
    have fin := mt (UScalar.le_equiv _ _).mpr fin
    cases a : q.pacer_armed <;> rw [a] at mark <;> simp only [Bool.false_eq_true, ite_true, ite_false] at mark
    · cases same mark
      exact ⟨g.next_emission.status, out, by rw [ite_eq_right fin]; rfl, by omega, (same run).symm⟩
    · obtain ⟨st, reads, mark⟩ := bound mark
      cases same mark
      exact ⟨st, out, by rw [ite_eq_right fin]; exact reads, by simp only at value; omega, (same run).symm⟩

/-- `settle_sender` has a result for every sender with a rate. -/
theorem settle_sender_refines (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (hf : (flowOf q).Valid)
    (rate : 0 < q.current_rate_bps.val) (h : q.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ g', scalar.hpcc.settle_sender g q = ok g' := by
  obtain ⟨out, sub, _⟩ := u64_sub g.bytes_emitted q.snd_una h
  unfold scalar.hpcc.settle_sender
  by_cases fin : q.snd_una ≥ q.pacer.total_bytes
  · rw [ite_eq_left fin]; simp only [bind_ok, sub]; exact ⟨_, rfl⟩
  · rw [ite_eq_right fin]
    cases q.pacer_armed
    · simp only [Bool.false_eq_true, ite_false, bind_ok, sub]; exact ⟨_, rfl⟩
    · rw [armed_status_refines g q [] hf rate]
      simp only [ite_true, bind_ok, sub]; exact ⟨_, rfl⟩

/-- The flags of a sender and its status fit together before `settle_sender`. -/
structure SenderRests (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : Prop where
  one : q.pacer_armed = true → q.window_parked = false
  waits : q.window_parked = true → g.next_emission.status = .Blocked
  rests : q.pacer_armed = false → q.snd_una.val < q.pacer.total_bytes.val →
    g.next_emission.status = .Blocked ∨ g.next_emission.status = .Stopped

theorem SenderHolds.rests {hops g q history} (h : SenderHolds hops g q history) : SenderRests g q := by
  have status := h.status
  unfold Sender.status at status
  have pacer : (senderOf g q history).pacer = pacerOf g.next_emission.status g.next_emission.departure_time_ns q := rfl
  have live (off : q.pacer_armed = false) (more : q.snd_una.val < q.pacer.total_bytes.val) :
      g.next_emission.status = .Blocked ∨ g.next_emission.status = .Stopped := by
    rw [ite_eq_right (show ¬ (flowOf q).total ≤ (senderOf g q history).una from Nat.not_le_of_lt more), pacer] at status
    unfold pacerOf at status
    cases w : q.window_parked <;> cases st : g.next_emission.status <;> simp [off, w, st, statusOf] at status ⊢
  refine ⟨h.one, fun w => ?_, live⟩
  cases a : q.pacer_armed
  · have p : (senderOf g q history).pacer = .held := by rw [pacer]; simp [pacerOf, a, w]
    have less := h.sender.held p
    have order := h.sender.una_next
    have more : q.snd_una.val < q.pacer.total_bytes.val := Nat.lt_of_le_of_lt order less
    refine (live a more).resolve_right fun st => ?_
    rw [ite_eq_right (show ¬ (flowOf q).total ≤ (senderOf g q history).una from Nat.not_le_of_lt more), p, st] at status
    cases status
  · rw [h.one a] at w; cases w

/-- A sender that waits for its window is not stopped. -/
theorem SenderHolds.runs {hops g q history} (h : SenderHolds hops g q history) (w : q.window_parked = true) :
    g.next_emission.status ≠ .Stopped := by
  rw [h.rests.waits w]; simp

/-- Every step ends with `settle_sender`. It keeps the sender of the specification, and stores its status. -/
theorem settle {hops : Nat} {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {history}
    (hf : (flowOf q).Valid) (valid : (senderOf g q history).Valid (flowOf q) hops)
    (run : scalar.hpcc.settle_sender g q = ok g') (fit : SenderRests g q)
    (quiet : (senderOf g q history).deadline = none → q.rto_deadline_ns.val = 0)
    (token : g.next_emission.payload = q.pacing_timer_payload) (kind : image.FlowGeneratorKind) :
    senderOf { g' with kind := kind } q history = senderOf g q history ∧
      SenderHolds hops { g' with kind := kind } q history ∧ SenderStill g q { g' with kind := kind } q := by
  have rate := HpccSpec.rate_pos valid hf.control
  obtain ⟨st, out, status, outv, rfl⟩ := settled run
  -- The stored status gives the pacer back, and is the specified status.
  have pacer : (senderOf g q history).pacer = pacerOf g.next_emission.status g.next_emission.departure_time_ns q := rfl
  have key : pacerOf st g.next_emission.departure_time_ns q = (senderOf g q history).pacer ∧
      statusOf st = (senderOf g q history).status (flowOf q) := by
    unfold Sender.status
    by_cases fin : q.pacer.total_bytes.val ≤ q.snd_una.val
    · rw [ite_eq_left fin] at status; subst status
      rw [ite_eq_left (by exact fin)]
      refine ⟨?_, rfl⟩
      rw [pacer]
      unfold pacerOf
      cases a : q.pacer_armed <;> cases w : q.window_parked <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      cases s : g.next_emission.status <;> simp only
      have := valid.stopped g.next_emission.departure_time_ns.val (by rw [pacer]; simp [pacerOf, a, w, s])
      exact absurd fin (Nat.not_le_of_lt this)
    · rw [ite_eq_right fin] at status
      rw [ite_eq_right (by exact fin)]
      cases a : q.pacer_armed
      · rw [a] at status
        simp only [Bool.false_eq_true, ite_false] at status
        subst status
        refine ⟨rfl, ?_⟩
        rw [pacer]
        unfold pacerOf
        cases w : q.window_parked
        · rcases fit.rests a (by omega) with s | s <;> simp [a, s, statusOf]
        · simp [a, fit.waits w, statusOf]
      · rw [a] at status
        simp only [ite_true] at status
        have p : (senderOf g q history).pacer = .armed g.next_emission.departure_time_ns.val := by rw [pacer]; simp [pacerOf, a]
        rw [p]
        exact ⟨by simp [pacerOf, a], armed_ready history hf rate status⟩
  have eq : senderOf { g with
        next_emission := { g.next_emission with status := st }
        feedback := { g.feedback with outstanding_bytes := out, unacknowledged_bytes := out }
        kind := kind } q history = senderOf g q history := by
    show { senderOf g q history with pacer := pacerOf st g.next_emission.departure_time_ns q } = _
    rw [key.1]
  refine ⟨eq, ⟨hf, ?_, ?_, fit.one, ?_, outv, outv, token⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [eq]; exact valid
  · rw [eq]; exact key.2
  · rw [eq]; exact quiet

/-! ## A new packet -/

def dataOf (e : Option (roce.RoceEmission × U64)) : Option HpccSpec.Data :=
  e.map fun (e, wire) => ⟨e.psn.val, e.bytes.val, wire.val, e.retransmission⟩

/-- The payload of a new packet comes from the host's allocator. -/
def PacketAllocated (node : event.NodeId) (count next sourced : U64)
    (e : Option (roce.RoceEmission × U64)) (next' sourced' : U64) : Prop :=
  match e with
  | none => next' = next ∧ sourced' = sourced
  | some (e, _) => scalar.hpcc.allocate node count next sourced = ok (.Ok e.payload, next', sourced')

/-- What a new packet leaves alone. -/
structure SenderEmits (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (g' : image.FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  still : SenderStill g q g' q'
  emission : g'.next_emission = g.next_emission
  armed : q'.pacer_armed = q.pacer_armed
  parked : q'.window_parked = q.window_parked
  quiet : q.rto_ns.val = 0 → q'.rto_deadline_ns = q.rto_deadline_ns
  sent : q'.snd_una.val < g'.bytes_emitted.val

/-- **The packet of a tick** whose turn has come. -/
theorem emitted {g q g' q' next sourced next' sourced' node count now flow e timer} {history}
    (hf : (flowOf q).Valid) (window : q.snd_una.val ≤ q.next_psn.val)
    (yes : (senderOf g q history).ready (flowOf q) now.val)
    (run : scalar.hpcc.pace_emit g q next sourced node count now flow =
      ok (.Ok (e, timer), g', q', next', sourced')) :
    (senderOf g' q' history, dataOf (some e), timer.map (·.val)) = (senderOf g q history).send (flowOf q) now.val ∧
      SenderEmits g q g' q' ∧ PacketAllocated node count next sourced (some e) next' sourced' := by
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  have done : ¬ q.pacer.total_bytes.val ≤ q.next_psn.val := Nat.not_le_of_lt (HpccSpec.ready_iff.mp yes).1
  rw [HpccSpec.send_full yes]
  unfold scalar.hpcc.pace_emit at run
  obtain ⟨bytes, size, run⟩ := bound run
  have bytesv : bytes.val = HpccSpec.packetPayloadBytes q.pacer.mtu_bytes.val q.pacer.total_bytes.val
      q.next_psn.val := by
    obtain ⟨b, made, value⟩ := packet_payload_bytes_refines q.pacer.mtu_bytes q.pacer.total_bytes q.next_psn
    rw [same (size.symm.trans made)]; exact value
  obtain ⟨o, add, run⟩ := bound run
  obtain ⟨wire, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  have wirev : wire.val = (flowOf q).wire q.next_psn.val := by
    rw [plus ((same add).trans made), bytesv]; rfl
  clear add made size
  obtain ⟨⟨r, next1, sourced1⟩, alloc, run⟩ := bound run
  obtain ⟨payload, good, run⟩ | ⟨e, run⟩ := tried run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  obtain ⟨after, sum, run⟩ := bound run
  have afterv : after.val = q.next_psn.val + bytes.val := by
    have value := UScalar.add_equiv q.next_psn bytes
    rw [sum] at value
    simp only [Result.match.ok] at value
    exact value.2.1
  have more : q.snd_una.val < q.next_psn.val + bytes.val := by
    have := (HpccSpec.size_pos hf (psn := q.next_psn.val) (by rw [total]; omega)).1
    rw [bytesv]; simp only [flowOf] at this; omega
  have rto : (q.rto_ns != 0#u64) = true ↔ q.rto_ns.val ≠ 0 := by
    simp [bne_iff_ne, UScalar.eq_equiv]
  -- The new timeout: `timer` is set exactly when nothing was outstanding.
  have old : q.next_psn < g.bytes_emitted ↔ q.next_psn.val < g.bytes_emitted.val := UScalar.lt_equiv _ _
  have out : q.snd_una < g.bytes_emitted ↔ q.snd_una.val < g.bytes_emitted.val := UScalar.lt_equiv _ _
  have sizev : HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total q.next_psn.val = bytes.val :=
    bytesv.symm
  rw [good] at alloc
  have bump {x y : U64} {o} (add : lift (U64.checked_add x y) = ok o) {z} (made : o = some z) :
      z.val = x.val + y.val := plus ((same add).trans made)
  -- Every path builds this state. The paths differ in the new bytes and in the timeout.
  have leaf (sent' packets' due : U64) (tm : Option U64)
      (hs : sent'.val = if q.next_psn.val < g.bytes_emitted.val then g.bytes_emitted.val else after.val)
      (hp : packets'.val = if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val
        else g.packets_emitted.val + 1)
      (ht : tm.map (·.val) = (senderOf g q history).timer (flowOf q) now.val)
      (hd : (if q.rto_ns.val ≠ 0 then some due.val else none) =
        ((senderOf g q history).timer (flowOf q) now.val).or (senderOf g q history).deadline)
      (hz : q.rto_ns.val = 0 → due = q.rto_deadline_ns)
      (eq : ok (core.result.Result.Ok ((({
            psn := q.next_psn
            bytes := bytes
            retransmission := decide (q.next_psn < g.bytes_emitted)
            payload := payload } : roce.RoceEmission), wire), tm),
          { g with packets_emitted := packets', bytes_emitted := sent' },
          { q with
            pacer := { q.pacer with first_pacing_time_ns := now }
            next_psn := after
            rto_deadline_ns := due }, next1, sourced1) =
        ok ((core.result.Result.Ok (e, timer) : core.result.Result _ scalar.ExecutionError), g', q',
          next', sourced')) :
      (senderOf g' q' history, dataOf (some e), timer.map (·.val)) = ({ senderOf g q history with
          last := now.val
          next := (senderOf g q history).next +
            HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total (senderOf g q history).next
          sent := if (senderOf g q history).next < (senderOf g q history).sent then (senderOf g q history).sent
            else (senderOf g q history).next +
              HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total (senderOf g q history).next
          packets := if (senderOf g q history).next < (senderOf g q history).sent then
            (senderOf g q history).packets else (senderOf g q history).packets + 1
          deadline := ((senderOf g q history).timer (flowOf q) now.val).or (senderOf g q history).deadline },
        some ⟨(senderOf g q history).next,
          HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total (senderOf g q history).next,
          (flowOf q).wire (senderOf g q history).next,
          decide ((senderOf g q history).next < (senderOf g q history).sent)⟩,
        (senderOf g q history).timer (flowOf q) now.val) ∧
      SenderEmits g q g' q' ∧ PacketAllocated node count next sourced (some e) next' sourced' := by
    have open' : q.snd_una.val < sent'.val := by rw [hs]; split <;> omega
    cases same eq
    refine ⟨?_, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hz, open'⟩, alloc⟩
    rw [← hd, ← ht]
    simp only [senderOf, open', and_true]
    simp only [dataOf, Option.map_some, sizev, hs, hp, afterv, wirev, old]
    rfl
  have none' (h : ¬ (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val)) :
      (senderOf g q history).timer (flowOf q) now.val = none := by
    unfold HpccSpec.Sender.timer
    exact ite_eq_right fun e => h ⟨e.1, by have := e.2; simp only [senderOf] at this; omega⟩
  have kept (h : ¬ (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val)) :
      (if q.rto_ns.val ≠ 0 then some q.rto_deadline_ns.val else none) =
        ((senderOf g q history).timer (flowOf q) now.val).or (senderOf g q history).deadline := by
    rw [none' h, Option.none_or]
    simp only [senderOf]
    by_cases r : q.rto_ns.val = 0
    · simp [r]
    · have : q.snd_una.val < g.bytes_emitted.val := by omega
      simp [r, this]
  have fresh (h : q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val) :
      (senderOf g q history).timer (flowOf q) now.val = some (now.val + q.rto_ns.val) := by
    unfold HpccSpec.Sender.timer
    exact ite_eq_left ⟨h.1, by simp only [senderOf]; omega⟩
  by_cases again : q.next_psn < g.bytes_emitted
  · rw [ite_eq_left again] at run
    have again' := old.mp again
    by_cases r : (q.rto_ns != 0#u64) = true
    · rw [ite_eq_left r] at run
      by_cases o : q.snd_una < g.bytes_emitted
      · rw [ite_eq_left o] at run
        have h := fun e : (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val) => e.2 (out.mp o)
        exact leaf g.bytes_emitted g.packets_emitted q.rto_deadline_ns none (by simp [again'])
          (by simp [again']) (by rw [none' h]; rfl) (kept h) (fun _ => rfl) run
      · rw [ite_eq_right o] at run
        obtain ⟨o3, add, run⟩ := bound run
        obtain ⟨due, made, run⟩ | ⟨e, run⟩ := asked run
        rotate_left
        · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
        have h := And.intro (rto.mp r) (mt out.mpr o)
        have v := bump add made
        exact leaf g.bytes_emitted g.packets_emitted due (some due) (by simp [again'])
          (by simp [again']) (by rw [fresh h, ← v]; rfl) (by rw [fresh h, ite_eq_left h.1, v]; rfl)
          (fun z => absurd z h.1) run
    · rw [ite_eq_right r] at run
      have h := fun e : (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val) => r (rto.mpr e.1)
      exact leaf g.bytes_emitted g.packets_emitted q.rto_deadline_ns none (by simp [again'])
        (by simp [again']) (by rw [none' h]; rfl) (kept h) (fun _ => rfl) run
  · rw [ite_eq_right again] at run
    have again' := mt old.mpr again
    obtain ⟨o3, add, run⟩ := bound run
    obtain ⟨packets', made, run⟩ | ⟨e, run⟩ := asked run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    have hp := bump add made
    by_cases r : (q.rto_ns != 0#u64) = true
    · rw [ite_eq_left r] at run
      by_cases o : q.snd_una < g.bytes_emitted
      · rw [ite_eq_left o] at run
        have h := fun e : (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val) => e.2 (out.mp o)
        exact leaf after packets' q.rto_deadline_ns none (by simp [again'])
          (by simp [again', hp]) (by rw [none' h]; rfl) (kept h) (fun _ => rfl) run
      · rw [ite_eq_right o] at run
        obtain ⟨o4, add, run⟩ := bound run
        obtain ⟨due, made, run⟩ | ⟨e, run⟩ := asked run
        rotate_left
        · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
        have h := And.intro (rto.mp r) (mt out.mpr o)
        have v := bump add made
        exact leaf after packets' due (some due) (by simp [again'])
          (by simp [again', hp]) (by rw [fresh h, ← v]; rfl) (by rw [fresh h, ite_eq_left h.1, v]; rfl)
          (fun z => absurd z h.1) run
    · rw [ite_eq_right r] at run
      have h := fun e : (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val) => r (rto.mpr e.1)
      exact leaf after packets' q.rto_deadline_ns none (by simp [again'])
        (by simp [again', hp]) (by rw [none' h]; rfl) (kept h) (fun _ => rfl) run

/-! ## The next tick -/

theorem scheduled_other {b s : Sender} (h : ∀ t, b.pacer ≠ .armed t) :
    HpccSpec.scheduled b s = s.pacer.due := by
  unfold HpccSpec.scheduled; split
  · rename_i t e; exact absurd e (h t)
  · rfl

/-- **What `restart_pacer` changes**, for any sender: the status, the time of the next tick, and whether the sender has a tick or a closed
window. A sender is `Finished` afterwards only if it was so before and still has its tick. -/
theorem restart_kept {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} {v}
    (run : scalar.hpcc.restart_pacer g q now stop = ok v) : ∃ status time armed parked,
      v.2.1 = { g with next_emission := { g.next_emission with status := status, departure_time_ns := time } } ∧
      v.2.2 = { q with pacer_armed := armed, window_parked := parked } ∧
      (status = .Finished → armed = true ∧ g.next_emission.status = .Finished) := by
  unfold scalar.hpcc.restart_pacer at run
  split at run
  · cases same run
    exact ⟨g.next_emission.status, _, q.pacer_armed, q.window_parked, rfl, rfl, fun h => ⟨‹_›, h⟩⟩
  split at run
  · cases same run; exact ⟨_, _, _, _, rfl, rfl, nofun⟩
  obtain ⟨⟨status, over⟩, read, run⟩ := bound run
  simp only [uncurry] at run
  split at run
  · rename_i stopped
    cases same run
    refine ⟨_, _, _, _, rfl, rfl, fun done => ?_⟩
    subst done stopped
    split at read <;> cases same read
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run; exact ⟨_, _, _, _, rfl, rfl, nofun⟩
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · split at run <;> cases same run <;> exact ⟨_, _, _, _, rfl, rfl, nofun⟩
  · obtain ⟨_, _, run⟩ := bound run
    cases same run; exact ⟨_, _, _, _, rfl, rfl, nofun⟩

/-- What `restart_pacer` leaves behind when it makes the sender `s`. -/
structure SenderRestarted (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) (s : Sender) (tick : Option U64)
    (g' : image.FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  is : senderOf g' q' history = s
  fit : SenderRests g' q'
  tick : tick.map (·.val) = HpccSpec.scheduled (senderOf g q history) s
  still : SenderStill g q g' q'
  deadline : q'.rto_deadline_ns = q.rto_deadline_ns

/-- **`restart_pacer` is the step of the specification.** A tick, a reply, a timeout and an open link all end with it. -/
theorem restarted {g q g' q' now stop tick} {history} (hf : (flowOf q).Valid) (rate : 0 < q.current_rate_bps.val)
    (one : q.pacer_armed = true → q.window_parked = false) (waits : q.window_parked = true → g.next_emission.status ≠ .Stopped)
    (run : scalar.hpcc.restart_pacer g q now stop = ok (.Ok tick, g', q')) :
    SenderRestarted g q history ((senderOf g q history).restart (flowOf q) now.val stop.val) tick g' q' := by
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  have pacer : (senderOf g q history).pacer = pacerOf g.next_emission.status g.next_emission.departure_time_ns q := rfl
  unfold scalar.hpcc.restart_pacer at run
  cases a : q.pacer_armed
  case true =>
    rw [a] at run; simp only [ite_true] at run; cases same run
    have p : (senderOf g q history).pacer = .armed g.next_emission.departure_time_ns.val := by rw [pacer]; simp [pacerOf, a]
    have s : (senderOf g q history).restart (flowOf q) now.val stop.val = senderOf g q history := by unfold Sender.restart; rw [p]
    rw [s]
    exact ⟨rfl, ⟨one, fun w => absurd (one a) (by simp [w]), fun h => absurd h (by simp [a])⟩,
      by unfold HpccSpec.scheduled; rw [p]; rfl, .refl, rfl⟩
  rw [a] at run
  simp only [Bool.false_eq_true, ite_false] at run
  have loose : ∀ t, (senderOf g q history).pacer ≠ .armed t := by
    intro t; rw [pacer]; unfold pacerOf; rw [a]
    cases q.window_parked <;> cases g.next_emission.status <;> simp
  -- The state that the code stores, with the pacer `p`.
  have leaf {g1 : image.FlowGeneratorState} {q1 : hpcc.HpccGenerator} {tick1 : Option U64} (p : Pacer)
      (s : (senderOf g q history).restart (flowOf q) now.val stop.val = { senderOf g q history with pacer := p })
      (gen : ∃ st time, g1 = { g with next_emission := { g.next_emission with status := st, departure_time_ns := time } } ∧
        ∃ off held, q1 = { q with pacer_armed := off, window_parked := held } ∧ pacerOf st time q1 = p)
      (fit : SenderRests g1 q1) (next : tick1.map (·.val) = p.due)
      (eq : ok ((core.result.Result.Ok tick1 : core.result.Result (Option U64) scalar.ExecutionError), g1, q1) = ok (.Ok tick, g', q')) :
      SenderRestarted g q history ((senderOf g q history).restart (flowOf q) now.val stop.val) tick g' q' := by
    cases same eq
    obtain ⟨st, time, rfl, off, held, rfl, is⟩ := gen
    rw [s]
    refine ⟨?_, fit, by rw [scheduled_other loose]; exact next, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rw [← is]; rfl
  by_cases done : q.next_psn ≥ q.pacer.total_bytes
  · rw [ite_eq_left done] at run
    have done : (flowOf q).total ≤ (senderOf g q history).next := (UScalar.le_equiv _ _).mp done
    refine leaf .idle ?_ ⟨.Blocked, g.next_emission.departure_time_ns, rfl, false, false, by rw [← a], by simp [pacerOf]⟩
      ⟨fun _ => rfl, fun h => (by cases h), fun _ _ => .inl rfl⟩ rfl run
    unfold Sender.restart
    split
    · rename_i t e; exact absurd e (loose t)
    all_goals exact ite_eq_left done
  rw [ite_eq_right done] at run
  have done : ¬ (flowOf q).total ≤ (senderOf g q history).next := mt (UScalar.le_equiv _ _).mpr done
  obtain ⟨⟨gs, b⟩, look, run⟩ := bound run
  have test : gs = g.next_emission.status ∧ (b = true ↔ g.next_emission.status = .Stopped) := by
    cases st : g.next_emission.status <;> rw [st] at look <;> cases same look <;> simp
  clear look
  obtain ⟨rfl, test⟩ := test
  simp only [uncurry] at run
  cases b with
  | true =>
    have st := test.mp rfl
    have w : q.window_parked = false := by
      cases w : q.window_parked
      · rfl
      · exact absurd st (waits w)
    simp only [ite_true] at run
    have p : (senderOf g q history).pacer = .stopped g.next_emission.departure_time_ns.val := by rw [pacer]; simp [pacerOf, a, w, st]
    refine leaf (.stopped g.next_emission.departure_time_ns.val) ?_ ⟨g.next_emission.status, g.next_emission.departure_time_ns, rfl, false,
      false, by rw [← a], by simp [pacerOf, st]⟩ ⟨fun _ => rfl, fun h => (by cases h), fun _ _ => .inr st⟩ rfl run
    unfold Sender.restart
    rw [p]
    simp only
    rw [ite_eq_right done, ← p]
  | false =>
  have st : g.next_emission.status ≠ .Stopped := fun e => by cases test.mpr e
  simp only [Bool.false_eq_true, ite_false] at run
  -- A sender without a tick that has data to send.
  have again : (senderOf g q history).restart (flowOf q) now.val stop.val =
      if (senderOf g q history).closed then { senderOf g q history with pacer := .held }
      else { senderOf g q history with pacer := HpccSpec.schedule stop.val ((senderOf g q history).aim (flowOf q) now.val) } := by
    unfold Sender.restart
    split
    · rename_i t e; exact absurd e (loose t)
    · rename_i t e
      rw [pacer] at e; unfold pacerOf at e; rw [a] at e
      cases w : q.window_parked <;> cases s : g.next_emission.status <;> simp [w, s] at e st
    all_goals exact ite_eq_right done
  obtain ⟨b, shut, run⟩ := bound run
  rw [closed_of (g := g) (history := history) shut] at again
  cases b with
  | true =>
    simp only [ite_true] at run again
    exact leaf .held again ⟨.Blocked, g.next_emission.departure_time_ns, rfl, false, true, by rw [← a], by simp [pacerOf]⟩
      ⟨fun h => absurd h (by simp [a]), fun _ => rfl, fun _ _ => .inl rfl⟩ rfl run
  | false =>
  simp only [Bool.false_eq_true, ite_false] at run again
  obtain ⟨o, one', run⟩ := bound run
  obtain ⟨t, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  rw [made] at one'
  have tv : t.val = (senderOf g q history).aim (flowOf q) now.val := by
    obtain ⟨o', two, value, _⟩ := next_tick_ns_refines
      { g with next_emission := { g.next_emission with status := .Blocked } } { q with window_parked := false } now history hf rate
    exact value t (same (two.symm.trans one'))
  rw [← tv] at again
  by_cases late : t > stop
  · rw [ite_eq_left late] at run
    have late : stop.val < t.val := (UScalar.lt_equiv _ _).mp late
    have p : HpccSpec.schedule stop.val t.val = .stopped t.val := ite_eq_right (Nat.not_le_of_lt late)
    rw [p] at again
    exact leaf (.stopped t.val) again ⟨.Stopped, t, rfl, false, false, by rw [← a], by simp [pacerOf]⟩
      ⟨fun _ => rfl, fun h => (by cases h), fun _ _ => .inr rfl⟩ rfl run
  · rw [ite_eq_right late] at run
    have late : ¬ stop.val < t.val := mt (UScalar.lt_equiv _ _).mpr late
    have p : HpccSpec.schedule stop.val t.val = .armed t.val := ite_eq_left (Nat.le_of_not_lt late)
    rw [p] at again
    exact leaf (.armed t.val) again ⟨.Blocked, t, rfl, true, false, rfl, by simp [pacerOf]⟩
      ⟨fun _ => rfl, fun h => (by cases h), fun h => by cases h⟩ rfl run

/-- The step after `restart_pacer`: the stored sender is valid and is `s`. -/
theorem restarted_settle {hops : Nat} {g q g1 q1 g2 tick s} {history}
    (valid : s.Valid (flowOf q) hops) (hf : (flowOf q).Valid) (r : SenderRestarted g q history s tick g1 q1)
    (quiet : s.deadline = none → q.rto_deadline_ns.val = 0)
    (token : g.next_emission.payload = q.pacing_timer_payload)
    (run : scalar.hpcc.settle_sender g1 q1 = ok g2) (kind : image.FlowGeneratorKind) :
    senderOf { g2 with kind := kind } q1 history = s ∧ SenderHolds hops { g2 with kind := kind } q1 history ∧
      SenderStill g q { g2 with kind := kind } q1 := by
  have f := r.still.flowOf
  obtain ⟨rfl⟩ := r.is
  have core := settle (by rw [f]; exact hf) (by rw [f]; exact valid) run r.fit
    (fun h => by rw [r.deadline]; exact quiet h) (by rw [r.still.payload, r.still.token]; exact token) kind
  exact ⟨core.1, core.2.1, r.still.trans core.2.2⟩

theorem restart_deadline {f now stop} (s : Sender) : (s.restart f now stop).deadline = s.deadline := by
  unfold Sender.restart; (repeat' split) <;> rfl

/-! ## A pacing tick -/

/-- The sender whose scheduled tick arrives: the handler of the pacing timer clears the flag. -/
abbrev disarmed (q : hpcc.HpccGenerator) : hpcc.HpccGenerator := { q with pacer_armed := false }

/-- **The pacing tick.** The shipped tick of a valid sender on an open link gives the specified
sender, packet, timeout and next tick, and a valid sender again. -/
theorem pace_spec {hops : Nat} {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator}
    {next sourced next' sourced' : U64} {node count parent flow stop out} {history}
    (valid : SenderHolds hops g q history) (armed : q.pacer_armed = true)
    (run : scalar.hpcc.pace g (disarmed q) next sourced node count parent flow stop =
      ok (.Ok out, g', q', next', sourced')) :
    let tick := (senderOf g q history).tick (flowOf q) parent.key.time_ns.val stop.val
    senderOf g' q' history = tick.sender ∧ dataOf out.emission = tick.data ∧
      out.timer_ns.map (·.val) = tick.timer ∧ out.tick_ns.map (·.val) = tick.tick ∧
      SenderHolds hops g' q' history ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' ∧
      PacketAllocated node count next sourced out.emission next' sourced' := by
  intro tick
  have spec : tick.sender.Valid (flowOf q) hops := HpccSpec.tick_valid (now := parent.key.time_ns.val) (stop := stop.val) valid.flow valid.sender
  have una := valid.sender.una_next
  have free : q.window_parked = false := valid.one armed
  have live : g.next_emission.status ≠ .Stopped := by
    intro st
    have status := valid.status
    rw [st] at status
    unfold Sender.status at status
    rw [show (senderOf g q history).pacer = .armed g.next_emission.departure_time_ns.val by simp [senderOf, pacerOf, armed]] at status
    simp only [statusOf] at status
    (repeat' split at status) <;> cases status
  -- The sender after the flag is cleared.
  have base : senderOf g (disarmed q) history = { senderOf g q history with pacer := .idle } := by
    show { senderOf g q history with pacer := pacerOf g.next_emission.status g.next_emission.departure_time_ns (disarmed q) } = _
    congr 1
    unfold pacerOf
    simp only [free, Bool.false_eq_true, ite_false]
  unfold scalar.hpcc.pace at run
  rw [ready_refines g (disarmed q) _ history valid.flow valid.rate, bind_ok, base] at run
  -- The end of the step, after the packet.
  have rest {g1 : image.FlowGeneratorState} {q1 : hpcc.HpccGenerator} {data : Option HpccSpec.Data} {timer : Option Nat}
      (sent : (senderOf g1 q1 history, data, timer) =
        ({ senderOf g q history with pacer := .idle } : Sender).send (flowOf q) parent.key.time_ns.val)
      (still : SenderStill g q g1 q1) (parked : q1.window_parked = false) (off : q1.pacer_armed = false)
      (run1 : g1.next_emission.status ≠ .Stopped) (rate : q1.current_rate_bps = q.current_rate_bps)
      (quiet : (senderOf g1 q1 history).deadline = none → q1.rto_deadline_ns.val = 0)
      {t g2 q2 g3} (two : scalar.hpcc.restart_pacer g1 q1 parent.key.time_ns stop = ok (.Ok t, g2, q2))
      (three : scalar.hpcc.settle_sender g2 q2 = ok g3) :
      senderOf { g3 with kind := .Hpcc q2 } q2 history = tick.sender ∧ data = tick.data ∧ timer = tick.timer ∧
        t.map (·.val) = tick.tick ∧ SenderHolds hops { g3 with kind := .Hpcc q2 } q2 history ∧
        SenderStill g q { g3 with kind := .Hpcc q2 } q2 := by
    have f1 : flowOf q1 = flowOf q := still.flowOf
    have tickv : tick = ⟨(senderOf g1 q1 history).restart (flowOf q) parent.key.time_ns.val stop.val, data, timer,
        ((senderOf g1 q1 history).restart (flowOf q) parent.key.time_ns.val stop.val).pacer.due⟩ := by
      simp only [tick]
      unfold Sender.tick
      rw [← sent]
    have r := restarted (history := history) (by rw [f1]; exact valid.flow) (by rw [rate]; exact valid.rate)
      (fun h => by rw [off] at h; cases h) (fun h => by rw [parked] at h; cases h) two
    rw [f1] at r
    have core := restarted_settle (hops := hops) (by rw [f1]; rw [tickv] at spec; exact spec) (by rw [f1]; exact valid.flow) r
      (fun h => quiet (by rw [restart_deadline] at h; exact h))
      (by rw [still.payload, still.token]; exact valid.token) three (.Hpcc q2)
    have due := r.tick
    rw [scheduled_other (fun t => by
      show pacerOf _ _ _ ≠ _; unfold pacerOf; rw [off, parked]; cases g1.next_emission.status <;> simp)] at due
    rw [tickv]
    exact ⟨core.1, rfl, rfl, due, core.2.1, still.trans core.2.2⟩
  cases yes : ({ senderOf g q history with pacer := .idle } : Sender).ready (flowOf (disarmed q)) parent.key.time_ns.val with
  | true =>
    rw [yes] at run
    simp only [ite_true] at run
    obtain ⟨⟨r, g1, q1, n1, s1⟩, one, run⟩ := bound run
    obtain ⟨⟨e, timer⟩, good, run⟩ | ⟨e, run⟩ := tried run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    obtain ⟨⟨r2, g2, q2⟩, two, run⟩ := bound run
    obtain ⟨t, good2, run⟩ | ⟨e, run⟩ := tried run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    obtain ⟨g3, three, last⟩ := bound run
    subst good good2
    obtain ⟨sent, emits, alloc⟩ := emitted (q := disarmed q) (history := history) (by exact valid.flow) (by exact una)
      (by rw [base]; exact yes) one
    rw [base] at sent
    have still : SenderStill g q g1 q1 := ⟨emits.still.flow, emits.still.rng, emits.still.arrivals, emits.still.payload,
      emits.still.config, emits.still.mtu, emits.still.total, emits.still.interval, emits.still.overhead, emits.still.rto, emits.still.token⟩
    have rate : q1.current_rate_bps = q.current_rate_bps := by
      have := congrArg (fun x => x.1.control.currentRateBps) sent
      rw [HpccSpec.send_full yes] at this
      exact UScalar.eq_of_val_eq this
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rest sent still (emits.parked.trans free) (emits.armed.trans rfl)
      (by rw [emits.emission]; exact live) rate (fun h => by
        by_cases z : q.rto_ns.val = 0
        · rw [emits.quiet z]; exact valid.quiet (by simp [senderOf, z])
        · have z1 : q1.rto_ns.val ≠ 0 := by rw [emits.still.rto]; exact z
          simp only [senderOf] at h
          rw [ite_eq_left ⟨z1, emits.sent⟩] at h; cases h) two three
    cases same last
    exact ⟨h1, h2, h3, h4, h5, rfl, h6, alloc⟩
  | false =>
    rw [yes] at run
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r2, g2, q2⟩, two, run⟩ := bound run
    obtain ⟨t, good2, run⟩ | ⟨e, run⟩ := tried run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    obtain ⟨g3, three, last⟩ := bound run
    subst good2
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rest (data := none) (timer := none)
      (by rw [base, HpccSpec.send_not (by rw [show (flowOf q) = flowOf (disarmed q) from rfl, yes]; simp)])
      (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : SenderStill g q g (disarmed q)) free rfl live rfl
      (fun h => valid.quiet (by rw [base] at h; exact h)) two three
    cases same last
    exact ⟨h1, h2, h3, h4, h5, rfl, h6, rfl, rfl⟩

end HpccProof
