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
  else if q.window_parked then .held time.val
  else match status with
    | .Stopped => .stopped time.val
    | _ => .idle

def senderOf (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) : Sender where
  control := controlOf q history
  una := q.snd_una.val
  next := q.next_psn.val
  sent := g.bytes_emitted.val
  packets := g.packets_emitted.val
  credit := q.pacer.credit_quanta.val
  deadline := if q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val then
    some q.rto_deadline_ns.val else none
  anchor := q.pacer.first_pacing_time_ns.val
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

theorem SenderStill.flowOf {g g' q q'} (h : SenderStill g q g' q') : flowOf q' = HpccProof.flowOf q := by
  simp only [HpccProof.flowOf, h.config, h.mtu, h.total, h.interval, h.overhead, h.rto]

/-! ## The status -/

theorem closed_eq (g q history) : (senderOf g q history).closed =
    HpccSpec.windowBound q.next_psn.val q.snd_una.val q.window_bytes.val := rfl

theorem armed_ready {q : hpcc.HpccGenerator} {st} (g history) (hf : (flowOf q).Valid)
    (run : scalar.hpcc.armed_status q = ok st) :
    statusOf st = if (senderOf g q history).ready (flowOf q) then .scheduled else .blocked := by
  obtain ⟨st', run', iff, either⟩ := armed_status_refines q
  cases same (run.symm.trans run')
  have size : HpccSpec.packetPayloadBytes q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val +
      q.int_wire_bytes.val ≤ HpccSpec.maxU64 := by
    have := hf.wire
    simp only [flowOf] at this
    unfold HpccSpec.packetPayloadBytes; omega
  have max : (U128.max : Nat) = HpccSpec.maxU128 := by rw [U128.max_eq]; rfl
  have key : armedReadySpec q ↔ (senderOf g q history).ready (flowOf q) = true := by
    simp only [armedReadySpec, Sender.ready, closed_eq, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', max, size, true_and, and_assoc]
    rfl
  rcases either with rfl | rfl
  · rw [ite_eq_left (key.mp (iff.mp rfl))]; rfl
  · rw [ite_eq_right fun r => by have := iff.mpr (key.mpr r); cases this]; rfl

/-- What `settle_sender` stores. -/
theorem settled {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {parked}
    (run : scalar.hpcc.settle_sender g q parked = ok g') :
    ∃ st out, scalar.hpcc.settled_status q parked = ok st ∧ out.val = g.bytes_emitted.val - q.snd_una.val ∧
      g' = { g with
        next_emission := { g.next_emission with status := st }
        feedback := { g.feedback with outstanding_bytes := out, unacknowledged_bytes := out } } := by
  unfold scalar.hpcc.settle_sender at run
  obtain ⟨st, one, run⟩ := bound run
  obtain ⟨out, two, run⟩ := bound run
  have value := UScalar.sub_equiv g.bytes_emitted q.snd_una
  rw [two] at value
  simp only [Result.match.ok] at value
  exact ⟨st, out, one, by omega, (same run).symm⟩

/-- Every step ends with `settle_sender`. If the sender of the specification is valid with the
pacer that the step chose, the stored state is valid and is that sender. -/
theorem settle {hops : Nat} {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {parked}
    {history} {s : Sender} (hf : (flowOf q).Valid)
    (valid : s.Valid (flowOf q) hops)
    (run : scalar.hpcc.settle_sender g q parked = ok g')
    (is : { senderOf g q history with pacer := s.pacer } = s)
    (armed : q.pacer_armed = true → s.pacer = .armed g.next_emission.departure_time_ns.val)
    (held : q.pacer_armed = false → q.window_parked = true →
      s.pacer = .held g.next_emission.departure_time_ns.val)
    (stopped : q.pacer_armed = false → q.window_parked = false → s.una < (flowOf q).total →
      parked = .Stopped ∧ s.pacer = .stopped g.next_emission.departure_time_ns.val ∨
        parked = .Blocked ∧ s.pacer = .idle)
    (finished : q.pacer_armed = false → q.window_parked = false → ¬ s.una < (flowOf q).total →
      s.pacer = .idle)
    (parks : q.pacer_armed = false → q.window_parked = true → parked = .Blocked)
    (one : q.pacer_armed = true → q.window_parked = false)
    (quiet : s.deadline = none → q.rto_deadline_ns.val = 0)
    (token : g.next_emission.payload = q.pacing_timer_payload)
    (kind : image.FlowGeneratorKind) :
    senderOf { g' with kind := kind } q history = s ∧ SenderHolds hops { g' with kind := kind } q history ∧
      SenderStill g q { g' with kind := kind } q := by
  obtain ⟨st, out, status, outv, rfl⟩ := settled run
  have una : s.una = q.snd_una.val := by rw [← is]; rfl
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  -- The stored status gives the pacer back, and is the specified status.
  have key : pacerOf st g.next_emission.departure_time_ns q = s.pacer ∧
      statusOf st = s.status (flowOf q) := by
    unfold scalar.hpcc.settled_status at status
    unfold pacerOf Sender.status
    by_cases fin : q.snd_una ≥ q.pacer.total_bytes
    · rw [ite_eq_left fin] at status; cases same status
      have fin' : (flowOf q).total ≤ s.una := by rw [una, total]; exact (UScalar.le_equiv _ _).mp fin
      rw [ite_eq_left fin']
      refine ⟨?_, rfl⟩
      cases a : q.pacer_armed
      · cases w : q.window_parked
        · simp [finished a w (by omega)]
        · have := held a w
          have := valid.held _ this
          have := valid.una_next; omega
      · simp [armed a]
    · rw [ite_eq_right fin] at status
      have fin' : ¬ (flowOf q).total ≤ s.una := by
        rw [una, total]; exact fun e => fin ((UScalar.le_equiv _ _).mpr e)
      rw [ite_eq_right fin']
      cases a : q.pacer_armed
      · simp only [a, Bool.false_eq_true, ite_false] at status
        cases same status
        cases w : q.window_parked
        · rcases stopped a w (by omega) with ⟨rfl, p⟩ | ⟨rfl, p⟩ <;> simp [p, statusOf]
        · have := parks a w; subst this
          simp [held a w, statusOf]
      · simp only [a, ite_true] at status
        rw [armed a]
        refine ⟨by simp, ?_⟩
        have := armed_ready g history hf status
        rw [this]
        have r : (senderOf g q history).ready (flowOf q) = s.ready (flowOf q) := by rw [← is]; rfl
        rw [r]
  have eq : senderOf { g with
        next_emission := { g.next_emission with status := st }
        feedback := { g.feedback with outstanding_bytes := out, unacknowledged_bytes := out }
        kind := kind } q history = s := by
    rw [← is, ← key.1]; rfl
  refine ⟨eq, ⟨hf, ?_, ?_, one, ?_, outv, outv, token⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [eq]; exact valid
  · rw [eq]; exact key.2
  · rw [eq]; exact quiet

/-! ## A pacing tick -/

def dataOf (e : Option (roce.RoceEmission × U64)) : Option HpccSpec.Data :=
  e.map fun (e, wire) => ⟨e.psn.val, e.bytes.val, wire.val, e.retransmission⟩

/-- The payload of a new packet comes from the host's allocator. -/
def PacketAllocated (node : event.NodeId) (count next sourced : U64)
    (e : Option (roce.RoceEmission × U64)) (next' sourced' : U64) : Prop :=
  match e with
  | none => next' = next ∧ sourced' = sourced
  | some (e, _) => scalar.hpcc.allocate node count next sourced = ok (.Ok e.payload, next', sourced')

/-- What `pace_emit` leaves alone. -/
structure SenderEmits (e : Option (roce.RoceEmission × U64)) (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (g' : image.FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  still : SenderStill g q g' q'
  emission : g'.next_emission = g.next_emission
  armed : q'.pacer_armed = q.pacer_armed
  parked : q'.window_parked = q.window_parked
  una : q'.snd_una = q.snd_una
  quiet : e = none ∨ q.rto_ns.val = 0 → q'.rto_deadline_ns = q.rto_deadline_ns
  sent : e = none → g'.bytes_emitted = g.bytes_emitted

/-- A sender with this pacer. -/
abbrev senderWith (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) (p : Pacer) : Sender := { senderOf g q history with pacer := p }

theorem emitted {g q g' q' next sourced next' sourced' node count now flow e timer} {history}
    (hf : (flowOf q).Valid)
    (window : q.snd_una.val ≤ q.next_psn.val)
    (run : scalar.hpcc.pace_emit g q next sourced node count now flow =
      ok (.Ok (e, timer), g', q', next', sourced')) (p : Pacer) :
    (senderWith g' q' history p, dataOf e, timer.map (·.val)) =
        (senderWith g q history p).send (flowOf q) now.val ∧
      SenderEmits e g q g' q' ∧ PacketAllocated node count next sourced e next' sourced' ∧
      (e.isSome → q'.snd_una.val < g'.bytes_emitted.val) := by
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  unfold scalar.hpcc.pace_emit at run
  by_cases done : q.next_psn ≥ q.pacer.total_bytes
  · rw [ite_eq_left done] at run; cases same run
    have done := (UScalar.le_equiv _ _).mp done
    rw [HpccSpec.send_done (s := senderWith g q history p) (by simpa [senderOf, total] using done)]
    exact ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
      ⟨rfl, rfl⟩, by simp⟩
  rw [ite_eq_right done] at run
  have done : ¬ q.pacer.total_bytes.val ≤ q.next_psn.val := fun e => done ((UScalar.le_equiv _ _).mpr e)
  obtain ⟨o, earn, run⟩ := bound run
  obtain ⟨tick, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  have tickv : tick.val = q.current_rate_bps.val * q.pacer.pacing_interval_ns.val := by
    simp only [scalar.pacing_tick_credit, lift, bind_ok] at earn
    have value := U128.checked_mul_bv_spec (core.convert.num.FromU128U64.from q.current_rate_bps)
      (core.convert.num.FromU128U64.from q.pacer.pacing_interval_ns)
    rw [same earn, made] at value
    simpa only [core.convert.num.FromU128U64.from_val_eq] using value.2.1
  clear earn made
  obtain ⟨o, add, run⟩ := bound run
  obtain ⟨credit, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  have creditv : credit.val = (senderWith g q history p).credit + (senderWith g q history p).earned (flowOf q) := by
    have value := U128.checked_add_bv_spec q.pacer.credit_quanta tick
    rw [same add, made] at value
    rw [value.2.1, tickv]; rfl
  clear add made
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
  obtain ⟨cost, price, run⟩ := bound run
  have costv : cost.val = HpccSpec.packetCreditCost ((flowOf q).wire (senderWith g q history p).next) := by
    obtain ⟨b, made, value⟩ := packet_cost_refines wire
    rw [same (price.symm.trans made), value, wirev]; rfl
  by_cases short : credit < cost
  · rw [ite_eq_left short] at run; cases same run
    have short := (UScalar.lt_equiv _ _).mp short
    rw [HpccSpec.send_short (s := senderWith g q history p) done (by rw [← creditv, ← costv]; exact short), ← creditv]
    exact ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
      ⟨rfl, rfl⟩, by simp⟩
  rw [ite_eq_right short] at run
  have short : ¬ credit.val < cost.val := fun e => short ((UScalar.lt_equiv _ _).mpr e)
  rw [HpccSpec.send_full (s := senderWith g q history p) done (by rw [← creditv, ← costv]; exact short),
    ← creditv, ← costv]
  obtain ⟨left, sub, run⟩ := bound run
  have leftv : left.val = credit.val - cost.val := by
    have value := UScalar.sub_equiv credit cost
    rw [sub] at value
    simp only [Result.match.ok] at value
    omega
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
      (ht : tm.map (·.val) = (senderWith g q history p).timer (flowOf q) now.val)
      (hd : (if q.rto_ns.val ≠ 0 then some due.val else none) =
        ((senderWith g q history p).timer (flowOf q) now.val).or (senderWith g q history p).deadline)
      (hz : q.rto_ns.val = 0 → due = q.rto_deadline_ns)
      (eq : ok (core.result.Result.Ok (some (({
            psn := q.next_psn
            bytes := bytes
            retransmission := decide (q.next_psn < g.bytes_emitted)
            payload := payload } : roce.RoceEmission), wire), tm),
          { g with packets_emitted := packets', bytes_emitted := sent' },
          { q with
            pacer := { q.pacer with credit_quanta := left }
            next_psn := after
            rto_deadline_ns := due }, next1, sourced1) =
        ok ((core.result.Result.Ok (e, timer) : core.result.Result _ scalar.ExecutionError), g', q',
          next', sourced')) :
      (senderWith g' q' history p, dataOf e, timer.map (·.val)) = ({ senderWith g q history p with
          credit := credit.val - cost.val
          next := (senderWith g q history p).next +
            HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total (senderWith g q history p).next
          sent := if (senderWith g q history p).next < (senderWith g q history p).sent then (senderWith g q history p).sent
            else (senderWith g q history p).next +
              HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total (senderWith g q history p).next
          packets := if (senderWith g q history p).next < (senderWith g q history p).sent then
            (senderWith g q history p).packets else (senderWith g q history p).packets + 1
          deadline := ((senderWith g q history p).timer (flowOf q) now.val).or (senderWith g q history p).deadline },
        some ⟨(senderWith g q history p).next,
          HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total (senderWith g q history p).next,
          (flowOf q).wire (senderWith g q history p).next,
          decide ((senderWith g q history p).next < (senderWith g q history p).sent)⟩,
        (senderWith g q history p).timer (flowOf q) now.val) ∧
      SenderEmits e g q g' q' ∧ PacketAllocated node count next sourced e next' sourced' ∧
      (e.isSome → q'.snd_una.val < g'.bytes_emitted.val) := by
    have open' : q.snd_una.val < sent'.val := by rw [hs]; split <;> omega
    cases same eq
    refine ⟨?_, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      fun z => hz (z.resolve_left (by simp)), by simp⟩, alloc,
      fun _ => open'⟩
    rw [← hd, ← ht]
    simp only [senderWith, senderOf, open', and_true]
    simp only [dataOf, Option.map_some, sizev, hs, hp, leftv, afterv, wirev, old]
    rfl
  have none' (h : ¬ (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val)) :
      (senderWith g q history p).timer (flowOf q) now.val = none := by
    unfold HpccSpec.Sender.timer
    exact ite_eq_right fun e => h ⟨e.1, by have := e.2; simp only [senderOf] at this; omega⟩
  have kept (h : ¬ (q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val)) :
      (if q.rto_ns.val ≠ 0 then some q.rto_deadline_ns.val else none) =
        ((senderWith g q history p).timer (flowOf q) now.val).or (senderWith g q history p).deadline := by
    rw [none' h, Option.none_or]
    simp only [senderOf]
    by_cases r : q.rto_ns.val = 0
    · simp [r]
    · have : q.snd_una.val < g.bytes_emitted.val := by omega
      simp [r, this]
  have fresh (h : q.rto_ns.val ≠ 0 ∧ ¬ q.snd_una.val < g.bytes_emitted.val) :
      (senderWith g q history p).timer (flowOf q) now.val = some (now.val + q.rto_ns.val) := by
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

/-- The pacer that `pace_reschedule` leaves behind. -/
theorem rescheduled {g q g' q' emits now flow stop st tick} {history}
    (idle : q.pacer_armed = false) (free : q.window_parked = false)
    (out : emits = true → q.snd_una.val < g.bytes_emitted.val)
    (window : q.snd_una.val ≤ q.next_psn.val)
    (run : scalar.hpcc.pace_reschedule g q emits now flow stop = ok (.Ok (st, tick), g', q')) (p : Pacer) :
    let s := senderWith g q history p
    let pacer := s.after (flowOf q) now.val stop.val emits
    senderWith g' q' history p = s ∧ tick.map (·.val) = pacer.due ∧ SenderStill g q g' q' ∧
      q'.rto_deadline_ns = q.rto_deadline_ns ∧
      (q'.pacer_armed = true → pacer = .armed g'.next_emission.departure_time_ns.val) ∧
      (q'.pacer_armed = true → q'.window_parked = false) ∧
      (q'.window_parked = true → st = .Blocked ∧ pacer = .held g'.next_emission.departure_time_ns.val) ∧
      (q'.pacer_armed = false → q'.window_parked = false →
        st = .Stopped ∧ pacer = .stopped g'.next_emission.departure_time_ns.val ∧
            q.snd_una.val < (flowOf q).total ∨
          st = .Blocked ∧ pacer = .idle) := by
  intro s pacer
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  have still : SenderStill g q g q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold scalar.hpcc.pace_reschedule at run
  by_cases done : q.next_psn ≥ q.pacer.total_bytes
  · rw [ite_eq_left done] at run; cases same run
    have : pacer = .idle := ite_eq_left ((UScalar.le_equiv _ _).mp done)
    exact ⟨rfl, by rw [this]; rfl, still, rfl, by simp [idle], fun _ => free, by simp [free],
      fun _ _ => .inr ⟨rfl, this⟩⟩
  rw [ite_eq_right done] at run
  have done : ¬ q.pacer.total_bytes.val ≤ q.next_psn.val := fun e => done ((UScalar.le_equiv _ _).mpr e)
  obtain ⟨o, add, run⟩ := bound run
  obtain ⟨t, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  have tv : t.val = now.val + (flowOf q).interval := plus ((same add).trans made)
  by_cases late : t > stop
  · rw [ite_eq_left late] at run; cases same run
    have late := (UScalar.lt_equiv _ _).mp late
    have : pacer = .stopped t.val := by
      simp only [pacer, Sender.after]
      rw [ite_eq_right (by exact done), ite_eq_left (by omega), tv]
    exact ⟨rfl, by rw [this]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      by simp [idle], fun _ => free, by simp [free], fun _ _ => .inl ⟨rfl, this, by omega⟩⟩
  rw [ite_eq_right late] at run
  have late : ¬ stop.val < t.val := fun e => late ((UScalar.lt_equiv _ _).mpr e)
  have pick : pacer = if emits = true ∧ s.closed = true ∧ s.deadline ≠ some t.val then .held t.val
      else .armed t.val := by
    simp only [pacer, Sender.after]
    rw [ite_eq_right (by exact done), ite_eq_right (by omega), tv]
  have arm (eq : pacer = .armed t.val)
      (run : ok (core.result.Result.Ok (image.GeneratorStatus.Blocked, some t),
          { g with next_emission := { g.next_emission with departure_time_ns := t } },
          { q with pacer_armed := true }) =
        ok ((core.result.Result.Ok (st, tick) : core.result.Result _ scalar.ExecutionError), g', q')) :
      senderWith g' q' history p = s ∧ tick.map (·.val) = pacer.due ∧ SenderStill g q g' q' ∧
      q'.rto_deadline_ns = q.rto_deadline_ns ∧
      (q'.pacer_armed = true → pacer = .armed g'.next_emission.departure_time_ns.val) ∧
      (q'.pacer_armed = true → q'.window_parked = false) ∧
      (q'.window_parked = true → st = .Blocked ∧ pacer = .held g'.next_emission.departure_time_ns.val) ∧
      (q'.pacer_armed = false → q'.window_parked = false →
        st = .Stopped ∧ pacer = .stopped g'.next_emission.departure_time_ns.val ∧
            q.snd_una.val < (flowOf q).total ∨
          st = .Blocked ∧ pacer = .idle) := by
    cases same run
    exact ⟨rfl, by rw [eq]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      fun _ => eq, fun _ => free, by simp [free], by simp⟩
  have hold (eq : pacer = .held t.val)
      (run : ok (core.result.Result.Ok (image.GeneratorStatus.Blocked, none),
          { g with next_emission := { g.next_emission with departure_time_ns := t } },
          { q with window_parked := true }) =
        ok ((core.result.Result.Ok (st, tick) : core.result.Result _ scalar.ExecutionError), g', q')) :
      senderWith g' q' history p = s ∧ tick.map (·.val) = pacer.due ∧ SenderStill g q g' q' ∧
      q'.rto_deadline_ns = q.rto_deadline_ns ∧
      (q'.pacer_armed = true → pacer = .armed g'.next_emission.departure_time_ns.val) ∧
      (q'.pacer_armed = true → q'.window_parked = false) ∧
      (q'.window_parked = true → st = .Blocked ∧ pacer = .held g'.next_emission.departure_time_ns.val) ∧
      (q'.pacer_armed = false → q'.window_parked = false →
        st = .Stopped ∧ pacer = .stopped g'.next_emission.departure_time_ns.val ∧
            q.snd_una.val < (flowOf q).total ∨
          st = .Blocked ∧ pacer = .idle) := by
    cases same run
    exact ⟨rfl, by rw [eq]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      by simp [idle], by simp [idle], fun _ => ⟨rfl, eq⟩, by simp⟩
  cases emits with
  | false => exact arm (by rw [pick]; simp) run
  | true =>
    simp only [ite_true] at run
    obtain ⟨b, closed, run⟩ := bound run
    have closed : s.closed = b := by
      rw [window_bound_refines] at closed; exact same closed
    cases b with
    | false => exact arm (by rw [pick]; simp [closed]) run
    | true =>
      simp only [ite_true] at run
      have open' := out rfl
      by_cases r : (q.rto_ns != 0#u64) = true
      · rw [ite_eq_left r] at run
        have r : q.rto_ns.val ≠ 0 := by simpa [bne_iff_ne, UScalar.eq_equiv] using r
        have due : s.deadline = some q.rto_deadline_ns.val := by simp [s, senderOf, r, open']
        by_cases d : q.rto_deadline_ns = t
        · rw [ite_eq_left d] at run
          exact arm (by rw [pick]; simp [due, d]) run
        · rw [ite_eq_right d] at run
          have d : q.rto_deadline_ns.val ≠ t.val := fun e => d (UScalar.eq_of_val_eq e)
          exact hold (by rw [pick]; simp [due, d, closed]) run
      · rw [ite_eq_right r] at run
        have r : q.rto_ns.val = 0 := by simpa [bne_iff_ne, UScalar.eq_equiv] using r
        have due : s.deadline = none := by simp [s, senderOf, r]
        exact hold (by rw [pick]; simp [due, closed]) run

theorem SenderStill.trans {a p b q c r} (h : SenderStill a p b q) (k : SenderStill b q c r) : SenderStill a p c r :=
  ⟨k.flow.trans h.flow, k.rng.trans h.rng, k.arrivals.trans h.arrivals, k.payload.trans h.payload,
    k.config.trans h.config, k.mtu.trans h.mtu, k.total.trans h.total, k.interval.trans h.interval,
    k.overhead.trans h.overhead, k.rto.trans h.rto, k.token.trans h.token⟩

/-- The sender whose scheduled tick arrives: the handler of the pacing timer clears the flag. -/
abbrev disarmed (q : hpcc.HpccGenerator) : hpcc.HpccGenerator := { q with pacer_armed := false }

/-- **The pacing tick.** The shipped tick of a valid sender on an open link gives the specified
sender, packet, timeout and next tick, and a valid sender again. -/
theorem pace_spec {hops : Nat} {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator}
    {next sourced next' sourced' : U64} {node count parent flow stop out} {history}
    (valid : SenderHolds hops g q history) (armed : q.pacer_armed = true)
    (now : g.next_emission.departure_time_ns = parent.key.time_ns)
    (run : scalar.hpcc.pace g (disarmed q) next sourced node count parent flow stop =
      ok (.Ok out, g', q', next', sourced')) :
    let tick := (senderOf g q history).tick (flowOf q) parent.key.time_ns.val stop.val
    senderOf g' q' history = tick.sender ∧ dataOf out.emission = tick.data ∧
      out.timer_ns.map (·.val) = tick.timer ∧ out.tick_ns.map (·.val) = tick.tick ∧
      SenderHolds hops g' q' history ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' ∧
      PacketAllocated node count next sourced out.emission next' sourced' := by
  intro tick
  have spec := HpccSpec.tick_valid (now := parent.key.time_ns.val) (stop := stop.val) valid.flow valid.sender
  have una := valid.sender.una_next
  have free : (disarmed q).window_parked = false := valid.one armed
  have total : (flowOf q).total = q.pacer.total_bytes.val := rfl
  have flow' : flowOf (disarmed q) = flowOf q := rfl
  have base : senderWith g (disarmed q) history .idle = { senderOf g q history with pacer := .idle } := rfl
  unfold scalar.hpcc.pace at run
  -- The part after the test of the window.
  have rest (open' : ¬ ((senderOf g q history).next < (flowOf q).total ∧ (senderOf g q history).closed = true))
      {r : core.result.Result (Option (roce.RoceEmission × U64) × Option U64) scalar.ExecutionError}
      {g1 q1 n1 s1}
      (one : scalar.hpcc.pace_emit g (disarmed q) next sourced node count parent.key.time_ns flow =
        ok (r, g1, q1, n1, s1)) {e timer} (good : r = .Ok (e, timer))
      {r2 : core.result.Result (image.GeneratorStatus × Option U64) scalar.ExecutionError} {g2 q2}
      (two : scalar.hpcc.pace_reschedule g1 q1 e.isSome parent.key.time_ns flow stop = ok (r2, g2, q2))
      {st t} (good2 : r2 = .Ok (st, t)) {g3} (three : scalar.hpcc.settle_sender g2 q2 st = ok g3)
      (last : ok ((core.result.Result.Ok { emission := e, tick_ns := t, timer_ns := timer } :
          core.result.Result _ scalar.ExecutionError), { g3 with kind := .Hpcc q2 }, q2, n1, s1) =
        ok (.Ok out, g', q', next', sourced')) :
      senderOf g' q' history = tick.sender ∧ dataOf out.emission = tick.data ∧
      out.timer_ns.map (·.val) = tick.timer ∧ out.tick_ns.map (·.val) = tick.tick ∧
      SenderHolds hops g' q' history ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' ∧
      PacketAllocated node count next sourced out.emission next' sourced' := by
    subst good good2
    obtain ⟨sent, emits, alloc, outstanding⟩ := emitted (q := disarmed q) (history := history)
      (by exact valid.flow) (by exact una) one
      (senderOf g q history).pacer
    have full : senderWith g (disarmed q) history (senderOf g q history).pacer = senderOf g q history := rfl
    rw [full, flow'] at sent
    have f1 : flowOf q1 = flowOf q := emits.still.flowOf
    have tickv : tick = _ := ite_eq_right open'
    rw [← sent] at tickv
    simp only at tickv
    have some' : (dataOf e).isSome = e.isSome := by cases e <;> rfl
    rw [some'] at tickv
    have sentv : (senderWith g1 q1 history (senderOf g q history).pacer) = ((senderOf g q history).send (flowOf q)
        parent.key.time_ns.val).1 := congrArg Prod.fst sent
    have una1 : q1.snd_una.val ≤ q1.next_psn.val := by
      have una' : tick.sender.una ≤ tick.sender.next := spec.una_next
      rw [tickv] at una'; exact una'
    obtain ⟨keep, due, still, deadline, a, o, h, i⟩ := rescheduled (history := history)
      (emits.armed.trans rfl) (emits.parked.trans free) outstanding una1 two (senderOf g q history).pacer
    rw [f1] at due a h i
    have f2 : flowOf q2 = flowOf q := still.flowOf.trans f1
    have sv : tick.sender = { senderWith g1 q1 history (senderOf g q history).pacer with
        pacer := (senderWith g1 q1 history (senderOf g q history).pacer).after (flowOf q)
          parent.key.time_ns.val stop.val e.isSome } := by rw [tickv]
    have pv := congrArg Sender.pacer sv
    simp only at pv
    have core := settle (hops := hops) (history := history) (s := tick.sender) (by rw [f2]; exact valid.flow)
      (by rw [f2]; exact spec) three (by rw [sv, ← keep]) (fun x => by rw [pv]; exact a x)
      (fun _ x => by rw [pv]; exact (h x).2) (fun x y _ => by
        rw [pv]
        rcases i x y with ⟨p, q, _⟩ | ⟨p, q⟩
        · exact .inl ⟨p, q⟩
        · exact .inr ⟨p, q⟩)
      (fun x y z => by
        rw [pv]
        rcases i x y with ⟨_, _, w⟩ | ⟨_, q⟩
        · refine absurd ?_ z
          rw [f2, sv]; exact w
        · exact q) (fun _ x => (h x).1) o ?_ ?_ (.Hpcc q2)
    · cases same last
      refine ⟨core.1, by rw [tickv], by rw [tickv], by rw [tickv]; exact due, core.2.1, rfl,
        ?_, alloc⟩
      have := (emits.still.trans still).trans core.2.2
      exact ⟨this.flow, this.rng, this.arrivals, this.payload, this.config, this.mtu, this.total,
        this.interval, this.overhead, this.rto, this.token⟩
    · intro none'
      rw [deadline]
      by_cases r : q.rto_ns.val = 0
      · rw [emits.quiet (.inr r)]
        exact valid.quiet (by simp [senderOf, r])
      · have r1 : q1.rto_ns.val ≠ 0 := by rw [emits.still.rto]; exact r
        rw [sv] at none'
        simp only [senderOf, r1, ne_eq, not_false_eq_true, true_and, ite_eq_right_iff, reduceCtorEq,
          imp_false] at none'
        have d := valid.quiet
        -- No byte is outstanding, so no packet left and nothing changed.
        cases e with
        | some e => exact absurd (outstanding rfl) none'
        | none =>
          rw [emits.quiet (.inl rfl)]
          rw [emits.una, emits.sent rfl] at none'
          exact valid.quiet (by simp only [senderOf]; rw [ite_eq_right fun x => none' x.2])
    · rw [still.payload, emits.still.payload, still.token, emits.still.token]; exact valid.token
  -- One proof for both places where the code sends.
  have go (open' : ¬ ((senderOf g q history).next < (flowOf q).total ∧ (senderOf g q history).closed = true))
      (run : (do
        let (r, generator1, sender1, next1, sourced1) ← scalar.hpcc.pace_emit g (disarmed q) next sourced node
          count parent.key.time_ns flow
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (emission, timer_ns) := val
          let b1 := core.option.Option.is_some emission
          let (r1, generator2, sender2) ← scalar.hpcc.pace_reschedule generator1 sender1 b1
            parent.key.time_ns flow stop
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (parked_status, tick_ns) := val1
            let generator3 ← scalar.hpcc.settle_sender generator2 sender2 parked_status
            ok (core.result.Result.Ok
                ({ emission := emission, tick_ns := tick_ns, timer_ns := timer_ns } : scalar.hpcc.TickOutcome),
              { generator3 with kind := (image.FlowGeneratorKind.Hpcc sender2) }, sender2, next1, sourced1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              scalar.hpcc.TickOutcome (core.convert.FromSame scalar.ExecutionError) residual
            ok (r2, generator2, sender2, next1, sourced1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            scalar.hpcc.TickOutcome (core.convert.FromSame scalar.ExecutionError) residual
          ok (r1, generator1, sender1, next1, sourced1)) = ok (.Ok out, g', q', next', sourced')) :
      senderOf g' q' history = tick.sender ∧ dataOf out.emission = tick.data ∧
      out.timer_ns.map (·.val) = tick.timer ∧ out.tick_ns.map (·.val) = tick.tick ∧
      SenderHolds hops g' q' history ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' ∧
      PacketAllocated node count next sourced out.emission next' sourced' := by
    obtain ⟨⟨r, g1, q1, n1, s1⟩, one, run⟩ := bound run
    obtain ⟨⟨e, timer⟩, good, run⟩ | ⟨e, run⟩ := tried run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    obtain ⟨⟨r2, g2, q2⟩, two, run⟩ := bound run
    obtain ⟨⟨st, t⟩, good2, run⟩ | ⟨e, run⟩ := tried run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    obtain ⟨g3, three, last⟩ := bound run
    exact rest open' one good two good2 three last
  by_cases more : (disarmed q).next_psn < (disarmed q).pacer.total_bytes
  · rw [ite_eq_left more] at run
    have more' : (senderOf g q history).next < (flowOf q).total := (UScalar.lt_equiv _ _).mp more
    obtain ⟨b, closed, run⟩ := bound run
    have closed : (senderOf g q history).closed = b := by
      rw [window_bound_refines] at closed; exact same closed
    cases b with
    | false => exact go (by simp [closed]) run
    | true =>
      simp only [ite_true] at run
      obtain ⟨g1, set, run⟩ := bound run
      have tickv : tick = ⟨{ senderOf g q history with pacer := .held parent.key.time_ns.val },
          none, none, none⟩ := ite_eq_left ⟨more', closed⟩
      have core := settle (q := { disarmed q with window_parked := true }) (hops := hops) (history := history)
        (s := tick.sender) valid.flow spec set
        (by rw [tickv]; rfl) (fun h => by cases h) (fun _ _ => by rw [tickv, now]) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ _ => rfl) (fun h => by cases h)
        (fun h => valid.quiet (by rw [tickv] at h; exact h)) valid.token
        (.Hpcc { disarmed q with window_parked := true })
      cases same run
      refine ⟨core.1, by rw [tickv]; rfl, by rw [tickv]; rfl, by rw [tickv]; rfl, core.2.1, rfl, ?_, rfl, rfl⟩
      have := core.2.2
      exact ⟨this.flow, this.rng, this.arrivals, this.payload, this.config, this.mtu, this.total,
        this.interval, this.overhead, this.rto, this.token⟩
  · rw [ite_eq_right more] at run
    exact go (fun h => more ((UScalar.lt_equiv _ _).mpr h.1)) run

end HpccProof
