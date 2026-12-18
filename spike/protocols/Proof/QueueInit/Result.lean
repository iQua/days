import Proof.QueueInit.Funs
import Proof.Words
import LeanGuard.Days.Scheduler

namespace QueueInitProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open RustQueueInit.model RustQueueInit.image RustQueueInit.mechanism_trace
open RustQueueInit.scalar
open LeanGuard.Days
open Protocols (success)

abbrev Fraction := RustQueueInit.num_rational.Ratio Nat

def rational (x : Fraction) : Rat := (x.numer : Rat) / (x.denom : Rat)

def values (xs : Vec U64) : List Nat := xs.val.map (·.val)

def clock (s : WfqSchedulerState) : Semantics.Wfq.State :=
  ⟨rational s.virtual_time, s.last_updated_ns.val, s.finish_times.val.map rational,
    values s.active_packets⟩

def recordedClock (s : WfqReplayState) : Semantics.Wfq.State :=
  ⟨rational s.virtual_time, s.last_updated_ns.val, s.finish_times.val.map rational,
    values s.active_packets⟩

def project : SchedulerKind → Scheduler.State
  | .Fifo => .fifo
  | .StaticPriority ps => .sp (values ps)
  | .DeficitRoundRobin s => .drr (values s.quanta_bytes) s.current_class.val (values s.deficits_bytes)
  | .WeightedRoundRobin s =>
    .wrr (values s.weights) s.current_class.val (values s.packets_sent_in_round)
  | .WeightedFairQueue s =>
    .wfq (values s.weights) (clock s)
      (Std.HashMap.ofList (s.packet_finish_times.map (fun e => (e.1.val, rational e.2))))

/-- Both the device-facing number and the label used by the replay boundary
    refer to the discipline represented by the state. -/
theorem tags_refine (s : SchedulerKind) :
    match project s with
    | .fifo => s.code = ok 0#u8 ∧ s.label = ok (toStr "FIFO")
    | .sp _ => s.code = ok 1#u8 ∧ s.label = ok (toStr "SP")
    | .wfq .. => s.code = ok 2#u8 ∧ s.label = ok (toStr "WFQ")
    | .drr .. => s.code = ok 3#u8 ∧ s.label = ok (toStr "DRR")
    | .wrr .. => s.code = ok 4#u8 ∧ s.label = ok (toStr "WRR")
    | .hostFifo => False := by
  cases s <;> exact ⟨rfl, rfl⟩

private theorem zeros (v : Vec U64) :
    ∃ xs, alloc.vec.from_elem_global core.clone.CloneU64 0#u64 v.len = ok xs ∧
      values xs = List.replicate v.length 0 := by
  obtain ⟨xs, run, rows, _⟩ := success
    (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 v.len rfl)
  refine ⟨xs, run, ?_⟩
  rw [values, rows, List.map_replicate, Vec.len_val]
  rfl

/-- Freshness is a statement about initial state, independent of the
    separate configuration validation for the supplied weights. -/
theorem sp_initial_refines (priorities : Vec U64) :
    ∃ s, SchedulerKind.static_priority priorities = ok s ∧
      project s = .sp (values priorities) ∧ (project s).fresh := by
  exact ⟨.StaticPriority priorities, rfl, rfl, rfl⟩

theorem drr_initial_refines (quanta : Vec U64) :
    ∃ s, DrrSchedulerState.new quanta = ok s ∧
      SchedulerKind.deficit_round_robin quanta = ok (.DeficitRoundRobin s) ∧
      project (.DeficitRoundRobin s) =
        .drr (values quanta) 0 (List.replicate quanta.length 0) ∧
      (project (.DeficitRoundRobin s)).fresh := by
  obtain ⟨credit, run, eq⟩ := zeros quanta
  refine ⟨⟨quanta, credit, 0#u64⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [SchedulerKind.deficit_round_robin, DrrSchedulerState.new, run, project, eq,
      Scheduler.State.fresh, List.all_replicate]

theorem wrr_initial_refines (weights : Vec U64) :
    ∃ s, WrrSchedulerState.new weights = ok s ∧
      SchedulerKind.weighted_round_robin weights = ok (.WeightedRoundRobin s) ∧
      project (.WeightedRoundRobin s) =
        .wrr (values weights) 0 (List.replicate weights.length 0) ∧
      (project (.WeightedRoundRobin s)).fresh := by
  obtain ⟨sent, run, eq⟩ := zeros weights
  refine ⟨⟨weights, sent, 0#u64⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [SchedulerKind.weighted_round_robin, WrrSchedulerState.new, run, project, eq,
      Scheduler.State.fresh, List.all_replicate]

theorem wfq_zero_refines :
    zero_rational = ok ⟨0, 1⟩ ∧ rational ⟨0, 1⟩ = 0 := by
  constructor
  · simp [zero_rational, RustQueueInit.num_rational.Ratio.from_integer,
      RustQueueInit.num_rational.Ratio.new_raw,
      RustQueueInit.num_bigint.biguint.BigUint.Insts.CoreConvertFromU8.from,
      RustQueueInit.num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one]
  · simp [rational]

private abbrev cloneFraction :=
  RustQueueInit.num_rational.Ratio.Insts.CoreCloneClone
    RustQueueInit.num_bigint.biguint.BigUint.Insts.CoreCloneClone

private theorem copy_fraction (x : Fraction) :
    RustQueueInit.num_rational.Ratio.Insts.CoreCloneClone.clone
      RustQueueInit.num_bigint.biguint.BigUint.Insts.CoreCloneClone x = ok x := by
  simp [RustQueueInit.num_rational.Ratio.Insts.CoreCloneClone.clone,
    RustQueueInit.num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone]

theorem wfq_initial_refines (weights : Vec U64) :
    ∃ s, WfqSchedulerState.new weights = ok s ∧
      SchedulerKind.weighted_fair_queue weights = ok (.WeightedFairQueue s) ∧
      project (.WeightedFairQueue s) =
        .wfq (values weights) (Semantics.Wfq.initial weights.length) ∅ ∧
      (project (.WeightedFairQueue s)).fresh := by
  obtain ⟨active, zerosRun, zerosVal⟩ := zeros weights
  obtain ⟨tags, tagsRun, tagsVal, _⟩ := success
    (alloc.vec.from_elem_global_spec cloneFraction ⟨0, 1⟩ weights.len (copy_fraction _))
  let state : WfqSchedulerState := ⟨weights, ⟨0, 1⟩, 0#u64, tags, active, []⟩
  have init : WfqSchedulerState.new weights = ok state := by
    unfold cloneFraction at tagsRun
    simp only [WfqSchedulerState.new, state, bind_ok, RustQueueInit.num_rational.Ratio.from_integer,
      RustQueueInit.num_rational.Ratio.new_raw,
      RustQueueInit.num_bigint.biguint.BigUint.Insts.CoreConvertFromU8.from,
      RustQueueInit.num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one,
      RustQueueInit.alloc.collections.btree.map.BTreeMapKVGlobal.new,
      show (0#u8).val = 0 from rfl, copy_fraction, zerosRun, tagsRun]
  have projected : project (.WeightedFairQueue state) =
      .wfq (values weights) (Semantics.Wfq.initial weights.length) ∅ := by
    simp [project, clock, state, Semantics.Wfq.initial, tagsVal, zerosVal,
      rational]
  refine ⟨state, init, by simp [SchedulerKind.weighted_fair_queue, init], projected, ?_⟩
  rw [projected]
  simp [Scheduler.State.fresh, values, Vec.length]

private theorem copy_vec {X : Type} (cl : core.clone.Clone X) (law : ∀ x, cl.clone x = ok x)
    (v : Vec X) : alloc.vec.CloneVec.clone cl v = ok v := by
  obtain ⟨s, run, eq⟩ := success
    (Slice.clone_spec (s := v.slice) (clone := cl.clone) (fun x _ => law x))
  simp only [alloc.vec.CloneVec.clone, run, bind_tc_ok, ← eq]

/-- This comparison is field-for-field, even for arbitrary raw ratios. -/
theorem replay_clock_refines (s : WfqSchedulerState) :
    WfqReplayState.of s =
      ok ⟨s.virtual_time, s.last_updated_ns, s.finish_times, s.active_packets⟩ := by
  simp only [WfqReplayState.of, copy_fraction,
    copy_vec cloneFraction copy_fraction, copy_vec core.clone.CloneU64 (fun _ => rfl), bind_ok]

/-- This is the pre-CSV record. The enqueue caller can overwrite its
    initial pfc_priority after this constructor returns. -/
theorem wfq_record_refines (kind : WfqTransitionKind) (key : RustQueueInit.event.EventKey)
    (node : U64) (slot : Usize) (rate : U64) (state : WfqSchedulerState)
    (packet : PacketDescriptor) (start finish : Option Fraction)
    (queued : Vec WfqQueuedPacket) (paused : Vec U8) :
    ∃ record : WfqTransitionRecord,
      wfq_record kind key node slot rate state packet start finish queued paused =
        ok (.Wfq record) ∧
      record.key = key ∧ record.node = node ∧ record.queue_id.val = slot.val ∧
      record.kind = kind ∧ record.rate_bps = rate ∧ record.weights = state.weights ∧
      record.packet = ⟨packet.id, packet.flow, packet.size_bytes⟩ ∧
      record.virtual_start = start ∧ record.finish = finish ∧
      recordedClock record.after = clock state ∧ record.queued_packets = queued ∧
      record.paused_priorities = paused ∧ record.pfc_priority = 0#u8 := by
  have slotVal : (UScalar.cast .U64 slot).val = slot.val := by
    have bound : slot.val < 2 ^ System.Platform.numBits := BitVec.isLt slot.bv
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega
  simp only [wfq_record, RustQueueInit.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    lift, bind_ok, core.result.Result.unwrap_or, copy_vec core.clone.CloneU64 (fun _ => rfl),
    scheduler_packet, replay_clock_refines]
  exact ⟨_, rfl, rfl, rfl, slotVal, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem byte_data (b : ByteArray) : b.toList = b.data.toList := by
  have loop (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    fun_induction ByteArray.toList.loop with
    | case1 i acc hi ih =>
      have bound : i < b.data.toList.length := by simpa using hi
      rw [ih, List.drop_eq_getElem_cons bound, List.reverse_cons, List.append_assoc]
      simp [ByteArray.get!, getElem!_pos, hi]
    | case2 i acc hi =>
      rw [List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
  exact loop 0 []

private theorem owned_string (s : String) (h : s.toByteArray.size ≤ U32.max) :
    RustQueueInit.alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr s h) = ok s := by
  have bytes : ByteArray.mk ((toStr s h).val.map (fun b => UInt8.ofNat b.val)).toArray =
      s.toByteArray := by
    apply ByteArray.ext
    rw [toStr, Slice.from_val, List.map_map]
    change (s.toByteArray.toList.map (fun b => UInt8.ofNat b.toNat)).toArray = _
    simp [byte_data]
  rw [RustQueueInit.alloc.string.String.Insts.CoreConvertFromShared0Str.from, bytes,
    String.fromUTF8?, dite_eq_left s.isValidUTF8]
  rfl

/-- The shared device planner reads the same class count or explicitly
    rejects exact WFQ. No claim is made about executing a GPU kernel. -/
theorem device_classes_refine (s : SchedulerKind) :
    let run := RustQueueInit.device_scheduler.device_class_count s
    match project s with
    | .fifo => run = ok (.Ok 0#usize)
    | .sp priorities => ∃ n, run = ok (.Ok n) ∧ n.val = priorities.length
    | .drr quanta .. => ∃ n, run = ok (.Ok n) ∧ n.val = quanta.length
    | .wrr weights .. => ∃ n, run = ok (.Ok n) ∧ n.val = weights.length
    | .wfq .. => run = ok (.Err "WFQ requires exact unbounded arithmetic. Run it on Scalar or CPU.")
    | .hostFifo => False := by
  have length (v : Vec U64) : v.len.val = (values v).length := by
    rw [Vec.len_val, values, List.length_map]
  cases s with
  | Fifo => rfl
  | StaticPriority ps => exact ⟨ps.len, rfl, length ps⟩
  | DeficitRoundRobin state => exact ⟨state.quanta_bytes.len, rfl, length _⟩
  | WeightedRoundRobin state => exact ⟨state.weights.len, rfl, length _⟩
  | WeightedFairQueue state =>
    simp only [project, RustQueueInit.device_scheduler.device_class_count,
      RustQueueInit.device_scheduler.WFQ_DEVICE_REFUSAL, core.convert.IntoFrom.into,
      owned_string, bind_ok]

open LeanGuard.Days.MechanismEventLog

def initialRow (s : WfqSchedulerState) (node queue rate line : Nat)
    (monitor : Bool) (paused : List Nat) : WfqLog.Row where
  key := ⟨0, 0, 0, 0⟩
  kind := .initial
  nodeId := node
  queueId := queue
  rateBps := rate
  weights := values s.weights
  pfcMonitor := monitor
  payload := none
  flow := none
  sizeBytes := none
  pfcPriority := none
  virtualStart := none
  finish := none
  before := clock s
  queuedPackets := []
  pausedPriorities := paused
  after := clock s
  srcLine := line

/-- LeanGuard accepts the projected empty-queue row of the Rust constructor.
    The side conditions concern only rate, weights, pause metadata and the
    absence of an earlier initial row for this queue. -/
theorem wfq_check_initial_refines (weights : Vec U64) (s : WfqSchedulerState)
    (run : WfqSchedulerState.new weights = ok s)
    (node queue rate line : Nat) (monitor : Bool) (paused : List Nat)
    (prior : WfqLog.Replay)
    (newQueue : prior.queues.contains (node, queue) = false)
    (nonempty : weights.length > 0) (positive : (values weights).all (· > 0))
    (link : 0 < rate) (order : WfqLog.strictlyIncreasing paused)
    (classes : paused.all (· < 8)) (monitored : monitor || paused.isEmpty) :
    WfqLog.checkInitial prior (initialRow s node queue rate line monitor paused) = .ok {
      queues := prior.queues.insert (node, queue) {
        rateBps := rate, weights := values weights, pfcMonitor := monitor,
        state := Semantics.Wfq.initial weights.length }
      pauses := paused.foldl
        (fun ps i => ps.insert (node, queue, i) .pausedAtStart) prior.pauses } := by
  obtain ⟨actual, init, _, projected, _⟩ := wfq_initial_refines weights
  rw [run] at init
  have same : actual = s := by simpa using init.symm
  rw [same, project] at projected
  obtain ⟨hw, hc, _⟩ := Scheduler.State.wfq.inj projected
  have length : (values weights).length = weights.length := List.length_map _
  simp [WfqLog.checkInitial, WfqLog.checkShape, initialRow, hw, hc, length, nonempty, positive,
    link, order, classes, monitored, newQueue, LeanGuard.Shared.require, Semantics.Wfq.initial,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.map_const']

end QueueInitProof
