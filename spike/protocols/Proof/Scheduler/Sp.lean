import Proof.Scheduler.Class
import LeanGuard.Days.Sp.Semantics

namespace SchedulerProof

open Aeneas Aeneas.Std Result RustScheduler.scalar RustScheduler.image RustScheduler.mechanism_trace
open LeanGuard.Days.Sp.Semantics

/-- The Rust pre-CSV record carries node and queue separately. The checker
    receives a scheduler identifier plus PFC and rate metadata. None of these
    three external fields affects its class check. -/
def spEvent (r : SpTransitionRecord) (scheduler pfc : Nat) (rate : Option Nat) : Event where
  key := ⟨r.key.time_ns.val, r.key.phase.val, r.key.origin_node.val, r.key.origin_seq.val⟩
  kind := match r.kind with
    | .Enqueue => .enqueue
    | .Schedule => .schedule
    | .Depart => .depart
  schedulerId := scheduler
  classCount := r.class_count.val
  packetId := r.packet.payload.val
  flowId := r.packet.flow.val
  classId := r.class_id.val
  priority := r.priority.val
  sizeBytes := r.packet.size_bytes.val
  departureTimeNs := r.departure_time_ns.map (·.val)
  pfcPriority := pfc
  rate := rate

/-- Full result of certificate construction, including an empty class table. -/
theorem sp_record_refines (kind : SpTransitionKind) (key : RustScheduler.event.EventKey)
    (node : U64) (slot : Usize) (priorities : Slice U64) (p : PacketDescriptor)
    (departure : Option U64) :
    let run := sp_record kind key node slot priorities p departure
    if priorities.length = 0 then run = ok (.Err (.InvalidSchedulerState node))
    else ∃ r : SpTransitionRecord, run = ok (.Ok (.Sp r)) ∧
      r.key = key ∧ r.node = node ∧ r.queue_id.val = slot.val ∧ r.kind = kind ∧
      r.class_count.val = priorities.length ∧ certificatePacket r.packet = packet p ∧
      r.class_id.val = LeanGuard.Days.Semantics.packetClass (packet p) priorities.length ∧
      priorities.val[r.class_id.val]? = some r.priority ∧ r.departure_time_ns = departure := by
  have hc := scheduler_class_refines p.flow (Slice.len priorities) p.id.val p.size_bytes.val
  simp only [Slice.len_val] at hc
  dsimp only
  unfold sp_record
  by_cases empty : priorities.length = 0
  · rw [ite_eq_left empty] at hc ⊢
    simp only [hc, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
  rw [ite_eq_right empty] at hc ⊢
  obtain ⟨k, hk, small, val⟩ := hc
  obtain ⟨priority, hi, hpriority⟩ := Protocols.success (Slice.index_usize_spec priorities k small)
  simp only [hk, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    RustScheduler.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift,
    core.result.Result.unwrap_or, scheduler_packet, hi]
  refine ⟨_, rfl, rfl, rfl, widen_val _, rfl, (widen_val _).trans (Slice.len_val priorities), rfl,
    (widen_val _).trans val, ?_, rfl⟩
  simp only [widen_val, List.getElem?_eq_getElem small, hpriority]

/-- A generated SP record passes the real checker exactly when its class
    count and priority are compatible with the previously observed state. -/
theorem sp_class_config_refines (kind : SpTransitionKind) (key : RustScheduler.event.EventKey)
    (node : U64) (slot : Usize) (priorities : Slice U64) (p : PacketDescriptor)
    (departure : Option U64) (r : SpTransitionRecord)
    (run : sp_record kind key node slot priorities p departure = ok (.Ok (.Sp r)))
    (scheduler pfc : Nat) (rate : Option Nat) (line : Nat) (st : SchedulerState) :
    (∃ next, ensureClassConfig line st (spEvent r scheduler pfc rate) = .ok next) ↔
    (st.classCount = 0 ∨ st.classCount = priorities.length) ∧
      ∀ prior, st.priorities.get? r.class_id.val = some prior → prior = r.priority.val := by
  have h := sp_record_refines kind key node slot priorities p departure
  simp only [run] at h
  split at h
  · simp at h
  rename_i nonempty
  obtain ⟨r', eq, _, _, _, _, count, desc, val, _⟩ := h
  simp at eq
  subst r'
  have flow : r.packet.flow.val = p.flow.val := congrArg LeanGuard.Days.Semantics.Packet.flow desc
  have pos : priorities.length > 0 := Nat.pos_of_ne_zero nonempty
  have lt := Nat.mod_lt p.flow.val pos
  change r.class_id.val = p.flow.val % priorities.length at val
  simp only [ensureClassConfig, spEvent, LeanGuard.Shared.require, count, flow, pos, lt, decide_eq_true_eq, val,
    decide_true, ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hc : st.classCount = 0 ∨ st.classCount = priorities.length
  · cases h : st.priorities.get? (p.flow.val % priorities.length) <;>
      rcases hc with hc | hc <;> simp only [hc, pos.ne', ite_true, ite_false] <;>
      simp <;> split_ifs <;> simp_all
  · simp [not_or.mp hc, throw]

end SchedulerProof
