import Proof.Sp.Certificate
import Proof.Sp.Projection
import Proof.Time.Key

/-! Initial observations and live records carry the very packet, class
and priority derived by the scan. An empty configuration fails even at
an initial row. The physical class is supplied by the writer, separately
from the kind-free record. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace
open LeanGuard.Days.Sp.Semantics (Kind QueuedPacket)

def transition : SpTransitionKind → Kind
  | .Enqueue => .enqueue
  | .Schedule => .schedule
  | .Depart => .depart

def fields (packet : SchedulerPacket) (classId priority : U64) (physical : Nat) :
    QueuedPacket :=
  ⟨(packet.flow.val, packet.payload.val), classId.val, priority.val,
    packet.size_bytes.val, physical⟩

def observe (r : SpTransitionRecord) (id : U128) (physical : Nat) (rate : Option Nat) :=
  SpSpec.event (EventProof.key r.key) (transition r.kind) id.val r.class_count.val
    (fields r.packet r.class_id r.priority physical) (r.departure_time_ns.map UScalar.val) rate

variable {t : Slice U64}

/-- The single projection called for initial waiters, initial service
and each of the three live transition kinds. -/
theorem packet_refines (node : NodeId) (p : PacketDescriptor) (valid : t.val ≠ []) :
    ∃ q c v, sp_packet node t p = ok (.Ok (q, c, v)) ∧
      q = ⟨p.id, p.flow, p.size_bytes⟩ ∧ c.val < (table t).length ∧
      ∀ physical, fields q c v physical = SpSpec.row (table t) (packet p) physical := by
  obtain ⟨k, v, call, get, eq, bound, priority⟩ := classify valid p.flow
  refine ⟨⟨p.id, p.flow, p.size_bytes⟩, UScalar.cast .U64 k, v, ?_, rfl,
    by rwa [widen], fun physical => ?_⟩
  · simp only [sp_packet, call, core.option.Option.ok_or, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, scheduler_packet, lift, get]
  · simp [fields, SpSpec.row, packet, LeanGuard.Days.Semantics.packetClass, eq, priority]

theorem record_refines (kind : SpTransitionKind) (key : EventKey)
    (node : NodeId) (slot : Usize) (p : PacketDescriptor)
    (departure : Option U64) (valid : t.val ≠ []) :
    ∃ r id, sp_record kind key node slot t p departure = ok (.Ok (.Sp r)) ∧
      r.node = node ∧ r.queue_id.val = slot.val ∧ r.key = key ∧ r.kind = kind ∧
      r.class_count.val = (table t).length ∧ r.departure_time_ns = departure ∧
      sp_scheduler_id r.node r.queue_id = ok id ∧
      ∀ physical rate, observe r id physical rate =
        SpSpec.event (EventProof.key key) (transition kind) (SpSpec.schedulerId node.val slot.val)
          (table t).length (SpSpec.row (table t) (packet p) physical)
          (departure.map UScalar.val) rate := by
  obtain ⟨q, c, v, run, _, _, row⟩ := packet_refines node p valid
  obtain ⟨id, get, value⟩ := scheduler_id_refines node (UScalar.cast .U64 slot)
  have length : (UScalar.cast .U64 t.len).val = (table t).length := by simp [table]
  refine ⟨⟨key, node, UScalar.cast .U64 slot, kind, UScalar.cast .U64 t.len,
    q, c, v, departure⟩, id, ?_, rfl, widen _, rfl, rfl, length, rfl, get, ?_⟩
  · simp only [sp_record, run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift,
      core.result.Result.unwrap_or]
    rfl
  · intro physical rate
    simp only [observe, row, length, value, widen]

theorem empty_record (kind : SpTransitionKind) (key : EventKey)
    (node : NodeId) (slot : Usize) (p : PacketDescriptor) (departure : Option U64)
    (empty : t.val = []) :
    sp_packet node t p = ok (.Err (.InvalidSchedulerState node)) ∧
      sp_record kind key node slot t p departure = ok (.Err (.InvalidSchedulerState node)) := by
  have bad : sp_packet node t p = ok (.Err (.InvalidSchedulerState node)) := by
    simp only [sp_packet, empty_class empty, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  refine ⟨bad, ?_⟩
  simp only [sp_record, bad, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

end SpProof
