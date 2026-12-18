import Proof.Words
import Proof.Scheduler.Funs
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace SchedulerProof

open Aeneas Aeneas.Std Result RustScheduler.scalar RustScheduler.model RustScheduler.image
open LeanGuard.Days LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog

/-- Only the scheduler variant is observed by the head-service optimization. -/
def SameKind : SchedulerKind → Scheduler.State → Prop
  | .Fifo, .fifo | .StaticPriority _, .sp _ | .WeightedFairQueue _, .wfq .. |
    .DeficitRoundRobin _, .drr .. | .WeightedRoundRobin _, .wrr .. => True
  | _, _ => False

def servesHead : Scheduler.State → Bool
  | .drr .. | .wrr .. => false
  | _ => true

def packet (p : PacketDescriptor) : Semantics.Packet :=
  ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

def certificatePacket (p : RustScheduler.mechanism_trace.SchedulerPacket) : Semantics.Packet :=
  ⟨p.payload.val, p.flow.val, p.size_bytes.val⟩

theorem widen_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have bound : x.val < 2 ^ System.Platform.numBits := BitVec.isLt x.bv
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega

theorem scheduler_packet_refines (p : PacketDescriptor) :
    ∃ s, scheduler_packet p = ok s ∧ certificatePacket s = packet p := by
  exact ⟨_, rfl, rfl⟩

theorem scheduler_class_refines (flow : U64) (count : Usize) (id bytes : Nat) :
    if count.val = 0 then scheduler_class flow count = ok none
    else ∃ k, scheduler_class flow count = ok (some k) ∧ k.val < count.val ∧
      k.val = Semantics.packetClass ⟨id, flow.val, bytes⟩ count.val := by
  simp only [scheduler_class,
    RustScheduler.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    RustScheduler.core.result.Result.ok, lift, bind_ok,
    RustScheduler.core.option.Option.Insts.CoreOpsTry_traitTry.branch, UScalar.eq_equiv,
    widen_val, show (0#u64).val = 0 from rfl]
  split
  · rfl
  · rename_i nz
    have nw : (UScalar.cast .U64 count).val ≠ 0 := by rwa [widen_val]
    obtain ⟨k, h, hv⟩ := Protocols.success (U64.rem_spec flow nw)
    rw [widen_val] at hv
    have small : k.val < count.val := hv ▸ Nat.mod_lt flow.val (Nat.pos_of_ne_zero nz)
    have bound : count.val < 2 ^ System.Platform.numBits := BitVec.isLt count.bv
    have val : (UScalar.cast .Usize k).val = k.val := by
      rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    refine ⟨UScalar.cast .Usize k, ?_, by omega, val.trans hv⟩
    simp only [h, bind_ok, RustScheduler.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      lift]

theorem scheduler_serves_head_refines (s : SchedulerKind) (model : Scheduler.State)
    (same : SameKind s model) :
    scheduler_serves_head s = ok (servesHead model) := by
  cases s <;> cases model <;> first | rfl | contradiction

theorem queue_serves_head_refines (q : SwitchQueueState) (model : Scheduler.State)
    (same : SameKind q.scheduler model) :
    queue_serves_head q = ok (q.pfc.isNone && servesHead model) := by
  simp only [queue_serves_head, core.option.Option.is_none,
    scheduler_serves_head_refines q.scheduler model same]
  cases q.pfc <;> rfl

open private LeanGuard.Days.LinkReplay.select LeanGuard.Days.LinkReplay.eligible
  from LeanGuard.Days.LinkReplay

/-- In all three head disciplines the replay takes the first eligible packet,
    preserving the order of the others, even when the physical head is paused. -/
theorem head_selection_refines (s : SchedulerKind) (net : Network) (packets : Packets)
    (ps : Pauses) (id line : Nat) (q : Queue) (same : SameKind s q.scheduler)
    (head : scheduler_serves_head s = ok true) :
    LeanGuard.Days.LinkReplay.select net packets ps id line q = (do
      let pos ← q.waiting.findM? (LeanGuard.Days.LinkReplay.eligible net packets ps id)
      let waiting := pos.elim q.waiting q.waiting.erase
      pure ({q with ready := false, busy := pos, waiting}, pos)) := by
  rw [scheduler_serves_head_refines s q.scheduler same] at head
  cases hs : q.scheduler <;> simp [hs, servesHead] at head <;>
    simp only [LeanGuard.Days.LinkReplay.select, hs]

end SchedulerProof
