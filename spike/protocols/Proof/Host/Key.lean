import Proof.Host.Funs
import LeanGuard.Days.LinkReplay
import Batteries.Tactic.OpenPrivate

namespace HostProof

open Aeneas Aeneas.Std Result RustHost.image RustHost.scalar
open LeanGuard.Days.LinkReplay
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.isControl from LeanGuard.Days.LinkReplay

abbrev Stamp := U8 × U64 × U64 × U64
abbrev queuedKey := TransitionState.enqueue_source_packet.closure_1.Insts.CoreOpsFunctionFnTupleShared1ResidentPacketTupleU8U64FlowIdPayloadId.call ()

def packetName : PacketKind → String
  | .Data => "data"
  | .Feedback => "feedback"
  | .TcpData _ => "tcp_data"
  | .TcpAck _ => "tcp_ack"
  | .Pfc _ => "pfc"
  | .DcqcnCnp _ => "dcqcn_cnp"
  | .RoceData _ => "roce_data"
  | .RoceAck _ => "roce_ack"
  | .RoceNack _ => "roce_nack"
  | .RocePacingTimer => "roce_pacing_timer"
  | .StageNotify => "stage_notify"
  | .CreditReturn _ => "credit_return"

/-- Only the fields read by the ordering rule. -/
def Matches (d : PacketDescriptor) (p : Packet) : Prop :=
  p.kind = packetName d.kind ∧ p.flow = d.flow.val ∧ p.payload = d.id.val

theorem control_refines (d : PacketDescriptor) (p : Packet) (same : Matches d p) :
    (∃ h, RustHost.aqm_trace.packet_kind d.kind = ok (toStr p.kind h)) ∧
    d.kind.is_roce_control = ok (LeanGuard.Days.LinkReplay.isControl p) := by
  constructor
  · have aux (k : PacketKind) : ∃ h, RustHost.aqm_trace.packet_kind k =
        ok (toStr (packetName k) h) := by
      cases k <;> exact ⟨by simp only [packetName, U32.max_eq]; decide +kernel, rfl⟩
    rw [same.1]
    exact aux d.kind
  · simp only [LeanGuard.Days.LinkReplay.isControl, same.1]
    cases d.kind <;> rfl

/-- The actual closure at scalar.rs:7887, including restored residents. -/
theorem queued_key_refines (x : ResidentPacket) :
    queuedKey x = ok (if x.source_time_ns.isSome then 1#u8 else 0#u8,
      x.source_time_ns.getD 0#u64, x.descriptor.flow, x.descriptor.id) := by
  simp only [queuedKey,
    TransitionState.enqueue_source_packet.closure_1.Insts.CoreOpsFunctionFnTupleShared1ResidentPacketTupleU8U64FlowIdPayloadId.call,
    core.option.Option.is_some, lift, bind_ok, core.convert.num.FromU8Bool.from]
  cases x.source_time_ns <;> rfl

/-- Lexicographic comparison against the arriving key (1, now, flow, id).
    The comparison and the two branches below are Lean compositions.
    The key and both rank reads in the composition are extracted. -/
def stampLE (k : Stamp) (d : PacketDescriptor) (now : U64) : Bool :=
  decide (k.1.val < 1 ∨ (k.1.val = 1 ∧
    (k.2.1.val < now.val ∨ (k.2.1.val = now.val ∧
      (k.2.2.1.val < d.flow.val ∨ (k.2.2.1.val = d.flow.val ∧ k.2.2.2.val ≤ d.id.val))))))

def precedes (d : PacketDescriptor) (now : U64) (x : ResidentPacket) : Result Bool := do
  let control ← d.kind.is_roce_control
  let old ← x.descriptor.kind.is_roce_control
  let k ← queuedKey x
  let test := stampLE k d now
  ok (if control then old && test else old || test)

abbrev Times := _root_.Std.HashMap Nat Nat

def replayKey (t : Times) (p : Packet) : DaysExecutor.EventKey :=
  ⟨if LeanGuard.Days.LinkReplay.isControl p then 0 else 1, t.getD p.payload 0, p.flow, p.payload⟩

def before (t : Times) (p q : Packet) : Bool :=
  !(compare (replayKey t p) (replayKey t q) == .lt)

/-- The presence bit only matters in a same-rank tie at zero. -/
def Aligned (now : U64) (p q : Packet) (x : ResidentPacket) : Prop :=
  x.source_time_ns = none → now.val = 0 →
  LeanGuard.Days.LinkReplay.isControl q = LeanGuard.Days.LinkReplay.isControl p →
    q.flow < p.flow ∨ (q.flow = p.flow ∧ q.payload ≤ p.payload)

theorem before_iff (t : Times) (p q : Packet) :
    before t p q = true ↔ (replayKey t q).lexLE (replayKey t p) := by
  unfold before
  generalize replayKey t p = a
  generalize replayKey t q = b
  change (!((compare a.timeNs b.timeNs).then ((compare a.phase b.phase).then
    ((compare a.originNode b.originNode).then ((compare a.originSeq b.originSeq).then .eq))) == .lt)) =
      true ↔ _
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Ordering.then_eq_lt,
    Nat.compare_eq_lt, Nat.compare_eq_eq, DaysExecutor.EventKey.lexLE]
  simp only [reduceCtorEq, and_false, or_false]
  omega

theorem precedes_refines_iff (d : PacketDescriptor) (now : U64) (x : ResidentPacket)
    (t : Times) (p q : Packet) (fresh : Matches d p) (queued : Matches x.descriptor q)
    (arrived : t.getD p.payload 0 = now.val)
    (stamp : t.getD q.payload 0 = (x.source_time_ns.getD 0#u64).val) :
    precedes d now x = ok (before t p q) ↔ Aligned now p q x := by
  simp only [precedes, (control_refines d p fresh).2, (control_refines _ q queued).2,
    queued_key_refines, bind_ok, Result.ok.injEq]
  rw [Bool.eq_iff_iff, before_iff]
  simp only [Aligned,
    replayKey, DaysExecutor.EventKey.lexLE, arrived, stamp, stampLE, ← fresh.2.1, ← fresh.2.2,
    ← queued.2.1, ← queued.2.2]
  cases LeanGuard.Days.LinkReplay.isControl p <;>
    cases LeanGuard.Days.LinkReplay.isControl q <;> cases x.source_time_ns <;>
    simp [show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl,
      show (0#u64).val = 0 from rfl] <;> omega

end HostProof
