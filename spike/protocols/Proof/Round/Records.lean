import Proof.Round.WrrResult

namespace RoundProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.MechanismEventLog
open RustRound.model RustRound.event RustRound.mechanism_trace RustRound.image

def key (k : EventKey) : DaysExecutor.EventKey :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

def raw (x : PacketDescriptor) : SchedulerPacket := ⟨x.id, x.flow, x.size_bytes⟩

def candidate (x : SchedulerPacket) : Packet := ⟨x.payload.val, x.flow.val, x.size_bytes.val⟩

abbrev encode :=
  RustRound.scalar.scheduler_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1PacketDescriptorSchedulerPacket.call_mut

theorem encode_refines (x : PacketDescriptor) :
    RustRound.scalar.scheduler_packet x = ok (raw x) ∧ encode () x = ok (raw x, ()) ∧
      candidate (raw x) = packet x := ⟨rfl, rfl, rfl⟩

def snapshot (xs : Slice PacketDescriptor) : Vec SchedulerPacket :=
  Vec.from (xs.val.map raw) (by rw [List.length_map]; exact xs.property)

theorem snapshot_refines (xs : Slice PacketDescriptor) :
    xs.val.mapM RustRound.scalar.scheduler_packet = ok (snapshot xs).val ∧
      (snapshot xs).val.map candidate = xs.val.map packet := by
  have project (ps : List PacketDescriptor) :
      ps.mapM RustRound.scalar.scheduler_packet = ok (ps.map raw) := by
    induction ps with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons, (encode_refines x).1, ih]
      simp only [bind_tc_ok, List.map_cons]
      rfl
  rw [snapshot, Vec.from_val, List.map_map]
  exact ⟨project xs.val, rfl⟩

def classes (xs : Vec U64) : U64 := UScalar.cast .U64 xs.len

theorem classes_refines (xs : Vec U64) :
    RustRound.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from xs.len =
        ok (.Ok (classes xs)) ∧ (classes xs).val = (values xs).length := by
  constructor
  · simp only [RustRound.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
      lift, bind_ok, classes]
  · rw [classes, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
      Nat.mod_eq_of_lt (class_count_bound xs.len), length_eq]

/-- The four inline record constructors at scalar.rs:6425–6465,7679–7719
    have the following projections. The Rust record and state types are
    extracted. Their field assignments here are hand-composed. -/
def drrRecord (k : EventKey) (node queue : U64) (initial final : DrrSchedulerState)
    (scans : U128) (xs : Slice PacketDescriptor) (selected : U64) : DrrTransitionRecord :=
  ⟨k, node, queue, classes initial.quanta_bytes, initial.quanta_bytes, initial.deficits_bytes,
    initial.current_class, scans, snapshot xs, selected, final.deficits_bytes, final.current_class⟩

def wrrRecord (k : EventKey) (node queue : U64) (initial final : WrrSchedulerState)
    (xs : Slice PacketDescriptor) (selected : U64) : WrrTransitionRecord :=
  ⟨k, node, queue, classes initial.weights, initial.weights, initial.packets_sent_in_round,
    initial.current_class, snapshot xs, selected, final.packets_sent_in_round, final.current_class⟩

def drrRow (line : Nat) (r : DrrTransitionRecord) : DrrLog.Row :=
  ⟨key r.key, r.node.val, r.queue_id.val, r.class_count.val, values r.quanta_bytes,
   values r.before_deficits_bytes, r.before_current_class.val, r.scan_steps.val,
   r.eligible_packets.val.map candidate, r.selected_payload.val, values r.after_deficits_bytes,
   r.after_current_class.val, line⟩

def wrrRow (line : Nat) (r : WrrTransitionRecord) : WrrLog.Row :=
  ⟨key r.key, r.node.val, r.queue_id.val, r.class_count.val, values r.weights,
   values r.before_packets_sent, r.before_current_class.val,
   r.eligible_packets.val.map candidate, r.selected_payload.val, values r.after_packets_sent,
   r.after_current_class.val, line⟩

theorem word_entries (xs : Vec U64) : ∀ x ∈ values xs, x < 2^64 := by
  intro x mem
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp mem
  exact BitVec.isLt w.bv

theorem require_ok (line : Nat) (b : Bool) (msg : String) :
    LeanGuard.Shared.require line b msg = .ok () ↔ b = true := by
  cases b <;> simp [LeanGuard.Shared.require, Pure.pure, Except.pure, throw]

theorem require_then {α : Type} (line : Nat) (b : Bool) (msg : String)
    (f : Unit → Except String α) (y : α) :
    (LeanGuard.Shared.require line b msg >>= f) = .ok y ↔ b = true ∧ f () = .ok y := by
  cases b <;>
    simp [LeanGuard.Shared.require, Bind.bind, Except.bind, Pure.pure, Except.pure, throw]

theorem bind_success {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

theorem bind_failure {α β : Type} (err : String) (f : α → Except String β) :
    (Except.error err >>= f) = Except.error err := rfl

end RoundProof
