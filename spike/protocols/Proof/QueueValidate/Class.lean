import Proof.QueueValidate.Lookup
import LeanGuard.Days.Scheduler

namespace QueueValidateProof

open Aeneas Aeneas.Std Result
open RustQueueValidate.image RustQueueValidate.validate
open LeanGuard.Days

def packet (p : PacketDescriptor) : Semantics.Packet := ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

def priorities (values : Slice U64) : List Nat := values.val.map (·.val)

def priority (values : Slice U64) (p : PacketDescriptor) : Nat :=
  (priorities values).getD (Semantics.packetClass (packet p) (priorities values).length) 0

private theorem widen (count : Usize) : (UScalar.cast .U64 count).val = count.val := by
  have bound : count.val < 2 ^ System.Platform.numBits := BitVec.isLt count.bv
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega

theorem classifiers_agree (im : SimulationImage) (id : U64) (p : PacketDescriptor) (count : Usize)
    (sorted : Ordered im.initial_packets.val) (found : lookup im.initial_packets.val id = some p)
    (nonzero : count.val ≠ 0) :
    scheduler_class im id count = RustQueueValidate.scalar.scheduler_class p.flow count := by
  simp only [scheduler_class, packet_refines im id sorted, found, RustQueueValidate.scalar.scheduler_class,
    RustQueueValidate.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    RustQueueValidate.core.result.Result.ok, lift, bind_ok,
    RustQueueValidate.core.option.Option.Insts.CoreOpsTry_traitTry.branch, UScalar.eq_equiv,
    widen, show (0#u64).val = 0 from rfl, nonzero, _root_.ite_false]

theorem runtime_class (p : PacketDescriptor) (count : Usize) :
    if count.val = 0 then RustQueueValidate.scalar.scheduler_class p.flow count = ok none else
    ∃ k, RustQueueValidate.scalar.scheduler_class p.flow count = ok (some k) ∧
      k.val < count.val ∧ k.val = Semantics.packetClass (packet p) count.val := by
  simp only [RustQueueValidate.scalar.scheduler_class,
    RustQueueValidate.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    RustQueueValidate.core.result.Result.ok, lift, bind_ok,
    RustQueueValidate.core.option.Option.Insts.CoreOpsTry_traitTry.branch, UScalar.eq_equiv,
    widen, show (0#u64).val = 0 from rfl]
  split
  · rfl
  · rename_i nonzero
    have nz : (UScalar.cast .U64 count).val ≠ 0 := by rwa [widen]
    obtain ⟨k, run, eq⟩ := Protocols.success (U64.rem_spec p.flow nz)
    rw [widen] at eq
    have small : k.val < count.val := eq ▸ Nat.mod_lt p.flow.val (Nat.pos_of_ne_zero nonzero)
    have range : count.val < 2 ^ System.Platform.numBits := BitVec.isLt count.bv
    have same : (UScalar.cast .Usize k).val = k.val := by
      rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    refine ⟨UScalar.cast .Usize k, ?_, by omega, same.trans eq⟩
    simp only [run, bind_ok, RustQueueValidate.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      lift]

/-- The SP and WFQ validators reject empty class tables before calling
    this helper. A missing packet exits before the remainder operation. -/
theorem scheduler_class_refines (im : SimulationImage) (id : U64) (count : Usize)
    (sorted : Ordered im.initial_packets.val) :
    let run := scheduler_class im id count
    match lookup im.initial_packets.val id with
    | none => run = ok none
    | some p =>
      if count.val = 0 then run = fail .divisionByZero else
      ∃ k, run = ok (some k) ∧ k.val < count.val ∧
        k.val = Semantics.packetClass (packet p) count.val := by
  dsimp only
  cases found : lookup im.initial_packets.val id with
  | none =>
    simp [scheduler_class, packet_refines im id sorted, found,
      RustQueueValidate.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      RustQueueValidate.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      RustQueueValidate.core.intrinsics.assume, massert,
      show read_discriminant (none : Option Never) = 0#isize from rfl]
  | some p =>
    by_cases zero : count.val = 0
    · simp [scheduler_class, packet_refines im id sorted, found,
        RustQueueValidate.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        RustQueueValidate.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
        lift, RustQueueValidate.core.result.Result.ok, HMod.hMod, UScalar.rem, zero]
    · rw [classifiers_agree im id p count sorted found zero]
      simpa [zero] using runtime_class p count

theorem scheduler_class_value_refines (im : SimulationImage) (id : U64) (values : Slice U64)
    (sorted : Ordered im.initial_packets.val) :
    let run := scheduler_class_value im id values
    match lookup im.initial_packets.val id with
    | none => run = ok none
    | some p =>
      if values.length = 0 then run = fail .divisionByZero else
      ∃ v, run = ok (some v) ∧ v.val = priority values p := by
  have cls := scheduler_class_refines im id values.len sorted
  simp only [Slice.len_val] at cls
  dsimp only [scheduler_class_value]
  cases result : lookup im.initial_packets.val id with
  | none =>
    rw [result] at cls
    simp [cls, core.option.Option.map]
  | some p =>
    rw [result] at cls
    by_cases empty : values.length = 0
    · simp only [empty, _root_.ite_true] at cls ⊢
      simp [cls]
    · simp only [empty, _root_.ite_false] at cls ⊢
      obtain ⟨k, run, small, eq⟩ := cls
      obtain ⟨v, found, hv⟩ := Protocols.success (Slice.index_usize_spec values k small)
      refine ⟨v, ?_, ?_⟩
      · simp [run, core.option.Option.map,
          scheduler_class_value.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once, found]
      · simp only [priority, priorities, List.length_map, ← eq, List.getD,
          List.getElem?_map, List.getElem?_eq_getElem small, hv, Option.map_some, Option.getD_some]

theorem priority_of_member (im : SimulationImage) (p : PacketDescriptor) (values : Slice U64)
    (sorted : Ordered im.initial_packets.val) (mem : p ∈ im.initial_packets.val)
    (nonempty : values.length ≠ 0) :
    ∃ v, scheduler_class_value im p.id values = ok (some v) ∧ v.val = priority values p := by
  have h := scheduler_class_value_refines im p.id values sorted
  rw [lookup_mem _ p sorted mem] at h
  simpa [nonempty] using h

end QueueValidateProof
