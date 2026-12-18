import Proof.Candidates
import Proof.QueueSnapshot.Funs
import Proof.QueueOrder.Iterator
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace QueueSnapshotProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open Aeneas.Std.core.iter.traits.iterator (Iterator IteratorSliceIter)
open RustQueueSnapshot.core.iter.adapters.map.Map.Insts (CoreIterTraitsIteratorIterator)
open RustQueueSnapshot.image RustQueueSnapshot.mechanism_trace RustQueueSnapshot.scalar
open LeanGuard.Days LeanGuard.Days.LinkReplay
open QueueOrderProof (Trace slice_trace)
open private LeanGuard.Days.LinkReplay.candidates LeanGuard.Days.LinkReplay.candidate
  from LeanGuard.Days.LinkReplay
open private LeanGuard.Days.MechanismEventLog.checkRowCandidates
  from LeanGuard.Days.MechanismEventLog

def packet (p : PacketDescriptor) : Semantics.Packet :=
  ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

def candidate (p : SchedulerPacket) : Semantics.Packet :=
  ⟨p.payload.val, p.flow.val, p.size_bytes.val⟩

private def record (p : PacketDescriptor) : SchedulerPacket := ⟨p.id, p.flow, p.size_bytes⟩

private abbrev callback :=
  scheduler_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1PacketDescriptorSchedulerPacket

private theorem mapped {S : Type} {it : Iterator S PacketDescriptor} {s : S}
    {xs : List PacketDescriptor} (trace : Trace it s xs) :
    Trace (CoreIterTraitsIteratorIterator it callback) ⟨s, ()⟩ (xs.map record) := by
  induction trace with
  | @nil s t step =>
    refine .nil (t := ⟨t, ()⟩) ?_
    simp [CoreIterTraitsIteratorIterator.next, step]
  | cons step _ ih =>
    refine .cons ?_ ih
    simp [CoreIterTraitsIteratorIterator.next, step, record,
      scheduler_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1PacketDescriptorSchedulerPacket.call_mut]

private theorem collect_list {S X : Type} {it : Iterator S X} {s : S}
    {xs : List X} (trace : Trace it s xs) (acc : List X) :
    alloc.vec.FromIteratorVec.iterToList it s acc = ok (acc.reverse ++ xs) := by
  induction trace generalizing acc with
  | nil step =>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    simp [step]
  | cons step _ ih =>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    simp [step, ih]

private theorem collect {S X : Type} {it : Iterator S X} {s : S}
    {xs : List X} (trace : Trace it s xs) (fits : xs.length ≤ Usize.max) :
    Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec X) s =
      ok (Vec.from xs fits) := by
  have run := collect_list trace []
  rw [List.reverse_nil, List.nil_append] at run
  simp [Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, run, fits]

/-- The slice-to-vector projection preserves every candidate, in order. -/
theorem scheduler_packets_refines (xs : Slice PacketDescriptor) :
    ∃ out, scheduler_packets xs = ok out ∧ out.val.map candidate = xs.val.map packet := by
  have trace := mapped (slice_trace xs)
  have fits : (xs.val.map record).length ≤ Usize.max := by
    rw [List.length_map]
    exact xs.property
  refine ⟨Vec.from (xs.val.map record) fits, ?_, ?_⟩
  · simp only [scheduler_packets, core.slice.Slice.iter, bind_ok,
      RustQueueSnapshot.core.iter.traits.iterator.Iterator.map.default]
    exact collect trace fits
  · rw [Vec.from_val, List.map_map]
    rfl

def Corresponds (packets : Packets) (d : PacketDescriptor) (pos : Position) : Prop :=
  ∃ p : LeanGuard.Shared.Witness.Packet, lookup packets pos.1 "candidate" = .ok p ∧
    p.payload = d.id.val ∧ p.flow = d.flow.val ∧ p.bytes = d.size_bytes.val

theorem replay_candidates_refines (xs : Slice PacketDescriptor)
    (packets : Packets) (positions : List Position)
    (related : List.Forall₂ (Corresponds packets) xs.val positions) :
    ∃ out, scheduler_packets xs = ok out ∧
      LeanGuard.Days.LinkReplay.candidates packets positions = .ok (out.val.map candidate) := by
  obtain ⟨out, run, vals⟩ := scheduler_packets_refines xs
  refine ⟨out, run, ?_⟩
  rw [vals, LeanGuard.Days.LinkReplay.candidates]
  generalize xs.val = descriptors at related ⊢
  induction related with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨p, found, id, flow, bytes⟩ := h
    rw [List.mapM_cons, ih]
    simp [found, LeanGuard.Days.LinkReplay.candidate, packet,
      id, flow, bytes, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Exact acceptance of the shared DRR/WRR candidate checker, including
    duplicate, retired and zero-byte descriptors. The checker records the
    selection and leaves the service decision to the separate scheduler. -/
theorem candidate_check_refines (xs : Slice PacketDescriptor) (out : Vec SchedulerPacket)
    (run : scheduler_packets xs = ok out) (retired : Std.HashSet (Nat × Nat))
    (line node selected : Nat) :
    LeanGuard.Days.MechanismEventLog.checkRowCandidates retired line node
      (out.val.map candidate) selected = .ok (retired.insert (node, selected)) ↔
      (xs.val.map (fun x => x.id.val)).Nodup ∧
      ∀ p ∈ xs.val, 0 < p.size_bytes.val ∧ (node, p.id.val) ∉ retired := by
  obtain ⟨actual, generate, vals⟩ := scheduler_packets_refines xs
  rw [run] at generate
  have eq : out = actual := by simpa using generate
  rw [eq, vals, Protocols.Candidates.check_iff]
  have upper (d : PacketDescriptor) : d.size_bytes.val < 18446744073709551616 := by
    have := U64.le_max d.size_bytes
    omega
  simp [packet, Function.comp_def, upper]

end QueueSnapshotProof
