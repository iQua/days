import Proof.QueueValidate.Heads
import LeanGuard.Days.Sp.Semantics

namespace QueueValidateProof

open Aeneas Aeneas.Std Result
open RustQueueValidate.image
open LeanGuard.Days

/-- Compose the actual runtime classifier and a checked index, as in
    scalar.rs:7146–7154. This does not assume the Rust insertion loop
    or prove the lookup through TransitionState. -/
def Reads (values : Slice U64) (p : PacketDescriptor) (v : U64) : Prop :=
  ∃ k, RustQueueValidate.scalar.scheduler_class p.flow values.len = ok (some k) ∧
    values.index_usize k = ok v

private theorem read (values : Slice U64) (p : PacketDescriptor) (nonempty : values.length ≠ 0) :
    ∃ v, Reads values p v ∧ v.val = priority values p := by
  have h := runtime_class p values.len
  simp only [Slice.len_val, nonempty, _root_.ite_false] at h
  obtain ⟨k, run, small, eq⟩ := h
  obtain ⟨v, found, hv⟩ := Protocols.success (Slice.index_usize_spec values k small)
  refine ⟨v, ⟨k, run, found⟩, ?_⟩
  simp only [priority, priorities, List.length_map, ← eq, List.getD, List.getElem?_map,
    List.getElem?_eq_getElem small, hv, Option.map_some, Option.getD_some]

/-- When the descriptor comes from the validated packet inventory, this
    priority is the value used in the validator's descending-order check. -/
theorem read_matches_validator (im : SimulationImage) (p : PacketDescriptor) (values : Slice U64)
    (sorted : Ordered im.initial_packets.val) (mem : p ∈ im.initial_packets.val)
    (nonempty : values.length ≠ 0) (v : U64) :
    Reads values p v ↔
      RustQueueValidate.validate.scheduler_class_value im p.id values = ok (some v) := by
  obtain ⟨w, ⟨k, cls, entry⟩, val⟩ := read values p nonempty
  obtain ⟨u, found, hv⟩ := priority_of_member im p values sorted mem nonempty
  have eq := (UScalar.eq_equiv w u).mpr (val.trans hv.symm)
  subst u
  rw [found, Reads]
  constructor
  · rintro ⟨j, hj, hp⟩
    rw [cls] at hj
    simp at hj
    subst j
    rw [entry] at hp
    simpa using hp
  · intro h
    simp at h
    subst v
    exact ⟨k, cls, entry⟩

private theorem read_list (values : Slice U64) (waiting : List PacketDescriptor)
    (nonempty : values.length ≠ 0) :
    ∃ vs, List.Forall₂ (Reads values) waiting vs ∧ vs.map (·.val) = waiting.map (priority values) := by
  induction waiting with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons p tail ih =>
    obtain ⟨vs, reads, vals⟩ := ih
    obtain ⟨v, h, eq⟩ := read values p nonempty
    exact ⟨v :: vs, .cons h reads, by simp only [List.map_cons, vals, eq]⟩

/-- For all incoming packets and waiting lists the generated class reads
    place the packet after the prefix of greater and equal priorities.
    Lean's findIdx supplies the scan here. -/
theorem sp_enqueue_refines (line rate time : Nat) (values : Slice U64)
    (incoming : PacketDescriptor) (waiting : List PacketDescriptor)
    (nonempty : values.length ≠ 0) :
    ∃ v vs, Reads values incoming v ∧ List.Forall₂ (Reads values) waiting vs ∧
      (Scheduler.State.sp (priorities values)).enqueue line rate time
        (packet incoming) (waiting.map packet) =
      .ok (.sp (priorities values), vs.findIdx (fun w => w.val < v.val)) := by
  obtain ⟨v, incomingRead, incomingVal⟩ := read values incoming nonempty
  obtain ⟨vs, reads, vals⟩ := read_list values waiting nonempty
  refine ⟨v, vs, incomingRead, reads, ?_⟩
  have index := congrArg (fun ns : List Nat => ns.findIdx (fun n => n < v.val)) vals
  simp only [List.findIdx_map, Function.comp_def, incomingVal] at index
  simp only [Scheduler.State.enqueue, List.findIdx_map, Function.comp_def, incomingVal]
  rw [index]
  rfl

def queued (values : Slice U64) (pfc : PacketDescriptor → Nat) (p : PacketDescriptor) :
    Sp.Semantics.QueuedPacket where
  key := Sp.Semantics.packetKey p.flow.val p.id.val
  classId := Semantics.packetClass (packet p) values.length
  priority := priority values p
  sizeBytes := p.size_bytes.val
  pfcPriority := pfc p

private theorem validation_values (im : SimulationImage) (values : Slice U64)
    (sorted : Ordered im.initial_packets.val) (nonempty : values.length ≠ 0)
    (ps : List PacketDescriptor) (vs : List U64) (present : ∀ p ∈ ps, p ∈ im.initial_packets.val)
    (reads : List.Forall₂ (fun p w =>
      RustQueueValidate.validate.scheduler_class_value im p.id values = ok (some w)) ps vs) :
    ps.map (priority values) = vs.map (·.val) := by
  induction reads with
  | nil => rfl
  | @cons p v ps vs run _ ih =>
    obtain ⟨u, found, val⟩ := priority_of_member im p values sorted (present p (by simp)) nonempty
    rw [run] at found
    simp at found
    subst v
    simp only [List.map_cons, val, ih (fun q h => present q (List.mem_cons_of_mem _ h))]

private theorem best_go (head : Sp.Semantics.QueuedPacket) (qs : List Sp.Semantics.QueuedPacket)
    (lower : ∀ q ∈ qs, q.priority ≤ head.priority) :
    Sp.Semantics.bestQueued.go head qs = head := by
  induction qs with
  | nil => rfl
  | cons q tail ih =>
    rw [Sp.Semantics.bestQueued.go]
    simp only [ite_eq_right (Nat.not_lt.mpr (lower q (by simp)))]
    exact ih (fun x h => lower x (List.mem_cons_of_mem _ h))

/-- In a queue with the validator's descending priorities the first
    eligible packet is also the strict-priority checker's chosen packet.
    A tie with any later eligible packet leaves the head in place. -/
theorem sp_best_refines (line : Nat) (im : SimulationImage) (values : Slice U64)
    (pfc : PacketDescriptor → Nat) (first : PacketDescriptor) (rest : List PacketDescriptor)
    (sorted : Ordered im.initial_packets.val) (nonempty : values.length ≠ 0)
    (present : ∀ p ∈ first :: rest, p ∈ im.initial_packets.val)
    (v : U64) (vs : List U64)
    (reads : List.Forall₂ (fun p w =>
      RustQueueValidate.validate.scheduler_class_value im p.id values = ok (some w))
      (first :: rest) (v :: vs))
    (descending : (v :: vs).Pairwise (fun x y => y.val ≤ x.val)) :
    Sp.Semantics.bestQueued line ((first :: rest).map (queued values pfc)) =
      .ok (queued values pfc first) := by
  have same := validation_values im values sorted nonempty _ _ present reads
  rw [List.map_cons, List.map_cons, List.cons.injEq] at same
  obtain ⟨firstValue, restValues⟩ := same
  have lower := (List.pairwise_cons.mp descending).1
  have max : ∀ q ∈ rest.map (queued values pfc), q.priority ≤ (queued values pfc first).priority := by
    intro q h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    change priority values x ≤ priority values first
    rw [firstValue]
    have mem : priority values x ∈ vs.map (·.val) := by
      rw [← restValues]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact lower w hw
  rw [List.map_cons, Sp.Semantics.bestQueued, best_go _ _ max]
  rfl

end QueueValidateProof
