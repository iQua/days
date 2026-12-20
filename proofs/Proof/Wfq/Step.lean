import Proof.Wfq.Advance
import Proof.Wfq.Classes

/-! Bounds and reads shared by admission, retirement and observations. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics
open alloc.vec

variable {T : Type} {s : State T} {p : PacketDescriptor} {i : Usize} {w n : U64}

def classId (s : State T) (p : PacketDescriptor) :=
  packetClass (packet p) (weights s).length

def count (s : State T) (p : PacketDescriptor) :=
  (clock s).activePackets.getD (classId s p) 0

structure ClassAt (s : State T) (p : PacketDescriptor) (i : Usize) (w n : U64) : Prop where
  lookup : scheduler_class p.flow s.weights.len = ok (some i)
  value : classId s p = i.val
  bound : i.val < s.weights.val.length
  weight : s.weights.val[i.val]? = some w
  active : s.active_packets.val[i.val]? = some n
  positive : 0 < w.val

theorem Valid.slot (valid : Valid s) (p : PacketDescriptor) : ∃ i w n, ClassAt s p i w n := by
  obtain ⟨i, run, iv, bound⟩ := class_refines p.flow (n := s.weights.len)
    (by simpa only [Vec.len_val, Vec.length] using valid.classes)
  rw [Vec.len_val, Vec.length] at iv bound
  have counts : i.val < s.active_packets.val.length := bound.trans_eq valid.counts.symm
  exact ⟨i, _, _, run, by simp [classId, weights, packetClass, packet, iv], bound,
    List.getElem?_eq_getElem bound, List.getElem?_eq_getElem counts,
    valid.positive _ (List.getElem_mem bound)⟩

theorem ClassAt.nonzero (slot : ClassAt s p i w n) : w ≠ 0#u64 := by
  intro eq
  have pos := slot.positive
  simp [eq] at pos

theorem ClassAt.get (slot : ClassAt s p i w n) :
    (weights s).getD (classId s p) 0 = w.val := by
  simp [weights, List.getD, slot.value, slot.weight]

theorem ClassAt.physical (slot : ClassAt s p i w n) : count s p = n.val := by
  simp [count, clock, List.getD, slot.value, slot.active]

theorem Valid.lengths (valid : Valid s) :
    s.finish_times.len = s.weights.len ∧ s.active_packets.len = s.weights.len := by
  simp only [UScalar.eq_equiv, Vec.len_val, Vec.length, valid.finishes, valid.counts, and_self]

theorem updated_good {xs : List Q} (prev : ∀ x ∈ xs, Good x) {x : Q} (new : Good x) (j : Nat) :
    ∀ y ∈ xs.set j x, Good y := by
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with mem | eq
  · exact prev _ mem
  · exact eq ▸ new

end WfqProof
