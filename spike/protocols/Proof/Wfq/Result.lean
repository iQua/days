import Proof.Wfq.Boundary
import Proof.Wfq.Certificate

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image

/-- The table construction used at the scheduler projection boundary. -/
def entries (xs : Tags) := xs.map (fun x => (x.1.val, x.2))
def tableOf (xs : Tags) : Table := Std.HashMap.ofList (entries xs)

theorem read_mem (xs : Tags) (k : Nat) (v : Rat) (found : readTag k xs = some v) :
    (k, v) ∈ entries xs := by
  induction xs with
  | nil => simp [readTag] at found
  | cons x xs ih =>
    obtain ⟨i, f⟩ := x
    rw [readTag] at found
    split at found
    · rename_i eq
      cases found
      rw [← eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih found)

theorem read_absent (xs : Tags) (k : Nat) (absent : readTag k xs = none) :
    ((entries xs).map Prod.fst).contains k = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i, f⟩ := x
    rw [readTag] at absent
    split at absent
    · contradiction
    · rename_i neq
      have rest := ih absent
      change (i.val :: (entries xs).map Prod.fst).contains k = false
      rw [List.contains_cons, rest, beq_eq_false_iff_ne.mpr (Ne.symm neq)]
      rfl

theorem table_matches (xs : Tags) (unique : Unique xs) : SameTags xs (tableOf xs) := by
  intro k
  rw [Std.HashMap.get?_eq_getElem?]
  cases h : readTag k xs with
  | none => exact (Std.HashMap.getElem?_ofList_of_contains_eq_false (read_absent xs k h)).symm
  | some v =>
    have distinct : (entries xs).Pairwise (fun a b => (a.1 == b.1) = false) := by
      simpa only [entries, List.pairwise_map, beq_eq_false_iff_ne, Unique,
        List.nodup_iff_pairwise_ne] using unique
    exact (Std.HashMap.getElem?_ofList_of_mem (by simp) distinct (read_mem xs k v h)).symm

theorem table_equiv (xs : Tags) (ts : Table) (unique : Unique xs) (same : SameTags xs ts) :
    ts.Equiv (tableOf xs) := by
  apply Std.HashMap.Equiv.of_forall_getElem?_eq
  intro i
  rw [← Std.HashMap.get?_eq_getElem?, ← Std.HashMap.get?_eq_getElem?,
    ← same i, table_matches xs unique i]

/-- A direct state projection with no witness table supplied by the user.
    Map equality compares lookups and ignores internal hash layout. -/
theorem projected_completion (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate node : U64) (line : Nat) (unsigned : Unsigned s)
    (unique : Unique s.packet_finish_times)
    (ready : Ready s p) (monotone : s.last_updated_ns.val ≤ time.val)
    (progress : Progress s time rate) (found : readTag p.id.val s.packet_finish_times ≠ none) :
    let ts := tableOf s.packet_finish_times
    ∃ out, wfq_complete s p time rate node = ok (.Ok (), out) ∧
      (scheduler s ts).complete line rate.val time.val (packet p) =
        .ok (scheduler out (ts.erase p.id.val)) ∧
      (ts.erase p.id.val).Equiv (tableOf out.packet_finish_times) ∧
      Unsigned out ∧ Unique out.packet_finish_times := by
  have same := table_matches _ unique
  have hit : (tableOf s.packet_finish_times).get? p.id.val ≠ none := by
    rwa [← same]
  obtain ⟨out, run, model, rel, _⟩ :=
    complete_refines s p time rate node line _ ⟨unsigned, unique, same⟩ ready monotone progress hit
  exact ⟨out, run, model, table_equiv _ _ rel.unique rel.tags, rel.unsigned, rel.unique⟩

end WfqProof
