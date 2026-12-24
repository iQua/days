import Proof.Hpcc.Int
import Proof.Dispatch.Handover
import Proof.Local.Walk

/-! # A telemetry table without the records that are on their way

When the serial engine sends a packet of HPCC, it installs the packet's telemetry record at the target at once. A worker puts the
record into its outbox, and the target gets it at the end of the round. So during a round the serial tables have some records
that no worker has yet. `F` names them by their packets, and `thin F t` is the table `t` without them. The operations on tables
commute with it, for a packet that `F` does not name. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Completion (bound same)
open HpccProof (StrictlySortedBy)
open private DispatchProof.HostArm.inserting from Proof.Dispatch.Handover

abbrev Telemetry := alloc.vec.Vec hpcc.HpccPacketInt

/-- The records on their way to one table, by packet. -/
abbrev Moving := Nat → Option hpcc.HpccPacketInt

/-- The records are in the order of their packets, and each packet has at most one. -/
def Sorted (t : List hpcc.HpccPacketInt) : Prop := t.Pairwise (·.payload.val < ·.payload.val)

/-- A serial table is in order, and it has each record that is on its way to it. -/
structure Full (F : Moving) (t : List hpcc.HpccPacketInt) : Prop where
  sorted : Sorted t
  has : ∀ p r, F p = some r → r ∈ t ∧ r.payload.val = p

def thin (F : Moving) (t : Telemetry) : Telemetry :=
  alloc.vec.Vec.from (t.val.filter fun r => (F r.payload.val).isNone) ((List.length_filter_le _ _).trans t.property)

theorem from_val {α : Type} {l : List α} {h} : (alloc.vec.Vec.from l h).val = l := by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]

variable {F : Moving} {t t' u : Telemetry} {r : hpcc.HpccPacketInt} {p : event.PayloadId} {b b' : Bool}

theorem thin_val : (thin F t).val = t.val.filter fun r => (F r.payload.val).isNone := from_val
theorem Sorted.thin (s : Sorted t.val) : Sorted (thin F t).val := by unfold Sorted; rw [thin_val]; exact List.Pairwise.filter _ s

theorem sorted_iff : Sorted t.val ↔ StrictlySortedBy (fun x => x.payload.val) t.val :=
  List.pairwise_iff_getElem

/-- An insertion that changes nothing found a record of the packet. -/
theorem refused (pos : Usize) (run : hpcc.live_int_insert_loop0 t r pos = ok (false, t')) : t' = t ∧ ∃ e ∈ t.val, e.payload = r.payload := by
  rw [hpcc.live_int_insert_loop0.eq_def] at run
  dsimp only at run
  split at run
  · rename_i more
    have inside : pos.val < t.val.length := (UScalar.lt_equiv _ _).mp more
    rw [HpccProof.vec_index_usize_eq t pos inside, bind_ok] at run
    split at run
    · rename_i eq
      exact ⟨(Prod.mk.inj (same run)).2.symm, _, List.getElem_mem inside, eq⟩
    · split at run
      · obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        cases (Prod.mk.inj (same run)).1
      · obtain ⟨pos1, add, run⟩ := bound run
        have moved : pos1.val = pos.val + 1 := by
          have := UScalar.add_equiv pos 1#usize
          rw [add] at this; exact this.2.1
        exact refused pos1 run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases (Prod.mk.inj (same run)).1
termination_by t.val.length - pos.val
decreasing_by omega

/-- What an insertion into a sorted table does. -/
theorem insert_run (s : Sorted t.val) (run : hpcc.live_int_insert t r = ok (b, t')) :
    if b then (∀ e ∈ t.val, e.payload.val ≠ r.payload.val) ∧ Sorted t'.val ∧
      t'.val = t.val.filter (·.payload.val < r.payload.val) ++ r :: t.val.filter (r.payload.val < ·.payload.val) ∧
      ∃ front back, t.val = front ++ back ∧ t'.val = front ++ r :: back
    else t' = t ∧ ∃ e ∈ t.val, e.payload = r.payload := by
  cases b with
  | false => exact refused _ run
  | true =>
  have room : t.val.length < Usize.max := by
    obtain ⟨front, back, old, new, _⟩ := DispatchProof.HostArm.inserting 0#usize (Nat.zero_le _) (by simp) run
    have := t'.property
    rw [new] at this; rw [old]; simp at this ⊢; omega
  obtain ⟨_, _, ran, spec⟩ := HpccProof.live_int_insert_spec t r (sorted_iff.mp s) room
  cases same (ran.symm.trans run)
  split at spec
  · exact absurd spec.1 (by simp)
  rename_i no
  obtain ⟨-, sorted, p, le, eq⟩ := spec
  have S := sorted_iff.mpr sorted
  have S' := S
  unfold Sorted at S'
  rw [eq, List.append_assoc, List.pairwise_append] at S'
  obtain ⟨_, two, three⟩ := S'
  obtain ⟨two, _⟩ := List.pairwise_cons.mp two
  have low : ∀ e ∈ t.val.take p, e.payload.val < r.payload.val := fun e mem => three e mem r (by simp)
  have high : ∀ e ∈ t.val.drop p, r.payload.val < e.payload.val := two
  refine ⟨fun e mem eq => no ⟨e, mem, UScalar.eq_of_val_eq eq⟩, S, ?_, _, _, (List.take_append_drop p t.val).symm, by rw [eq]; simp⟩
  rw [eq]
  have cut := (List.take_append_drop p t.val).symm
  conv_rhs => rw [cut]
  rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr (by simpa using low), List.filter_eq_nil_iff.mpr (by simpa using fun e h => (high e h).le),
    List.filter_eq_nil_iff.mpr (by simpa using fun e h => (low e h).le), List.filter_eq_self.mpr (by simpa using high)]
  simp

/-- What a removal from a sorted table does. -/
theorem remove_run (s : Sorted t.val) {o} (run : hpcc.live_int_remove t p = ok (o, t')) :
    Sorted t'.val ∧ t'.val = t.val.filter (·.payload.val ≠ p.val) ∧ o = t.val.find? (·.payload.val = p.val) := by
  obtain ⟨_, _, ran, spec⟩ := HpccProof.live_int_remove_spec t p (sorted_iff.mp s)
  cases same (ran.symm.trans run)
  cases o with
  | none =>
    obtain ⟨rfl, no⟩ := spec
    have no : ∀ e ∈ t'.val, e.payload.val ≠ p.val := fun e mem eq => no e mem (UScalar.eq_of_val_eq eq)
    exact ⟨s, (List.filter_eq_self.mpr (by simpa using no)).symm, (List.find?_eq_none.mpr (by simpa using no)).symm⟩
  | some r =>
    obtain ⟨i, hi, is, named, eq, sorted⟩ := spec
    have cut : t.val = t.val.take i ++ r :: t.val.drop (i + 1) := by rw [is, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have S := s
    unfold Sorted at S
    rw [cut, List.pairwise_append] at S
    obtain ⟨_, two, three⟩ := S
    obtain ⟨two, _⟩ := List.pairwise_cons.mp two
    have low : ∀ e ∈ t.val.take i, e.payload.val ≠ p.val := fun e mem => named ▸ (three e mem r (by simp)).ne
    have high : ∀ e ∈ t.val.drop (i + 1), e.payload.val ≠ p.val := fun e mem => named ▸ (two e mem).ne'
    refine ⟨sorted_iff.mpr sorted, ?_, ?_⟩
    · rw [eq]
      conv_rhs => rw [cut]
      rw [List.filter_append, List.filter_cons_of_neg (by simp [named]), List.filter_eq_self.mpr (by simpa using low), List.filter_eq_self.mpr (by simpa using high)]
    · conv_rhs => rw [cut]
      rw [List.find?_append, List.find?_eq_none.mpr (by simpa using low)]
      simp [named]

/-- **An insertion of a record that is not on its way** does the same in the table without those that are. -/
theorem insert_thin (f : Full F t.val) (own : F r.payload.val = none) (one : hpcc.live_int_insert t r = ok (true, t')) :
    hpcc.live_int_insert (thin F t) r = ok (true, thin F t') ∧ Full F t'.val := by
  have run := insert_run f.sorted one
  simp only [ite_true] at run
  obtain ⟨new, sorted, now, front, back, was, is⟩ := run
  have fewer : (thin F t).val.length ≤ t.val.length := by rw [thin_val]; exact List.length_filter_le _ _
  have room : (thin F t).val.length < Usize.max := by
    have := t'.property
    rw [is] at this; rw [was] at fewer; simp at this fewer ⊢; omega
  obtain ⟨b, u, two, spec⟩ := HpccProof.live_int_insert_spec (thin F t) r (sorted_iff.mp f.sorted.thin) room
  split at spec
  · rename_i old
    obtain ⟨e, mem, eq⟩ := old
    rw [thin_val] at mem
    exact absurd (congrArg UScalar.val eq) (new e (List.mem_of_mem_filter mem))
  obtain ⟨rfl, _⟩ := spec
  refine ⟨?_, sorted, fun p r' h => ⟨?_, (f.has p r' h).2⟩⟩
  · rw [two]
    congr 2
    have two := insert_run f.sorted.thin two
    simp only [ite_true] at two
    refine alloc.vec.Vec.ext _ _ ?_
    rw [two.2.2.1]
    simp only [thin_val, now, List.filter_append, List.filter_cons, own, Option.isNone_none, ite_true, List.filter_filter, Bool.and_comm]
  · have := (f.has p r' h).1
    rw [was] at this; rw [is]
    rcases List.mem_append.mp this with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **An insertion of a record that goes on its way** changes nothing in the table without those that are. -/
theorem insert_away {F' : Moving} (f : Full F t.val) (one : hpcc.live_int_insert t r = ok (true, t')) (more : ∀ p, F' p = if p = r.payload.val then some r else F p) :
    thin F' t' = thin F t ∧ Full F' t'.val := by
  have one := insert_run f.sorted one
  simp only [ite_true] at one
  obtain ⟨no, sorted, -, front, back, was, now⟩ := one
  have same' : ∀ e ∈ t.val, (F' e.payload.val).isNone = (F e.payload.val).isNone := fun e mem => by rw [more, ite_eq_right (no e mem)]
  refine ⟨alloc.vec.Vec.ext _ _ ?_, sorted, fun p r' h => ?_⟩
  · simp only [thin_val, now, was, List.filter_append, List.filter_cons, more r.payload.val, ite_true, Option.isNone_some, Bool.false_eq_true, ite_false]
    rw [List.filter_congr fun e mem => same' e (was ▸ List.mem_append_left _ mem), List.filter_congr fun e mem => same' e (was ▸ List.mem_append_right _ mem)]
  · rw [more] at h
    split at h
    · cases h; exact ⟨by rw [now]; simp, by simp [*]⟩
    · have := f.has p r' h
      rw [was] at this; rw [now]
      refine ⟨?_, this.2⟩
      rcases List.mem_append.mp this.1 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **A removal of a record that is not on its way** does the same in the table without those that are. -/
@[agree] theorem remove_thin (f : Full F t.val) (own : F p.val = none) :
    Follow (Calls fun x y => x.1 = y.1 ∧ y.2 = thin F x.2 ∧ Full F x.2.val ∧ ∀ r, x.1 = some r → r.payload.val = p.val) (hpcc.live_int_remove t p) (hpcc.live_int_remove (thin F t) p) := by
  rintro ⟨o, t'⟩ one -
  obtain ⟨o', u, two, _⟩ := HpccProof.live_int_remove_spec _ p (sorted_iff.mp (f.sorted.thin (F := F)))
  obtain ⟨S, eq, is⟩ := remove_run f.sorted one
  obtain ⟨_, eq', is'⟩ := remove_run f.sorted.thin two
  refine ⟨_, two, ?_, alloc.vec.Vec.ext _ _ ?_, ⟨S, fun q r h => ?_⟩, fun r h => by simpa using List.find?_some (is.symm.trans h)⟩
  · change o = o'
    rw [is, is']
    simp only [thin_val, List.find?_filter]
    congr 1; funext e
    by_cases h : e.payload.val = p.val <;> simp [h, own]
  · rw [eq']; simp only [thin_val, eq, List.filter_filter, Bool.and_comm]
  · obtain ⟨mem, rfl⟩ := f.has q r h
    rw [eq]
    exact ⟨List.mem_filter.mpr ⟨mem, by simpa using fun e : r.payload.val = p.val => by rw [e, own] at h; cases h⟩, rfl⟩

/-- **When a record arrives, it completes the table.** The table of the serial engine had it all the time. -/
theorem insert_back {F' : Moving} (f : Full F t.val) (due : F r.payload.val = some r) (less : ∀ p, F' p = if p = r.payload.val then none else F p)
    (one : hpcc.live_int_insert (thin F t) r = ok (b, u)) : b = true ∧ u = thin F' t ∧ Full F' t.val := by
  have run := insert_run f.sorted.thin one
  cases b with
  | false =>
    obtain ⟨_, e, mem, eq⟩ := run
    rw [thin_val] at mem
    have := (List.mem_filter.mp mem).2
    simp [eq, due] at this
  | true =>
  simp only [ite_true] at run
  refine ⟨rfl, ?_, f.sorted, fun p r' h => ?_⟩
  · -- Both are the sorted list of the same records.
    obtain ⟨_, sorted, _, front, back, was, now⟩ := run
    refine alloc.vec.Vec.ext _ _ (List.Perm.eq_of_pairwise (le := fun a b : hpcc.HpccPacketInt => a.payload.val < b.payload.val)
      (fun a b _ _ (x : a.payload.val < b.payload.val) (y : b.payload.val < a.payload.val) => absurd (x.trans y) (lt_irrefl _)) sorted (f.sorted.thin (F := F')) ?_)
    have nodup {l : List hpcc.HpccPacketInt} (s : Sorted l) : l.Nodup := List.Pairwise.imp (fun h e => by subst e; exact lt_irrefl _ h) s
    refine (List.perm_ext_iff_of_nodup (nodup sorted) (nodup f.sorted.thin)).mpr fun e => ?_
    have old : e ∈ (thin F t).val ↔ e ∈ t.val ∧ F e.payload.val = none := by simp [thin_val]
    have new : e ∈ (thin F' t).val ↔ e ∈ t.val ∧ F' e.payload.val = none := by simp [thin_val]
    rw [new, now, List.mem_append, List.mem_cons, or_left_comm, ← List.mem_append, ← was, old, less]
    constructor
    · rintro (rfl | ⟨mem, h⟩)
      · exact ⟨(f.has _ _ due).1, by simp⟩
      · exact ⟨mem, by simp [h]⟩
    · rintro ⟨mem, h⟩
      by_cases eq : e.payload.val = r.payload.val
      · left
        have mem' := (f.has _ _ due).1
        by_contra ne
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
        obtain ⟨j, hj, is⟩ := List.getElem_of_mem mem'
        have S := List.pairwise_iff_getElem.mp f.sorted
        rcases lt_trichotomy i j with h | h | h
        · have := S i j hi hj h; rw [is] at this; omega
        · subst h; exact ne is
        · have := S j i hj hi h; rw [is] at this; omega
      · right; exact ⟨mem, by rwa [ite_eq_right eq] at h⟩
  · rw [less] at h
    split at h
    · cases h
    · exact f.has p r' h

end LocalProof

attribute [irreducible] LocalProof.thin
