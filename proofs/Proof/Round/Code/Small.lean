import Proof.Horizon.Index
import Proof.Dispatch.Completion

/-! # Small functions of the round loop

The operations of `Outgoing` and of `OwnerSet`, `OwnerFrontierIndex::lower`, and what a write to a vector leaves. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Completion (bound same)

section
variable {α : Type}

/-- An index that returned was inside. -/
theorem read_is {v : alloc.vec.Vec α} {i : Usize} {e : α} (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok e) :
    v.val[i.val]? = some e := by
  cases h : v.val[i.val]? with
  | some f => rw [HorizonProof.read h] at run; rw [same run]
  | none =>
    rw [alloc.vec.Vec.index_slice_index] at run
    simp [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h] at run

theorem write_is {v : alloc.vec.Vec α} {i : Usize} {e : α} {back} (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (e, back)) :
    v.val[i.val]? = some e ∧ back = v.set i := by
  cases h : v.val[i.val]? with
  | some f => rw [HorizonProof.write h] at run; cases same run; exact ⟨rfl, rfl⟩
  | none =>
    rw [alloc.vec.Vec.index_mut_slice_index] at run
    simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h] at run

theorem slice_is {v : Slice α} {i : Usize} {e : α} (run : Slice.index_usize v i = ok e) : v.val[i.val]? = some e := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at run
  split at run
  · simp at run
  · next h => cases same run; exact h

theorem push_is {v w : alloc.vec.Vec α} {e : α} (run : alloc.vec.Vec.push v e = ok w) : w.val = v.val ++ [e] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

theorem pop_is {v w : alloc.vec.Vec α} {o : Option α} (run : RustTime.alloc.vec.Vec.pop Aeneas.Std.alloc.alloc.Global v = ok (o, w)) :
    o = v.val.getLast? ∧ w.val = v.val.dropLast := by
  have run : ok (v.val.getLast?, _) = ok (o, w) := run
  cases same run
  exact ⟨rfl, Slice.from_val ..⟩

/-- The last element comes off. -/
theorem popped {v w : alloc.vec.Vec α} {e : α} (run : RustTime.alloc.vec.Vec.pop Aeneas.Std.alloc.alloc.Global v = ok (some e, w)) : v.val = w.val ++ [e] := by
  obtain ⟨last, rest⟩ := pop_is run
  rw [rest, List.dropLast_append_getLast? _ last.symm]

/-- The vector was empty. -/
theorem popped_none {v w : alloc.vec.Vec α} (run : RustTime.alloc.vec.Vec.pop Aeneas.Std.alloc.alloc.Global v = ok (none, w)) : v.val = [] ∧ w.val = [] := by
  obtain ⟨last, rest⟩ := pop_is run
  have := List.getLast?_eq_none_iff.mp last.symm
  exact ⟨this, by rw [rest, this]; rfl⟩

theorem vec_eq {v w : alloc.vec.Vec α} (h : v.val = w.val) : v = w := by
  obtain ⟨s⟩ := v; obtain ⟨t⟩ := w
  exact congrArg _ (Slice.ext s t h)

theorem step_is {i j : Usize} (run : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := UScalar.add_equiv i 1#usize
  rw [run] at this
  exact this.2.1

theorem set_same {l : List α} {i : Nat} {e : α} (here : l[i]? = some e) : l.set i e = l := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp here
  exact List.set_getElem_self lt

theorem put_back {v : alloc.vec.Vec α} {i : Usize} {e : α} : (⟨v.slice.set_opt i (some e)⟩ : alloc.vec.Vec α).val = v.val.set i.val e := by
  change (v.slice.set_opt i (some e)).val = _
  rw [Slice.set_opt_val_eq]
  have all : ∀ (l : List α) i, l.set_opt i (some e) = l.set i e := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro i
      cases i with
      | zero => simp
      | succ i => simp [List.set_opt, ih]
  exact all _ _

/-- `?` on an error returns an error. -/
theorem broke {β E F : Type} {inst : core.convert.From F E} {e : E} {r : core.result.Result β F}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst (.Err e) = ok r) : ∃ f, r = .Err f := by
  obtain ⟨f, _, run⟩ := bound run
  exact ⟨f, (same run).symm⟩

end

/-! ## Times -/

/-- `o` is the least time of `P`, or there is none. -/
def Soonest (o : Option U64) (P : Nat → Prop) : Prop := match o with
  | none => ∀ t, ¬P t
  | some t => P t.val ∧ ∀ u, P u → t.val ≤ u

theorem Soonest.congr {o} {P Q : Nat → Prop} (h : Soonest o P) (eq : ∀ t, P t ↔ Q t) : Soonest o Q := by
  have : P = Q := funext fun t => propext (eq t)
  exact this ▸ h

/-- `earlier` returns the least time of both. -/
theorem earlier_is {a b o : Option U64} {P Q : Nat → Prop} (one : Soonest a P) (two : Soonest b Q) (run : cpu.rounds.earlier a b = ok o) :
    Soonest o fun t => P t ∨ Q t := by
  unfold cpu.rounds.earlier at run
  cases a with
  | none => cases same run; exact two.congr fun t => ⟨.inr, fun h => h.resolve_left (one t)⟩
  | some a =>
    cases b with
    | none => cases same run; exact one.congr fun t => ⟨.inl, fun h => h.resolve_right (two t)⟩
    | some b =>
      simp only [lift, bind_ok] at run
      cases same run
      obtain ⟨p, low⟩ := one
      obtain ⟨q, low'⟩ := two
      simp only [Soonest, core.cmp.impls.OrdU64.min]
      split
      · next h => exact ⟨.inr q, fun u is => is.elim (fun is => by have := low u is; scalar_tac) (low' u)⟩
      · next h => exact ⟨.inl p, fun u is => is.elim (low u) fun is => by have := low' u is; scalar_tac⟩

/-! ## The outgoing batches -/

theorem opened_loop (E : cpu.rounds.Batch → Prop) : ∀ v spare owner v' spare', cpu.rounds.Outgoing.open_loop v spare owner = ok (v', spare') →
    v'.val.length = v.val.length ∧ ((∀ b ∈ v.val ++ spare.val, E b) → ∀ b ∈ v'.val ++ spare'.val, E b) := by
  intro v spare owner v' spare' run
  generalize size : v.val.length - owner.val = k
  induction k generalizing v spare owner with
  | zero =>
    rw [cpu.rounds.Outgoing.open_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    cases same run; exact ⟨rfl, id⟩
  | succ k ih =>
    rw [cpu.rounds.Outgoing.open_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨b, here, run⟩ := bound run
    obtain ⟨⟨u, rest⟩, step, run⟩ := bound run
    obtain ⟨next, inc, run⟩ := bound run
    have inc := step_is inc
    have now : u.val.length = v.val.length ∧ ((∀ b ∈ v.val ++ spare.val, E b) → ∀ b ∈ u.val ++ rest.val, E b) := by
      split at step
      · obtain ⟨⟨o, rest'⟩, pop, step⟩ := bound step
        obtain ⟨u', put, step⟩ := bound step
        cases same step
        cases o with
        | none =>
          cases same put
          obtain ⟨a, b⟩ := popped_none pop
          exact ⟨rfl, by rw [a, b]; exact id⟩
        | some last =>
          obtain ⟨⟨_, back⟩, write, put⟩ := bound put
          obtain ⟨_, rfl⟩ := write_is write
          cases same put
          have split := popped pop
          refine ⟨by simp, fun all b mem => ?_⟩
          rcases List.mem_append.mp mem with mem | mem
          · rw [alloc.vec.Vec.set_val_eq] at mem
            rcases List.mem_or_eq_of_mem_set mem with mem | rfl
            · exact all b (List.mem_append_left _ mem)
            · exact all b (List.mem_append_right _ (by rw [split]; simp))
          · exact all b (List.mem_append_right _ (by rw [split]; exact List.mem_append_left _ mem))
      · cases same step; exact ⟨rfl, id⟩
    obtain ⟨len, all⟩ := ih u rest next run (by omega)
    exact ⟨len.trans now.1, all ∘ now.2⟩

/-- `open` moves spare batches to the owners, and forgets the least time. -/
theorem opened {o o' : cpu.rounds.Outgoing} (run : cpu.rounds.Outgoing.open o = ok o') (E : cpu.rounds.Batch → Prop) :
    o'.batches.val.length = o.batches.val.length ∧ o'.least_ns = none ∧
      ((∀ b ∈ o.batches.val ++ o.spare.val, E b) → ∀ b ∈ o'.batches.val ++ o'.spare.val, E b) := by
  obtain ⟨⟨v, spare⟩, loop, run⟩ := bound run
  cases same run
  obtain ⟨len, all⟩ := opened_loop E _ _ _ _ _ loop
  exact ⟨len, rfl, all⟩

/-- `put` adds the envelope to the batch of its owner. -/
theorem put_is {o o' : cpu.rounds.Outgoing} {owner : Usize} {e : cpu.RemoteEnvelope} (run : cpu.rounds.Outgoing.put o owner e = ok o') :
    ∃ b v, o.batches.val[owner.val]? = some b ∧ v.val = b.envelopes.val ++ [e] ∧ o'.batches.val = o.batches.val.set owner.val { b with envelopes := v } ∧
      o'.spare = o.spare ∧ cpu.rounds.earlier o.least_ns (some e.event.key.time_ns) = ok o'.least_ns := by
  obtain ⟨least, early, run⟩ := bound run
  obtain ⟨n, _, run⟩ := bound run
  obtain ⟨⟨b, back⟩, write, run⟩ := bound run
  obtain ⟨here, rfl⟩ := write_is write
  obtain ⟨v, push, run⟩ := bound run
  cases same run
  exact ⟨b, v, here, push_is push, alloc.vec.Vec.set_val_eq .., rfl, early⟩

/-- `side` keeps the choices and both forms of feedback. A new batch starts with empty INT. -/
theorem side_is {o : cpu.rounds.Outgoing} {owner : Usize} {s back} (run : cpu.rounds.Outgoing.side o owner = ok (s, back)) :
    ∃ b, o.batches.val[owner.val]? = some b ∧ s.spray.val = b.side.elim [] (·.spray.val) ∧
      s.feedback = b.side.elim (.Int (alloc.vec.Vec.new _)) (·.feedback) ∧
      ∀ s', (back s').batches.val = o.batches.val.set owner.val { b with side := some s' } ∧ (back s').spare = o.spare ∧ (back s').least_ns = o.least_ns := by
  obtain ⟨⟨b, back'⟩, write, run⟩ := bound run
  obtain ⟨here, rfl⟩ := write_is write
  obtain ⟨side, make, run⟩ := bound run
  dsimp only at make run
  cases is : b.side with
  | none =>
    simp only [is, core.option.Option.is_none] at make
    cases same make; cases same run
    exact ⟨b, here, by rw [is]; rfl, by rw [is]; rfl, fun s' => ⟨alloc.vec.Vec.set_val_eq .., rfl, rfl⟩⟩
  | some old =>
    simp only [is, core.option.Option.is_none] at make
    cases same make; cases same run
    exact ⟨b, here, by rw [is]; rfl, by rw [is]; rfl, fun s' => ⟨alloc.vec.Vec.set_val_eq .., rfl, rfl⟩⟩

/-- `keep` adds a spare batch or drops it. -/
theorem keep_is {o o' : cpu.rounds.Outgoing} {b : cpu.rounds.Batch} (run : cpu.rounds.Outgoing.keep o b = ok o') :
    o'.batches = o.batches ∧ (o'.spare.val = o.spare.val ∨ o'.spare.val = o.spare.val ++ [b]) := by
  unfold cpu.rounds.Outgoing.keep at run
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · obtain ⟨v, push, run⟩ := bound run
    cases same run; exact ⟨rfl, .inr (push_is push)⟩
  · cases same run; exact ⟨rfl, .inl rfl⟩

end RoundCode
