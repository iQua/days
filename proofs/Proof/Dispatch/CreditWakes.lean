import Proof.Dispatch.CreditLaws
import Proof.Dispatch.StageIndex

/-! # Which pairs a credit return starts again

`Unparks.wakes` says it for every host: the pairs of the waiting sets whose next packet the new balance pays for, and
no others. They leave their sets, and the other sets stay. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Model Completion

private theorem next_place {i j : Usize} (inc : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := UScalar.add_equiv i 1#usize
  rw [inc] at this
  simpa using this.2.1

private theorem listed_all (it : alloc.collections.btree.set.Iter Usize) {cls : Usize} {pairs out : alloc.vec.Vec (Usize × Usize)}
    (run : scalar.credit.list_loop it cls pairs = ok out) : out.val = pairs.val ++ it.rest.map (·, cls) := by
  obtain ⟨rest⟩ := it
  induction rest generalizing pairs with
  | nil =>
    rw [scalar.credit.list_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    cases same run; simp
  | cons x xs ih =>
    rw [scalar.credit.list_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    obtain ⟨pairs1, push, run⟩ := bound run
    rw [ih run, DispatchProof.Route.pushed push]; simp

/-- The list of the waiting pairs has each member of a set, with its class. -/
theorem parked_all {sets : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize}
    {waits : alloc.vec.Vec (Usize × Usize)} (run : scalar.credit.parked sets = ok waits) (e : Usize × Usize) :
    e ∈ waits.val ↔ ∃ w, sets.val[e.2.val]? = some w ∧ e.1 ∈ w.entries := by
  have size : sets.val.length = 8 := by simp
  have loop : ∀ (n : Nat) (c : Usize) (pairs out : alloc.vec.Vec (Usize × Usize)), n = 8 - c.val →
      scalar.credit.parked_loop sets pairs c = ok out →
      (e ∈ out.val ↔ e ∈ pairs.val ∨ ∃ w, c.val ≤ e.2.val ∧ sets.val[e.2.val]? = some w ∧ e.1 ∈ w.entries) := by
    intro n
    induction n with
    | zero =>
      intro c pairs out none' run
      rw [scalar.credit.parked_loop.eq_def, ite_eq_right (by simp only [UScalar.lt_equiv]; simp; omega)] at run
      cases same run
      refine ⟨.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨w, low, at', _⟩
      have := (List.getElem?_eq_some_iff.mp at').1
      omega
    | succ n ih =>
      intro c pairs out some' run
      rw [scalar.credit.parked_loop.eq_def, ite_eq_left (by simp only [UScalar.lt_equiv]; simp; omega)] at run
      obtain ⟨w, read, run⟩ := bound run
      obtain ⟨pairs1, list, run⟩ := bound run
      obtain ⟨c1, inc, run⟩ := bound run
      have inc := next_place inc
      have here : sets.val[c.val]? = some w := by
        unfold Array.index_usize at read
        rw [Array.getElem?_Usize_eq] at read
        cases h : sets.val[c.val]? with
        | none => simp [h] at read
        | some w' => simp only [h] at read; exact congrArg some (same read)
      have listed : pairs1.val = pairs.val ++ w.entries.map (·, c) := by
        unfold scalar.credit.list at list
        obtain ⟨_, iter, list⟩ := bound list
        cases same iter
        exact listed_all _ list
      rw [ih c1 pairs1 out (by omega) run, listed, List.mem_append, List.mem_map, or_assoc]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro (⟨x, mem, rfl⟩ | ⟨v, low, at', mem⟩)
        · exact ⟨w, le_rfl, here, mem⟩
        · exact ⟨v, by omega, at', mem⟩
      · rintro ⟨v, low, at', mem⟩
        by_cases is : e.2 = c
        · obtain rfl : v = w := by rw [is] at at'; exact Option.some.inj (at'.symm.trans here)
          exact .inl ⟨e.1, mem, by rw [← is]⟩
        · have : e.2.val ≠ c.val := fun h => is (UScalar.eq_of_val_eq h)
          exact .inr ⟨v, by omega, at', mem⟩
  simpa using loop _ _ _ _ rfl run

/-- **The new balance pays for the next packet of the pair at this place.** -/
def Affords (node : event.NodeId) (credit : image.CreditEgressState) (gens : Slice image.FlowGeneratorState)
    (pairs : Option roce_selective.HostSelectiveRoceState) (position : Usize) : Prop :=
  ∃ g units, gens.val[position.val]? = some g ∧ scalar.credit.next_units node credit g pairs = ok (.Ok units) ∧
    units.val ≤ credit.available_credits.val

private theorem able_all {node : event.NodeId} {credit : image.CreditEgressState} {gens : Slice image.FlowGeneratorState}
    {pairs : Option roce_selective.HostSelectiveRoceState} {waits : Slice (Usize × Usize)} (e : Usize × Usize) :
    ∀ (rest : List (Usize × Usize)) {i acc out}, waits.val.drop i.val = rest →
      scalar.credit.wakeups_loop node credit waits gens pairs acc i = ok (.Ok out) →
      (e ∈ out.val ↔ e ∈ acc.val ∨ e ∈ rest ∧ Affords node credit gens pairs e.1) := by
  intro rest
  induction rest with
  | nil =>
    intro i acc out none' run
    rw [scalar.credit.wakeups_loop.eq_def] at run
    have done : ¬i < Slice.len waits := by
      have := List.drop_eq_nil_iff.mp none'
      simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
    rw [if_neg done] at run
    cases same run; simp
  | cons t rest ih =>
    intro i acc out some' run
    rw [scalar.credit.wakeups_loop.eq_def] at run
    have at' : waits.val[i.val]? = some t := by
      have := congrArg (·[0]?) some'
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    have more : i < Slice.len waits := by
      have := (List.getElem?_eq_some_iff.mp at').1
      simp only [UScalar.lt_equiv, Slice.len_val]; simpa only [Slice.length] using this
    rw [if_pos more] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain rfl : p = t := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, at'] at read
      exact (same read).symm
    obtain ⟨position, cls⟩ := p
    obtain ⟨g, look, run⟩ := bound run
    have look : gens.val[position.val]? = some g := by
      unfold stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index Slice.index_usize at look
      split at look <;> simp_all
    obtain ⟨units, asks, run⟩ := bound run
    cases units with
    | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok units =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨acc1, put, run⟩ := bound run
    obtain ⟨j, inc, run⟩ := bound run
    rw [ih (by rw [next_place inc, ← List.drop_drop, some']; rfl) run, List.mem_cons]
    have pays : Affords node credit gens pairs position ↔ units.val ≤ credit.available_credits.val := by
      refine ⟨?_, fun h => ⟨g, units, look, asks, h⟩⟩
      rintro ⟨g', units', look', asks', h⟩
      obtain rfl := Option.some.inj (look.symm.trans look')
      have := same (asks.symm.trans asks')
      obtain rfl : units = units' := by simpa using this
      exact h
    split at put <;> rename_i fits
    · rw [DispatchProof.Route.pushed put, List.mem_append, List.mem_singleton]
      have fits : units.val ≤ credit.available_credits.val := fits
      constructor
      · rintro ((h | rfl) | ⟨h, w⟩)
        exacts [.inl h, .inr ⟨.inl rfl, pays.mpr fits⟩, .inr ⟨.inr h, w⟩]
      · rintro (h | ⟨rfl | h, w⟩)
        exacts [.inl (.inl h), .inl (.inr rfl), .inr ⟨h, w⟩]
    · cases same put
      have fits : ¬units.val ≤ credit.available_credits.val := fits
      constructor
      · rintro (h | ⟨h, w⟩)
        exacts [.inl h, .inr ⟨.inr h, w⟩]
      · rintro (h | ⟨rfl | h, w⟩)
        exacts [.inl h, absurd (pays.mp w) fits, .inr ⟨h, w⟩]

private theorem taken_sets {selected : Slice (Usize × Usize)} : ∀ (rest : List (Usize × Usize))
    {i : Usize} {sets left : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize} {positions out},
    selected.val.drop i.val = rest → scalar.credit.take_all_loop selected sets positions i = ok (out, left) →
    (∀ w ∈ sets.val, (members w).Pairwise (· < ·)) → (∀ w ∈ left.val, (members w).Pairwise (· < ·)) ∧
      ∀ (c : Nat) w', left.val[c]? = some w' → ∃ w, sets.val[c]? = some w ∧
        ∀ j, j ∈ members w' ↔ j ∈ members w ∧ ∀ e ∈ rest, ¬(e.1.val = j ∧ e.2.val = c) := by
  intro rest
  induction rest with
  | nil =>
    intro i sets left positions out none' run order
    rw [scalar.credit.take_all_loop] at run
    have done : ¬i < Slice.len selected := by
      have := List.drop_eq_nil_iff.mp none'
      simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
    rw [if_neg done] at run
    cases same run
    exact ⟨order, fun c w' at' => ⟨w', at', by simp⟩⟩
  | cons t rest ih =>
    intro i sets left positions out some' run order
    rw [scalar.credit.take_all_loop] at run
    have at' : selected.val[i.val]? = some t := by
      have := congrArg (·[0]?) some'
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    have more : i < Slice.len selected := by
      have := (List.getElem?_eq_some_iff.mp at').1
      simp only [UScalar.lt_equiv, Slice.len_val]; simpa only [Slice.length] using this
    rw [if_pos more] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain rfl : p = t := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, at'] at read
      exact (same read).symm
    obtain ⟨⟨q, sets1⟩, take, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨positions1, _, run⟩ := bound run
    obtain ⟨i2, inc, run⟩ := bound run
    obtain ⟨x, cls⟩ := p
    unfold scalar.credit.take at take
    obtain ⟨⟨w, back⟩, index, take⟩ := bound take
    obtain ⟨w1, remove, take⟩ := bound take
    cases same take
    obtain ⟨⟨there, w2⟩, remove, eq⟩ := bound (show
      alloc.collections.btree.set.BTreeSetUsizeGlobal.Insts.Days_executorScalarPfcReceptionParked.remove w _ = ok w1 from remove)
    cases same eq
    unfold Array.index_mut_usize Array.index_usize at index
    rw [Array.getElem?_Usize_eq] at index
    cases here : sets.val[cls.val]? with
    | none => simp [here] at index
    | some w3 =>
    simp only [here, bind_tc_ok] at index
    cases same index
    have old := order w (List.mem_of_getElem? here)
    obtain ⟨order1, keeps⟩ := set_removed remove old
    have put : (sets.set cls w1).val = sets.val.set cls.val w1 := by simp
    obtain ⟨order2, moves⟩ := ih (by rw [next_place inc, ← List.drop_drop, some']; rfl) run (fun v mem => by
      rw [put] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      exacts [order v mem, order1])
    refine ⟨order2, fun c w' at2 => ?_⟩
    obtain ⟨v, at3, rel⟩ := moves c w' at2
    rw [put] at at3
    by_cases mine : c = cls.val
    · subst mine
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at at3
      obtain rfl := Option.some.inj at3
      refine ⟨w, here, fun j => ?_⟩
      rw [rel, keeps]
      simp only [List.mem_cons, forall_eq_or_imp, and_true]
      constructor
      · rintro ⟨⟨ne, mem⟩, rest⟩; exact ⟨mem, fun h => ne h.symm, rest⟩
      · rintro ⟨mem, ne, rest⟩; exact ⟨⟨fun h => ne h.symm, mem⟩, rest⟩
    · rw [List.getElem?_set_ne (Ne.symm mine)] at at3
      refine ⟨v, at3, fun j => ?_⟩
      rw [rel]
      simp [Ne.symm mine]

/-- **The pairs that leave the waiting sets after a credit return** are the waiting ones whose next packet the new balance
    pays for. Each is tested against the whole balance. -/
theorem Unparks.wakes {node : event.NodeId} {credit : image.CreditEgressState}
    {parked left : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize}
    {gens : stage_index.ProbedTable image.FlowGeneratorState} {pairs : Option roce_selective.HostSelectiveRoceState}
    {positions : alloc.vec.Vec Usize} (step : Unparks node credit parked gens pairs positions left)
    (order : ∀ w ∈ parked.val, (members w).Pairwise (· < ·)) :
    (∀ p, p ∈ positions.val ↔ (∃ c : Nat, ∃ w, parked.val[c]? = some w ∧ p ∈ w.entries) ∧ Affords node credit gens.items pairs p) ∧
      (∀ w ∈ left.val, (members w).Pairwise (· < ·)) ∧ ∀ (c : Nat) w', left.val[c]? = some w' → ∃ w, parked.val[c]? = some w ∧
        ∀ j, j ∈ members w' ↔ j ∈ members w ∧ j ∉ positions.val.map UScalar.val := by
  obtain ⟨waits, able, sorted, enumerate, wakes, sort, take⟩ := step
  unfold scalar.credit.wakeups at wakes
  obtain ⟨r, loop, wakes⟩ := bound wakes
  cases same wakes
  have list : (alloc.vec.Vec.deref waits).val = waits.val := by simp [alloc.vec.Vec.deref]
  have chosen : ∀ e, e ∈ able.val ↔ e ∈ waits.val ∧ Affords node credit gens.items pairs e.1 := fun e => by
    simpa [list] using able_all e _ rfl loop
  have perm := sorted_perm sort
  simp only [alloc.vec.Vec.deref_mut] at perm take
  have chosen' : ∀ e, e ∈ sorted.val ↔ e ∈ waits.val ∧ Affords node credit gens.items pairs e.1 := fun e =>
    (perm.mem_iff (a := e)).trans (chosen e)
  have all := taken_all (i := 0#usize) _ rfl take
  obtain ⟨order', moves⟩ := taken_sets (i := 0#usize) _ rfl take order
  have drop : List.drop (0#usize).val (alloc.vec.Vec.deref { slice := sorted }).val = sorted.val := by simp [alloc.vec.Vec.deref]; rfl
  rw [drop] at moves
  have which : positions.val = sorted.val.map (·.1) := by
    rw [all]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.with_capacity]; rfl
  have waiting := parked_all enumerate
  refine ⟨fun p => ?_, order', fun c w' at' => ?_⟩
  · rw [which, List.mem_map]
    constructor
    · rintro ⟨e, mem, rfl⟩
      obtain ⟨waits, pays⟩ := (chosen' e).mp mem
      obtain ⟨w, at', mem⟩ := (waiting e).mp waits
      exact ⟨⟨_, w, at', mem⟩, pays⟩
    · rintro ⟨⟨c, w, at', mem⟩, pays⟩
      have small : c < 8 := by simpa using (List.getElem?_eq_some_iff.mp at').1
      obtain ⟨u, is⟩ : ∃ u : Usize, u.val = c := ⟨Usize.ofNat c (by scalar_tac), by simp⟩
      exact ⟨(p, u), (chosen' _).mpr ⟨(waiting _).mpr ⟨w, by simpa [is] using at', mem⟩, pays⟩, rfl⟩
  · obtain ⟨w, at2, rel⟩ := moves c w' at'
    refine ⟨w, at2, fun j => ?_⟩
    rw [rel, which]
    refine and_congr_right fun mem =>
      ⟨?_, fun no e there both => no (List.mem_map.mpr ⟨e.1, List.mem_map.mpr ⟨e, there, rfl⟩, both.1⟩)⟩
    intro all listed
    obtain ⟨q, first, rfl⟩ := List.mem_map.mp listed
    obtain ⟨e, there, rfl⟩ := List.mem_map.mp first
    obtain ⟨x, mem, eq⟩ := List.mem_map.mp mem
    obtain rfl := UScalar.eq_of_val_eq eq
    have small : c < 8 := by simpa using (List.getElem?_eq_some_iff.mp at2).1
    obtain ⟨u, is⟩ : ∃ u : Usize, u.val = c := ⟨Usize.ofNat c (by scalar_tac), by simp⟩
    exact all (e.1, u) ((chosen' _).mpr ⟨(waiting _).mpr ⟨w, by simpa [is] using at2, mem⟩, ((chosen' e).mp there).2⟩) ⟨rfl, is⟩

/-! ## The order of the pairs -/

/-- The list of the waiting pairs has no entry twice. -/
private theorem parked_once {sets : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize}
    {waits : alloc.vec.Vec (Usize × Usize)} (order : ∀ w ∈ sets.val, (members w).Pairwise (· < ·))
    (run : scalar.credit.parked sets = ok waits) : waits.val.Nodup := by
  have loop : ∀ (n : Nat) (c : Usize) (pairs out : alloc.vec.Vec (Usize × Usize)), n = 8 - c.val →
      scalar.credit.parked_loop sets pairs c = ok out → pairs.val.Nodup → (∀ e ∈ pairs.val, e.2.val < c.val) → out.val.Nodup := by
    intro n
    induction n with
    | zero =>
      intro c pairs out none' run once _
      rw [scalar.credit.parked_loop.eq_def, ite_eq_right (by simp only [UScalar.lt_equiv]; simp; omega)] at run
      cases same run; exact once
    | succ n ih =>
      intro c pairs out some' run once low
      rw [scalar.credit.parked_loop.eq_def, ite_eq_left (by simp only [UScalar.lt_equiv]; simp; omega)] at run
      obtain ⟨w, read, run⟩ := bound run
      obtain ⟨pairs1, list, run⟩ := bound run
      obtain ⟨c1, inc, run⟩ := bound run
      have inc := next_place inc
      have mem : w ∈ sets.val := by
        unfold Array.index_usize at read
        rw [Array.getElem?_Usize_eq] at read
        cases h : sets.val[c.val]? with
        | none => simp [h] at read
        | some w' => simp only [h] at read; cases same read; exact List.mem_of_getElem? h
      have listed : pairs1.val = pairs.val ++ w.entries.map (·, c) := by
        unfold scalar.credit.list at list
        obtain ⟨_, iter, list⟩ := bound list
        cases same iter
        exact listed_all _ list
      refine ih c1 pairs1 out (by omega) run ?_ fun e mem => ?_
      · rw [listed]
        refine List.nodup_append.mpr ⟨once, ?_, fun e old e' new eq => ?_⟩
        · refine List.Nodup.map (fun _ _ eq => (Prod.mk.inj eq).1) ?_
          exact (List.pairwise_map.mp (order w mem)).imp fun lt eq => by subst eq; exact Nat.lt_irrefl _ lt
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp new
          subst eq
          exact Nat.lt_irrefl _ (low _ old)
      · rw [listed] at mem
        rcases List.mem_append.mp mem with mem | mem
        · have := low e mem; omega
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
          change c.val < c1.val; omega
  exact loop _ _ _ _ rfl run (by simp) (by simp)

/-- The test keeps the order of the list. -/
private theorem able_sublist {node : event.NodeId} {credit : image.CreditEgressState} {gens : Slice image.FlowGeneratorState}
    {pairs : Option roce_selective.HostSelectiveRoceState} {waits : Slice (Usize × Usize)} :
    ∀ (rest : List (Usize × Usize)) {i acc out}, waits.val.drop i.val = rest →
      scalar.credit.wakeups_loop node credit waits gens pairs acc i = ok (.Ok out) → out.val.Sublist (acc.val ++ rest) := by
  intro rest
  induction rest with
  | nil =>
    intro i acc out none' run
    rw [scalar.credit.wakeups_loop.eq_def] at run
    have done : ¬i < Slice.len waits := by
      have := List.drop_eq_nil_iff.mp none'
      simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
    rw [if_neg done] at run
    cases same run; simp
  | cons t rest ih =>
    intro i acc out some' run
    rw [scalar.credit.wakeups_loop.eq_def] at run
    have at' : waits.val[i.val]? = some t := by
      have := congrArg (·[0]?) some'
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    have more : i < Slice.len waits := by
      have := (List.getElem?_eq_some_iff.mp at').1
      simp only [UScalar.lt_equiv, Slice.len_val]; simpa only [Slice.length] using this
    rw [if_pos more] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain rfl : p = t := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, at'] at read
      exact (same read).symm
    obtain ⟨position, cls⟩ := p
    obtain ⟨g, _, run⟩ := bound run
    obtain ⟨units, _, run⟩ := bound run
    cases units with
    | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok units =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨acc1, put, run⟩ := bound run
    obtain ⟨j, inc, run⟩ := bound run
    have all := ih (by rw [next_place inc, ← List.drop_drop, some']; rfl) run
    split at put
    · rw [DispatchProof.Route.pushed put, List.append_assoc] at all; exact all
    · cases same put
      exact all.trans ((List.Sublist.refl _).append (List.sublist_cons_self _ _))

private theorem compared (a b : Usize × Usize) : (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp a b =
    ok ((compare a.1.val b.1.val).then (compare a.2.val b.2.val)) := by
  simp only [Pair.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp, bind_ok]
  cases compare a.1.val b.1.val <;> rfl

private theorem insert_order {x : Usize × Usize} : ∀ {l r : List (Usize × Usize)},
    Sorted.insert (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp x l = ok r →
      l.Pairwise (fun a b => a.1.val ≤ b.1.val) → r.Pairwise fun a b => a.1.val ≤ b.1.val
  | [], r, run, _ => by cases same run; exact List.pairwise_singleton _ _
  | y :: rest, r, run, order => by
    have perm := insert_perm run
    unfold Sorted.insert at run
    rw [compared, bind_ok] at run
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    have behind : y.1.val ≤ x.1.val → (do
        let tail ← Sorted.insert (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp x rest
        ok (y :: tail)) = ok r → r.Pairwise fun a b => a.1.val ≤ b.1.val := by
      intro low run
      obtain ⟨tail, insert, run⟩ := bound run
      cases same run
      refine List.pairwise_cons.mpr ⟨fun e mem => ?_, insert_order insert order⟩
      rcases List.mem_cons.mp ((insert_perm insert).mem_iff.mp mem) with rfl | mem
      exacts [low, first e mem]
    cases one : compare x.1.val y.1.val <;> rw [one] at run
    case lt =>
      cases same run
      have less := Nat.compare_eq_lt.mp one
      exact List.pairwise_cons.mpr ⟨fun e mem => (List.mem_cons.mp mem).elim (fun h => h ▸ less.le) fun h => less.le.trans (first e h),
        List.pairwise_cons.mpr ⟨first, order⟩⟩
    case eq =>
      have eq := Nat.compare_eq_eq.mp one
      simp only [Ordering.then] at run
      split at run
      · cases same run
        exact List.pairwise_cons.mpr ⟨fun e mem => (List.mem_cons.mp mem).elim (fun h => h ▸ eq.le) fun h => eq.le.trans (first e h),
          List.pairwise_cons.mpr ⟨first, order⟩⟩
      · exact behind eq.ge run
    case gt => exact behind (Nat.compare_eq_gt.mp one).le run

private theorem of_order : ∀ {l done r : List (Usize × Usize)},
    Sorted.of (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp done l = ok r →
      done.Pairwise (fun a b => a.1.val ≤ b.1.val) → r.Pairwise fun a b => a.1.val ≤ b.1.val
  | [], done, r, run, order => by cases same run; exact order
  | x :: rest, done, r, run, order => by
    unfold Sorted.of at run
    obtain ⟨next, insert, run⟩ := bound run
    exact of_order run (insert_order insert order)

/-- **The pairs that a credit return starts again are in the order of their places**, if each of them waits in one set only. -/
theorem Unparks.ascends {node : event.NodeId} {credit : image.CreditEgressState}
    {parked left : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize}
    {gens : stage_index.ProbedTable image.FlowGeneratorState} {pairs : Option roce_selective.HostSelectiveRoceState}
    {positions : alloc.vec.Vec Usize} (step : Unparks node credit parked gens pairs positions left)
    (order : ∀ w ∈ parked.val, (members w).Pairwise (· < ·))
    (single : ∀ p ∈ positions.val, ∀ (c c' : Nat) w w', parked.val[c]? = some w → parked.val[c']? = some w' → p ∈ w.entries →
      p ∈ w'.entries → c = c') : positions.val.Pairwise fun a b => a.val < b.val := by
  obtain ⟨waits, able, sorted, enumerate, wakes, sort, take⟩ := step
  unfold scalar.credit.wakeups at wakes
  obtain ⟨r, loop, wakes⟩ := bound wakes
  cases same wakes
  have list : (alloc.vec.Vec.deref waits).val = waits.val := by simp [alloc.vec.Vec.deref]
  have less : able.val.Sublist waits.val := by simpa [list] using able_sublist _ rfl loop
  have perm := sorted_perm sort
  simp only [alloc.vec.Vec.deref_mut] at perm take
  have all := taken_all (i := 0#usize) _ rfl take
  have which : positions.val = sorted.val.map (·.1) := by
    rw [all]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.with_capacity]; rfl
  have once : sorted.val.Nodup := perm.nodup_iff.mpr ((parked_once order enumerate).sublist less)
  have rising : sorted.val.Pairwise fun a b => a.1.val ≤ b.1.val := by
    unfold core.slice.Slice.sort_unstable at sort
    obtain ⟨l, sort, cut⟩ := bound sort
    have order := of_order sort .nil
    unfold sliceOf at cut
    split at cut
    · cases same cut; simpa using order
    · simp at cut
  have waiting := parked_all enumerate
  rw [which] at single ⊢
  refine List.pairwise_map.mpr ((rising.and once).imp_of_mem fun {a b} ina inb ⟨le, ne⟩ => Nat.lt_of_le_of_ne le fun eq => ne ?_)
  obtain ⟨w, at1, mem1⟩ := (waiting a).mp (less.subset (perm.mem_iff.mp ina))
  obtain ⟨w', at2, mem2⟩ := (waiting b).mp (less.subset (perm.mem_iff.mp inb))
  have eq := UScalar.eq_of_val_eq eq
  exact Prod.ext eq (UScalar.eq_of_val_eq (single a.1 (List.mem_map_of_mem ina) _ _ w w' at1 at2 mem1 (eq ▸ mem2)))

end DispatchProof.HostArm
