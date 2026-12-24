import Proof.Round.Setup.Lists
import Proof.Round.Threads.Histories

/-! # The processes are dealt to the workers

`deal` gives each process of the loader to one worker, and `locate` writes the table with the worker and the place of each process ([start.rs](../../../../executor/src/cpu/start.rs)). `dealt_run` says what
both return: each process is in the list of exactly one worker, and `owner_of` names this worker and the place in its list. It holds for any loads, any number of workers, and any order that the sort
gives to processes with equal keys. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at)

universe u
variable {α : Type}

/-! ## The sort -/

private theorem insert_perm {cmp : α → α → Result Ordering} {x : α} : ∀ {l r : List α}, Sorted.insert cmp x l = ok r → r.Perm (x :: l)
  | [], r, run => by cases same run; exact .refl _
  | y :: rest, r, run => by
    unfold Sorted.insert at run
    obtain ⟨order, _, run⟩ := bound run
    split at run
    · cases same run; exact .refl _
    · obtain ⟨tail, insert, run⟩ := bound run
      cases same run
      exact ((insert_perm insert).cons y).trans (.swap x y rest)

private theorem of_perm {cmp : α → α → Result Ordering} : ∀ {l done r : List α}, Sorted.of cmp done l = ok r → r.Perm (done ++ l)
  | [], done, r, run => by cases same run; simp
  | x :: rest, done, r, run => by
    unfold Sorted.of at run
    obtain ⟨next, insert, run⟩ := bound run
    exact (of_perm run).trans (((insert_perm insert).append_right rest).trans List.perm_middle.symm)

private theorem keyed_run {K C : Type} {key : C → α → Result (K × C)} : ∀ {l : List α} {f : C} {pairs}, Sorted.keyed key f l = ok pairs → pairs.map (·.2) = l
  | [], _, _, run => by cases same run; rfl
  | x :: rest, f, pairs, run => by
    unfold Sorted.keyed at run
    obtain ⟨⟨k, f'⟩, _, run⟩ := bound run
    obtain ⟨tail, more, run⟩ := bound run
    cases same run
    rw [List.map_cons, keyed_run more]

/-- **A sort by a key returns the same elements** in another order. -/
theorem sorted_by_key {K C : Type} {key : core.ops.function.FnMut C α K} {ord : core.cmp.Ord K} {s r : Slice α} {f : C}
    (run : core.slice.Slice.sort_unstable_by_key key ord s f = ok r) : r.val.Perm s.val := by
  unfold core.slice.Slice.sort_unstable_by_key at run
  obtain ⟨pairs, keyed, run⟩ := bound run
  obtain ⟨sorted, sort, run⟩ := bound run
  unfold sliceOf at run
  split at run
  · cases same run
    rw [Slice.from_val, ← keyed_run keyed]
    have := (of_perm sort).trans (.of_eq (List.nil_append _)) |>.trans (Sorted.shuffled pairs).property
    exact this.map _
  · simp at run

/-! ## The lists of the workers -/

/-- The elements of all lists, one list after the other. -/
abbrev flat (owned : List (alloc.vec.Vec α)) : List α := owned.flatMap (·.val)

private theorem nothing_run {workers : Usize} {v : alloc.vec.Vec (alloc.vec.Vec α)} (run : cpu.start.nothing_owned α workers = ok v) :
    v.val = List.replicate workers.val (alloc.vec.Vec.new α) := by
  have loop : ∀ (n : Nat) {v o : alloc.vec.Vec (alloc.vec.Vec α)}, workers.val - v.val.length = n → v.val.length ≤ workers.val → v.val = List.replicate v.val.length (alloc.vec.Vec.new α) →
      cpu.start.nothing_owned_loop workers v = ok o → o.val = List.replicate workers.val (alloc.vec.Vec.new α) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro v o left le all run
      rw [cpu.start.nothing_owned_loop] at run
      split at run
      · rename_i more
        have more : v.val.length < workers.val := by simpa using more
        obtain ⟨w, push, run⟩ := bound run
        have grown := pushed push
        have long : w.val.length = v.val.length + 1 := by simp [grown]
        exact ih _ (by omega) rfl (by omega) (by rw [long, grown, List.replicate_succ', ← all]) run
      · rename_i full
        have full : workers.val ≤ v.val.length := by simpa using full
        cases same run
        rw [← Nat.le_antisymm le full]; exact all
  exact loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) run

private theorem next_run {it it' : alloc.vec.into_iter.IntoIter α} {o : Option α} (run : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o, it')) :
    (it.val = [] ∧ o = none) ∨ ∃ x, o = some x ∧ it.val = x :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at run
  split at run
  · next none' => cases same run; exact .inl ⟨none', rfl⟩
  · next x rest eq => cases same run; refine .inr ⟨x, rfl, eq.trans ?_⟩; simp

/-- One more element at the end of one list. -/
private theorem flat_set : ∀ {owned : List (alloc.vec.Vec α)} {k : Nat} {v w : alloc.vec.Vec α} {x : α}, owned[k]? = some v → w.val = v.val ++ [x] → (flat (owned.set k w)).Perm (flat owned ++ [x])
  | [], _, _, _, _, at', _ => by simp at at'
  | a :: rest, 0, v, w, x, at', eq => by
    cases (show a = v by simpa using at')
    simp only [flat, List.set_cons_zero, List.flatMap_cons, eq, List.append_assoc]
    exact (List.perm_append_comm).append_left _
  | a :: rest, k + 1, v, w, x, at', eq => by
    simp only [flat, List.set_cons_succ, List.flatMap_cons, List.append_assoc]
    exact (flat_set (by simpa using at') eq).append_left _

variable {I : cpu.start.Placed α}

private theorem deal_all_loop_run : ∀ (l : List α) {it : alloc.vec.into_iter.IntoIter α} {loads : Option (Slice U128)} {owned r : Slice (alloc.vec.Vec α)} {busy : alloc.vec.Vec U128}, it.val = l →
    cpu.start.deal_all_loop I it loads owned busy = ok r → r.val.length = owned.val.length ∧ (flat r.val).Perm (flat owned.val ++ l) := by
  intro l
  induction l with
  | nil =>
    intro it loads owned r busy rest run
    rw [cpu.start.deal_all_loop] at run
    obtain ⟨⟨o, it'⟩, step, run⟩ := bound run
    rcases next_run step with ⟨_, rfl⟩ | ⟨x, rfl, eq⟩
    · cases same run; exact ⟨rfl, by simp⟩
    · rw [rest] at eq; cases eq
  | cons y l ih =>
    intro it loads owned r busy rest run
    rw [cpu.start.deal_all_loop] at run
    obtain ⟨⟨o, it'⟩, step, run⟩ := bound run
    rcases next_run step with ⟨none', _⟩ | ⟨x, rfl, eq⟩
    · rw [rest] at none'; cases none'
    obtain ⟨rfl, rfl⟩ := List.cons.inj (rest.symm.trans eq)
    obtain ⟨⟨slot, id⟩, _, run⟩ := bound run
    obtain ⟨⟨busy', worker⟩, _, run⟩ := bound run
    obtain ⟨⟨v, back⟩, borrow, run⟩ := bound run
    obtain ⟨w, push, run⟩ := bound run
    obtain ⟨at', put⟩ := lent borrow
    obtain ⟨long, perm⟩ := ih rfl run
    rw [put] at long perm
    refine ⟨by rw [long, List.length_set], perm.trans ?_⟩
    have := (flat_set at' (pushed push)).append_right it'.val
    rwa [List.append_assoc] at this

/-- **`deal` gives each process to one worker**: there is one list for each worker, and the lists together have the processes, each once. -/
theorem deal_run {lps : alloc.vec.Vec α} {loads : Option (Slice U128)} {workers : Usize} {owned : alloc.vec.Vec (alloc.vec.Vec α)} (run : cpu.start.deal I lps loads workers = ok owned) :
    owned.val.length = workers.val ∧ (flat owned.val).Perm lps.val := by
  unfold cpu.start.deal at run
  obtain ⟨lps1, order, run⟩ := bound run
  have moved : lps1.val.Perm lps.val := by
    cases loads with
    | none => cases same order; exact .refl _
    | some loads =>
      obtain ⟨⟨s, back⟩, borrow, order⟩ := bound order
      cases same borrow
      obtain ⟨s1, sort, order⟩ := bound order
      cases same order
      exact sorted_by_key sort
  obtain ⟨empty, make, run⟩ := bound run
  have empty' := nothing_run make
  have none' : flat empty.val = [] := by simp [flat, empty', List.flatMap_replicate, alloc.vec.Vec.new]
  split at run
  · next one =>
    obtain ⟨⟨a, back⟩, borrow, run⟩ := bound run
    cases same run
    obtain ⟨_, put⟩ := lent_vec borrow
    have single : workers.val = 1 := by rw [one]; rfl
    rw [put, empty', single]
    exact ⟨rfl, by simpa [flat] using moved⟩
  · obtain ⟨⟨s, back⟩, borrow, run⟩ := bound run
    cases same borrow
    obtain ⟨s1, all, run⟩ := bound run
    cases same run
    unfold cpu.start.deal_all at all
    obtain ⟨busy, _, all⟩ := bound all
    obtain ⟨it, into, all⟩ := bound all
    cases same into
    obtain ⟨long, perm⟩ := deal_all_loop_run _ rfl all
    change _ = empty.val.length at long
    change List.Perm _ (flat empty.val ++ _) at perm
    rw [none', List.nil_append] at perm
    exact ⟨long.trans (by rw [empty', List.length_replicate]), perm.trans moved⟩

/-! ## The table of the places -/

/-- The table has worker `w` and place `s` for the process in slot `k`. -/
def At (t : cpu.StaticPlacement) (k w s : Nat) : Prop :=
  (∃ a, t.owner_workers.val[k]? = some a ∧ a.val = w) ∧ ∃ b, t.owner_slots.val[k]? = some b ∧ b.val = s

/-- The tables `t` and `t'` agree in every slot outside of `slots`. -/
def Leaves (slots : List Nat) (t t' : cpu.StaticPlacement) : Prop :=
  ∀ k, k ∉ slots → t'.owner_workers.val[k]? = t.owner_workers.val[k]? ∧ t'.owner_slots.val[k]? = t.owner_slots.val[k]?

variable {slot : α → Usize} {id : α → event.NodeId}

/-- `locate_worker` writes the places of the processes of one worker. -/
private theorem locate_worker_run (node : ∀ x, I.node x = ok (slot x, id x)) {w : Usize} {v : Slice α} : ∀ (n : Nat) {t t' : cpu.StaticPlacement} {i : Usize}, v.val.length - i.val = n →
    ((v.val.drop i.val).map fun x => (slot x).val).Nodup → cpu.start.locate_worker_loop I w v t i = ok (.Ok (), t') →
    Leaves ((v.val.drop i.val).map fun x => (slot x).val) t t' ∧ ∀ s, i.val ≤ s → ∀ x, v.val[s]? = some x → At t' (slot x).val w.val s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro t t' i left once run
    rw [cpu.start.locate_worker_loop] at run
    split at run
    swap
    · rename_i done
      have done : v.val.length ≤ i.val := by simpa using done
      cases same run
      exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun s le x at' => absurd (List.getElem?_eq_some_iff.mp at').1 (by omega)⟩
    obtain ⟨x, read, run⟩ := bound run
    have here := slice_at read
    have low := (List.getElem?_eq_some_iff.mp here).1
    rw [node] at run
    obtain ⟨⟨k, m⟩, is, run⟩ := bound run
    cases same is
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · cases same run
    obtain ⟨⟨a, back⟩, borrow, run⟩ := bound run
    obtain ⟨⟨b, back'⟩, borrow', run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    obtain ⟨had, put⟩ := lent_vec borrow
    obtain ⟨had', put'⟩ := lent_vec borrow'
    have rest : v.val.drop i.val = x :: v.val.drop j.val := by rw [step, List.drop_eq_getElem_cons low, (List.getElem?_eq_some_iff.mp here).2]
    rw [rest, List.map_cons, List.nodup_cons] at once
    obtain ⟨leaves, places⟩ := ih _ (by omega) rfl once.2 run
    refine ⟨fun q other => ?_, fun s le y at' => ?_⟩
    · rw [rest, List.map_cons, List.mem_cons, not_or] at other
      obtain ⟨one, two⟩ := leaves q other.2
      rw [one, two, put, put', List.getElem?_set_ne (Ne.symm other.1), List.getElem?_set_ne (Ne.symm other.1)]
      exact ⟨rfl, rfl⟩
    · rcases Nat.lt_or_ge i.val s with more | same'
      · exact places s (by omega) y at'
      · obtain rfl : i.val = s := by omega
        obtain rfl := Option.some.inj (here.symm.trans at')
        obtain ⟨one, two⟩ := leaves _ once.1
        rw [At, one, two, put, put', List.getElem?_set_self (List.getElem?_eq_some_iff.mp had).1, List.getElem?_set_self (List.getElem?_eq_some_iff.mp had').1]
        exact ⟨⟨_, rfl, rfl⟩, _, rfl, rfl⟩

/-- **`locate` writes the worker and the place of each process.** -/
theorem locate_run (node : ∀ x, I.node x = ok (slot x, id x)) {owned : Slice (alloc.vec.Vec α)} {count : Usize} {foreign : Bool} {p : cpu.StaticPlacement}
    (once : ((flat owned.val).map fun x => (slot x).val).Nodup) (run : cpu.start.locate I owned count foreign = ok (.Ok p)) :
    ∀ (w : Nat) v, owned.val[w]? = some v → ∀ (s : Nat) x, v.val[s]? = some x → At p (slot x).val w s := by
  have loop : ∀ (n : Nat) {t : cpu.StaticPlacement} {i : Usize}, owned.val.length - i.val = n → ((flat (owned.val.drop i.val)).map fun x => (slot x).val).Nodup →
      cpu.start.locate_loop I owned t i = ok (.Ok p) →
      Leaves ((flat (owned.val.drop i.val)).map fun x => (slot x).val) t p ∧ ∀ w, i.val ≤ w → ∀ v, owned.val[w]? = some v → ∀ (s : Nat) x, v.val[s]? = some x → At p (slot x).val w s := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro t i left once run
      rw [cpu.start.locate_loop] at run
      split at run
      swap
      · rename_i done
        have done : owned.val.length ≤ i.val := by simpa using done
        obtain ⟨b, _, run⟩ := bound run
        cases b <;> cases same run
        exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun w le v at' => absurd (List.getElem?_eq_some_iff.mp at').1 (by omega)⟩
      obtain ⟨v, read, run⟩ := bound run
      have here := slice_at read
      have low := (List.getElem?_eq_some_iff.mp here).1
      obtain ⟨⟨r, t1⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases DispatchProof.Start.carried branch with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      have rest : owned.val.drop i.val = v :: owned.val.drop j.val := by rw [step, List.drop_eq_getElem_cons low, (List.getElem?_eq_some_iff.mp here).2]
      rw [rest, flat, List.flatMap_cons, List.map_append, List.nodup_append] at once
      obtain ⟨mine, others, apart⟩ := once
      obtain ⟨leaves, places⟩ := ih _ (by omega) rfl others run
      obtain ⟨leaves', places'⟩ := locate_worker_run node _ rfl (by simpa using mine) one
      simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, show v.deref.val = v.val by simp] at leaves' places'
      refine ⟨fun q other => ?_, fun w le v' at' s x is => ?_⟩
      · rw [rest, flat, List.flatMap_cons, List.map_append, List.mem_append, not_or] at other
        obtain ⟨a, b⟩ := leaves q other.2
        obtain ⟨a', b'⟩ := leaves' q other.1
        exact ⟨a.trans a', b.trans b'⟩
      · rcases Nat.lt_or_ge i.val w with more | same'
        · exact places w (by omega) v' at' s x is
        · obtain rfl : i.val = w := by omega
          obtain rfl := Option.some.inj (here.symm.trans at')
          obtain ⟨a, b⟩ := leaves (slot x).val fun mem => apart _ (List.mem_map_of_mem (f := fun x => (slot x).val) (List.mem_of_getElem? is)) _ mem rfl
          have := places' s (Nat.zero_le _) x is
          rwa [At, ← a, ← b] at this
  unfold cpu.start.locate at run
  obtain ⟨⟨no, no'⟩, _, run⟩ := bound run
  obtain ⟨ws, _, run⟩ := bound run
  obtain ⟨ss, _, run⟩ := bound run
  exact fun w v at' => (loop _ rfl (by simpa using once) run).2 w (Nat.zero_le _) v at'

/-- **`owner_of` reads this table.** The number of the node is the slot `k` of its process. -/
theorem owner_run {p : cpu.StaticPlacement} {n : event.NodeId} {k w s : Usize} (own : k.val = n.val) (at' : At p k.val w.val s.val) : cpu.rounds.owner_of p n = ok (.Ok (w, s)) := by
  obtain ⟨⟨a, one, eq⟩, b, two, eq'⟩ := at'
  obtain rfl := UScalar.eq_of_val_eq eq
  obtain rfl := UScalar.eq_of_val_eq eq'
  have cast : UScalar.cast .Usize n = k := by
    refine UScalar.eq_of_val_eq ?_
    rw [UScalar.cast_val_eq, ← own]
    exact Nat.mod_eq_of_lt k.hBounds
  simp [cpu.rounds.owner_of, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, cpu.StaticPlacement.locate, core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref,
    cast, one, two, core.option.Option.Insts.CoreOpsTry_traitTry.branch]

/-- **The processes are dealt to the workers.** `lps` are the processes that the loader returns: they have different slots, and the slot of a process is the number of its node. `deal` returned the lists
    `owned` for `workers` workers, and `locate` returned the table `p` for these lists. Then the lists together have each process once, and `owner_of` finds the worker of a process and its place there. -/
theorem dealt_run (node : ∀ x, I.node x = ok (slot x, id x)) {lps : alloc.vec.Vec α} (once : (lps.val.map fun x => (slot x).val).Nodup) (own : ∀ x ∈ lps.val, (slot x).val = (id x).val)
    {loads : Option (Slice U128)} {workers : Usize} {owned : alloc.vec.Vec (alloc.vec.Vec α)} (deals : cpu.start.deal I lps loads workers = ok owned)
    {count : Usize} {foreign : Bool} {p : cpu.StaticPlacement} (locates : cpu.start.locate I (alloc.vec.Vec.deref owned) count foreign = ok (.Ok p)) :
    owned.val.length = workers.val ∧ (flat owned.val).Perm lps.val ∧
      ∀ (w s : Usize) v x, owned.val[w.val]? = some v → v.val[s.val]? = some x → cpu.rounds.owner_of p (id x) = ok (.Ok (w, s)) := by
  obtain ⟨long, perm⟩ := deal_run deals
  refine ⟨long, perm, fun w s v x at' here => ?_⟩
  have mem : x ∈ lps.val := perm.subset (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? at', List.mem_of_getElem? here⟩)
  have same : (alloc.vec.Vec.deref owned).val = owned.val := by simp
  exact owner_run (own x mem) (locate_run node (by rw [same]; exact (perm.map _).nodup_iff.mpr once) locates w.val v (by rw [same]; exact at') s.val x here)

end SetupProof
