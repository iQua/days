import Proof.Round.End.Loops
import Proof.Dispatch.Contracts
import Proof.Fel.Collect

/-! # The sort of the standard library

`sort_unstable_by_key` returns the same elements in an order in which the keys never decrease (`by_key`). The library model starts from an unknown order, so nothing is known about
two elements with one key. The sorts of Days meet the contracts of the earlier proofs: `Sorts` for the pending events, and `Orders` for a packet table. `sort_packets` also drops the copies. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at)

section
variable {T : Type} {cmp : T → T → Result Ordering} {le : T → T → Prop} (reads : ∀ a b, ∃ o, cmp a b = ok o ∧ (o = .lt → le a b) ∧ (o ≠ .lt → le b a))
  (trans : ∀ {a b c}, le a b → le b c → le a c)

include reads trans

private theorem inserts (x : T) : ∀ l : List T, l.Pairwise le → ∃ r, Sorted.insert cmp x l = ok r ∧ r.Perm (x :: l) ∧ r.Pairwise le
  | [], _ => ⟨[x], rfl, .refl _, List.pairwise_singleton ..⟩
  | y :: l, order => by
    obtain ⟨o, run, lt, ge⟩ := reads x y
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp order
    rw [Sorted.insert, run]
    by_cases is : o = .lt
    · subst is
      refine ⟨x :: y :: l, by rw [bind_ok], .refl _, List.pairwise_cons.mpr ⟨fun b mem => ?_, order⟩⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact lt rfl
      · exact trans (lt rfl) (before b mem)
    · obtain ⟨r, more, perm, sorted⟩ := inserts x l rest
      refine ⟨y :: r, ?_, (perm.cons y).trans (.swap ..), List.pairwise_cons.mpr ⟨fun b mem => ?_, sorted⟩⟩
      · cases o <;> simp_all
      · rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | mem
        · exact ge is
        · exact before b mem

theorem sorted_of : ∀ l done : List T, done.Pairwise le → ∃ r, Sorted.of cmp done l = ok r ∧ r.Perm (done ++ l) ∧ r.Pairwise le
  | [], done, order => ⟨done, by rw [Sorted.of], by simp, order⟩
  | x :: l, done, order => by
    obtain ⟨m, run, perm, order⟩ := inserts reads trans x done order
    obtain ⟨r, run', perm', order⟩ := sorted_of l m order
    exact ⟨r, by rw [Sorted.of, run, bind_ok]; exact run', perm'.trans ((perm.append_right l).trans List.perm_middle.symm), order⟩

end

variable {T K F : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} {f : F} {k : T → K} {le : K → K → Prop}

/-- **What `sort_unstable_by_key` returns**, if the closure `key` reads the key `k` of an element, and `ord` compares by `le`. -/
theorem by_key (keys : ∀ x, key.call_mut f x = ok (k x, f)) (reads : ∀ a b, ∃ o, ord.cmp a b = ok o ∧ (o = .lt → le a b) ∧ (o ≠ .lt → le b a))
    (trans : ∀ {a b c}, le a b → le b c → le a c) (s : Slice T) :
    ∃ t, core.slice.Slice.sort_unstable_by_key key ord s f = ok t ∧ t.val.Perm s.val ∧ t.val.Pairwise fun a b => le (k a) (k b) := by
  have pairs : ∀ l : List T, Sorted.keyed key.call_mut f l = ok (l.map fun x => (k x, x)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [Sorted.keyed, keys, bind_ok]; simp only [Std.uncurry_apply_pair, ih, bind_ok, List.map_cons]
  obtain ⟨r, run, perm, order⟩ := sorted_of (cmp := fun a b : K × T => ord.cmp a.1 b.1) (le := fun a b => le a.1 b.1) (fun a b => reads a.1 b.1) trans
    (Sorted.shuffled (s.val.map fun x => (k x, x))).val [] .nil
  have perm : r.Perm (s.val.map fun x => (k x, x)) := (by simpa using perm : r.Perm _).trans (Sorted.shuffled _).property
  have same : (r.map (·.2)).Perm s.val := (perm.map _).trans (.of_eq (by simp [Function.comp_def]))
  have fits : (r.map (·.2)).length ≤ Usize.max := by rw [same.length_eq]; exact s.property
  refine ⟨.from (r.map (·.2)) fits, ?_, by rw [Slice.from_val]; exact same, ?_⟩
  · rw [core.slice.Slice.sort_unstable_by_key, pairs, bind_ok]
    simp only [run, bind_ok, sliceOf, dite_eq_left fits]
  · rw [Slice.from_val]
    refine List.pairwise_map.mpr (order.imp_of_mem fun {a b} ma mb is => ?_)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp ma)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mb)
    exact is

/-! ## The pending events -/

theorem keys_compared (a b : event.EventKey) :
    ∃ o, event.EventKey.Insts.CoreCmpOrd.cmp a b = ok o ∧ (o = .lt → EventProof.key a ≤ EventProof.key b) ∧ (o ≠ .lt → EventProof.key b ≤ EventProof.key a) := by
  refine ⟨_, EventProof.cmp_refines a b, fun is => ?_, fun is => ?_⟩
  · split at is
    · exact DaysExecutor.EventKey.lt_implies_le ‹_›
    · split at is <;> cases is
  · split at is
    · exact absurd rfl is
    · split at is
      · rename_i eq; rw [eq]; exact DaysExecutor.EventKey.le_refl _
      · rename_i no other
        exact DaysExecutor.EventKey.lt_implies_le ((DaysExecutor.EventKey.lt_trichotomy _ _).resolve_left no |>.resolve_left other)

/-- **The shipped sort of the pending events meets its contract.** -/
theorem events_sorts : FelProof.Live.Sorts fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent () := fun v => by
  obtain ⟨t, run, perm, order⟩ := by_key (key := fel.sort_by_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0EventEventKey) (ord := event.EventKey.Insts.CoreCmpOrd) (f := ())
    (k := (·.key)) (le := fun a b => EventProof.key a ≤ EventProof.key b) (fun _ => rfl) keys_compared DaysExecutor.EventKey.le_trans v.slice
  exact ⟨⟨t⟩, by
    simp only [fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent.call_once, fel.sort_by_key,
      lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, run], perm, order⟩

/-! ## The packets -/

section
variable {V : Type} {pay : V → event.PayloadId}

private theorem ids (a b : event.PayloadId) : ∃ o, event.PayloadId.Insts.CoreCmpOrd.cmp a b = ok o ∧ (o = .lt → a.val ≤ b.val) ∧ (o ≠ .lt → b.val ≤ a.val) :=
  ⟨_, DispatchProof.Library.compared a b, fun is => (Nat.compare_eq_lt.mp is).le, fun is => Nat.not_lt.mp fun lt => is (Nat.compare_eq_lt.mpr lt)⟩

/-- **The shipped sort of a packet table.** -/
theorem by_payload {R : packet_store.Resident V} (reads : ∀ v, R.payload v = ok (pay v)) {v out : alloc.vec.Vec V} (run : packet_store.sort_by_payload R v = ok out) :
    out.val.Perm v.val ∧ out.val.Pairwise fun a b => (pay a).val ≤ (pay b).val := by
  obtain ⟨t, sorts, perm, order⟩ := by_key (key := packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId R) (ord := event.PayloadId.Insts.CoreCmpOrd) (f := ())
    (k := pay) (le := fun a b => a.val ≤ b.val) (fun x => by
      simp only [packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId.call_mut, reads, bind_ok]) ids Nat.le_trans v.slice
  simp only [packet_store.sort_by_payload, lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, sorts] at run
  cases same run
  exact ⟨perm, order⟩

/-! ## `sort_packets` -/

/-- The loop of `distinct`. The first `count` places hold one entry of each packet among the first `i`, and the places from `i` on are still those of `s`. -/
private theorem distinct_loop {R : packet_store.Resident V} {E : core.cmp.PartialEq V V} (reads : ∀ v, R.payload v = ok (pay v)) (equal : ∀ a b, E.ne a b = ok false → a = b)
    {s : List V} (order : s.Pairwise fun a b => (pay a).val ≤ (pay b).val) (n : Nat) :
    ∀ {held t : Slice V} {count i k : Usize}, s.length - i.val = n → held.val.length = s.length → count.val ≤ i.val → i.val ≤ s.length → held.val.drop i.val = s.drop i.val →
      ((held.val.take count.val).map fun v => (pay v).val).Pairwise (· < ·) → (∀ v, v ∈ held.val.take count.val ↔ v ∈ s.take i.val) → (0 < i.val → 0 < count.val) →
      cpu.end.distinct_loop R E held count i = ok (.Ok k, t) →
      ((t.val.take k.val).map fun v => (pay v).val).Pairwise (· < ·) ∧ ∀ v, v ∈ t.val.take k.val ↔ v ∈ s := by
  induction n with
  | zero =>
    intro held t count i k size long low high _ strict known _ run
    rw [cpu.end.distinct_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    cases same run
    rw [show i.val = s.length by omega, List.take_length] at known
    exact ⟨strict, known⟩
  | succ n ih =>
    intro held t count i k size long low high rest strict known some' run
    have inside : i.val < s.length := by omega
    have inside' : i.val < held.val.length := by omega
    rw [cpu.end.distinct_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    obtain ⟨a, read, run⟩ := bound run
    have here := slice_at read
    have there : s[i.val]? = some a := by
      have := congrArg (·[0]?) rest
      simpa [List.getElem?_drop, here] using this.symm
    have grown : ∀ v, v ∈ s.take (i.val + 1) ↔ v ∈ s.take i.val ∨ v = a := fun v => by
      rw [List.take_add_one, there]; simp
    -- the entry `a` goes to the place `count`
    have moves : ∀ {held' : Slice V} {count' j : Usize}, Slice.update held count a = ok held' → count + 1#usize = ok count' → i + 1#usize = ok j →
        (∀ v ∈ held.val.take count.val, (pay v).val < (pay a).val) → cpu.end.distinct_loop R E held' count' j = ok (.Ok k, t) →
        ((t.val.take k.val).map fun v => (pay v).val).Pairwise (· < ·) ∧ ∀ v, v ∈ t.val.take k.val ↔ v ∈ s := by
      intro held' count' j put one two before run
      have one := (next one).symm
      have two := (next two).symm
      have is : held'.val = held.val.set count.val a := by
        obtain ⟨u, put', eq⟩ := Protocols.success (Slice.update_spec held count a (by simp only [Slice.length]; omega))
        cases same (put.symm.trans put')
        rw [eq]; simp
      have front : held'.val.take count'.val = held.val.take count.val ++ [a] := by
        rw [is, ← one, List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self (by omega)]; rfl
      refine ih (by omega) (by rw [is, List.length_set, long]) (by omega) (by omega) ?_ ?_ ?_ (fun _ => by omega) run
      · rw [is, List.drop_set_of_lt (by omega), ← two, ← List.drop_drop, rest, List.drop_drop]
      · rw [front, List.map_append, List.map_singleton]
        refine List.pairwise_append.mpr ⟨strict, List.pairwise_singleton .., fun x mem y mem' => ?_⟩
        obtain ⟨v, inside', rfl⟩ := List.mem_map.mp mem
        cases List.mem_singleton.mp mem'
        exact before v inside'
      · intro v
        rw [front, ← two, grown, List.mem_append, List.mem_singleton, known]
    by_cases zero : count = 0#usize
    · rw [ite_eq_left zero] at run
      obtain ⟨held', put, run⟩ := bound run
      obtain ⟨count', one, run⟩ := bound run
      obtain ⟨j, two, run⟩ := bound run
      exact moves put one two (fun v mem => by rw [zero] at mem; simp at mem) run
    rw [ite_eq_right zero] at run
    have pos : 0 < count.val := Nat.pos_of_ne_zero fun eq => zero (UScalar.eq_of_val_eq eq)
    obtain ⟨p, back, run⟩ := bound run
    have back : p.val + 1 = count.val := by
      obtain ⟨u, back', eq, _⟩ := Protocols.success (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
      cases same (back.symm.trans back')
      scalar_tac
    obtain ⟨b, read', run⟩ := bound run
    have last := slice_at read'
    simp only [reads, bind_ok] at run
    have mem' : b ∈ held.val.take count.val := List.mem_of_getElem? (i := p.val) (by rw [List.getElem?_take_of_lt (by omega)]; exact last)
    -- each entry in front is `b` or before it
    have most : ∀ v ∈ held.val.take count.val, v = b ∨ (pay v).val < (pay b).val := fun v mem => by
      obtain ⟨m, at'⟩ := List.mem_iff_getElem?.mp mem
      have low' := (List.getElem?_eq_some_iff.mp at').1
      rw [List.length_take] at low'
      rcases Nat.lt_or_eq_of_le (show m ≤ p.val by omega) with before | rfl
      · refine .inr ?_
        have := List.pairwise_iff_getElem.mp strict m p.val (by simp; omega) (by simp; omega) before
        rw [List.getElem?_take_of_lt (by omega)] at at'
        obtain ⟨_, e₁⟩ := List.getElem?_eq_some_iff.mp at'
        obtain ⟨_, e₂⟩ := List.getElem?_eq_some_iff.mp last
        simp only [List.getElem_map, List.getElem_take, e₁, e₂] at this
        exact this
      · refine .inl ?_
        rw [List.getElem?_take_of_lt (by omega), last] at at'
        exact (Option.some.inj at').symm
    have le : (pay b).val ≤ (pay a).val := by
      obtain ⟨m, at'⟩ := List.mem_iff_getElem?.mp ((known b).mp mem')
      have low' := (List.getElem?_eq_some_iff.mp at').1
      rw [List.length_take] at low'
      rw [List.getElem?_take_of_lt (by omega)] at at'
      obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp at'
      obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp there
      have := List.pairwise_iff_getElem.mp order m i.val h₁ h₂ (by omega)
      rwa [e₁, e₂] at this
    have ne : core.cmp.PartialEq.ne.trait_default event.PayloadId.Insts.CoreCmpPartialEqPayloadId (pay b) (pay a) = ok (decide (pay b ≠ pay a)) := by
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
      exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩
    rw [ne, bind_ok] at run
    by_cases other : pay b ≠ pay a
    · rw [ite_eq_left (by simpa using other)] at run
      obtain ⟨held', put, run⟩ := bound run
      obtain ⟨count', one, run⟩ := bound run
      obtain ⟨j, two, run⟩ := bound run
      have lt : (pay b).val < (pay a).val := Nat.lt_of_le_of_ne le fun eq => other (UScalar.eq_of_val_eq eq)
      exact moves put one two (fun v mem => (most v mem).elim (fun eq => eq ▸ lt) fun less => less.trans lt) run
    · rw [ite_eq_right (by simpa using other)] at run
      simp only [read', bind_ok] at run
      obtain ⟨differ, ask, run⟩ := bound run
      cases differ with
      | true => simp at run
      | false =>
        obtain rfl := equal _ _ ask
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨j, two, run⟩ := bound run
        have two := (next two).symm
        refine ih (by omega) long (by omega) (by omega) ?_ strict (fun v => ?_) (fun _ => pos) run
        · rw [← two, ← List.drop_drop, rest, List.drop_drop]
        · rw [← two, grown, known]
          exact ⟨.inl, fun h => h.elim id fun eq => eq ▸ (known b).mp mem'⟩

/-- **What `sort_packets` leaves**: one entry of each packet, in ascending order of the ids. -/
theorem sort_packets_is {R : packet_store.Resident V} {C : core.marker.Copy V} {E : core.cmp.PartialEq V V} (reads : ∀ v, R.payload v = ok (pay v)) (equal : ∀ a b, E.ne a b = ok false → a = b)
    {v out : alloc.vec.Vec V} (run : cpu.end.sort_packets R C E v = ok (.Ok (), out)) :
    (out.val.map fun v => (pay v).val).Pairwise (· < ·) ∧ ∀ a, a ∈ out.val ↔ a ∈ v.val := by
  obtain ⟨t, sorts, perm, order⟩ := by_key (key := cpu.end.sort_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1TPayloadId R C E) (ord := event.PayloadId.Insts.CoreCmpOrd) (f := ())
    (k := pay) (le := fun a b => a.val ≤ b.val) (fun x => by
      simp only [cpu.end.sort_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1TPayloadId.call_mut, reads, bind_ok]) ids Nat.le_trans v.slice
  simp only [cpu.end.sort_packets, lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, sorts] at run
  obtain ⟨⟨r, u⟩, cut, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok k =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.uncurry_apply_pair, alloc.vec.Vec.truncate] at run
    cases same run
    obtain ⟨strict, all⟩ := distinct_loop reads equal order _ rfl rfl (Nat.le_refl _) (Nat.zero_le _) rfl (by simp) (by simp) (fun h => h) cut
    have is (h) : (⟨Slice.from (u.val.take k.val) h⟩ : alloc.vec.Vec V).val = u.val.take k.val := Slice.from_val _ _
    refine ⟨?_, fun a => ?_⟩
    · exact (is _).symm ▸ strict
    · exact (is _).symm ▸ (all a).trans perm.mem_iff

end

end EndCode
