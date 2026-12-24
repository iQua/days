import Proof.Round.End.Loops

/-! # The sent segments among the packets

`with_segments` (`cpu/end.rs`) merges two sorted lists. A segment that a process still holds as a resident packet appears once, as the resident packet. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at)

abbrev Descriptor := image.PacketDescriptor

/-- In ascending order of the ids, each id once. -/
abbrev Ascending (l : List Descriptor) : Prop := l.Pairwise fun a b => a.id.val < b.id.val

/-- `w` has the packets `l`, and those of `r` whose id `l` does not have. -/
structure Merged (l r w : List Descriptor) : Prop where
  order : Ascending w
  all : ∀ v, v ∈ w ↔ v ∈ l ∨ (v ∈ r ∧ ∀ p ∈ l, p.id.val ≠ v.id.val)

variable {l r w : List Descriptor} {a b : Descriptor}

private theorem Merged.left (m : Merged l r w) (up : ∀ p ∈ l, a.id.val < p.id.val) (up' : ∀ p ∈ r, a.id.val < p.id.val) : Merged (a :: l) r (a :: w) where
  order := List.pairwise_cons.mpr ⟨fun v mem => ((m.all v).mp mem).elim (up v) fun h => up' v h.1, m.order⟩
  all v := by
    rw [List.mem_cons, m.all, List.mem_cons]
    constructor
    · rintro (rfl | mem | ⟨mem, no⟩)
      · exact .inl (.inl rfl)
      · exact .inl (.inr mem)
      · exact .inr ⟨mem, List.forall_mem_cons.mpr ⟨(up' v mem).ne, no⟩⟩
    · rintro ((rfl | mem) | ⟨mem, no⟩)
      · exact .inl rfl
      · exact .inr (.inl mem)
      · exact .inr (.inr ⟨mem, (List.forall_mem_cons.mp no).2⟩)

private theorem Merged.right (m : Merged l r w) (up : ∀ p ∈ l, a.id.val < p.id.val) (up' : ∀ p ∈ r, a.id.val < p.id.val) : Merged l (a :: r) (a :: w) where
  order := List.pairwise_cons.mpr ⟨fun v mem => ((m.all v).mp mem).elim (up v) fun h => up' v h.1, m.order⟩
  all v := by
    rw [List.mem_cons, m.all, List.mem_cons]
    constructor
    · rintro (rfl | mem | ⟨mem, no⟩)
      · exact .inr ⟨.inl rfl, fun p mem => (up p mem).ne'⟩
      · exact .inl mem
      · exact .inr ⟨.inr mem, no⟩
    · rintro (mem | ⟨rfl | mem, no⟩)
      · exact .inr (.inl mem)
      · exact .inl rfl
      · exact .inr (.inr ⟨mem, no⟩)

private theorem Merged.both (m : Merged l r w) (up : ∀ p ∈ l, a.id.val < p.id.val) (up' : ∀ p ∈ r, b.id.val < p.id.val) (one : b.id.val = a.id.val) : Merged (a :: l) (b :: r) (a :: w) where
  order := (m.left up fun p mem => one ▸ up' p mem).order
  all v := by
    rw [(m.left up fun p mem => one ▸ up' p mem).all, List.mem_cons (b := b)]
    refine or_congr Iff.rfl ⟨fun ⟨mem, no⟩ => ⟨.inr mem, no⟩, ?_⟩
    rintro ⟨rfl | mem, no⟩
    · exact absurd one.symm (no _ List.mem_cons_self)
    · exact ⟨mem, no⟩

/-- One step of the loop. -/
private theorem step {P S : Slice Descriptor} {i j i' j' : Usize} (orderP : Ascending P.val) (orderS : Ascending S.val) (low : i.val ≤ P.val.length) (low' : j.val ≤ S.val.length)
    (run : cpu.end.first_of P i S j = ok (a, i', j')) : i'.val ≤ P.val.length ∧ j'.val ≤ S.val.length ∧ i.val + j.val < i'.val + j'.val ∧
      ∀ w, Merged (P.val.drop i'.val) (S.val.drop j'.val) w → Merged (P.val.drop i.val) (S.val.drop j.val) (a :: w) := by
  -- the element at a place, and those behind it
  have split {L : Slice Descriptor} {k k' : Usize} {x : Descriptor} (order : Ascending L.val) (read : Slice.index_usize L k = ok x) (add : k + 1#usize = ok k') :
      k'.val = k.val + 1 ∧ k'.val ≤ L.val.length ∧ L.val.drop k.val = x :: L.val.drop k'.val ∧ ∀ p ∈ L.val.drop k'.val, x.id.val < p.id.val := by
    obtain ⟨inside, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
    have add := next add
    have eq : L.val.drop k.val = x :: L.val.drop k'.val := by rw [List.drop_eq_getElem_cons inside, at', add]
    refine ⟨add, by omega, eq, ?_⟩
    have := order.sublist (List.drop_sublist k.val _)
    rw [eq] at this
    exact (List.pairwise_cons.mp this).1
  unfold cpu.end.first_of at run
  dsimp only at run
  by_cases ends : j = Slice.len S
  · rw [ite_eq_left ends] at run
    obtain ⟨x, read, run⟩ := bound run
    obtain ⟨k, add, run⟩ := bound run
    cases same run
    obtain ⟨one, two, eq, up⟩ := split orderP read add
    refine ⟨two, low', by omega, fun w m => ?_⟩
    have none' : S.val.drop j.val = [] := List.drop_eq_nil_of_le (by have := congrArg UScalar.val ends; simp only [Slice.len_val, Slice.length] at this; omega)
    rw [eq]
    exact m.left up (by rw [none']; nofun)
  rw [ite_eq_right ends] at run
  by_cases ends' : i = Slice.len P
  · rw [ite_eq_left ends'] at run
    obtain ⟨x, read, run⟩ := bound run
    obtain ⟨k, add, run⟩ := bound run
    cases same run
    obtain ⟨one, two, eq, up⟩ := split orderS read add
    refine ⟨low, two, by omega, fun w m => ?_⟩
    have none' : P.val.drop i.val = [] := List.drop_eq_nil_of_le (by have := congrArg UScalar.val ends'; simp only [Slice.len_val, Slice.length] at this; omega)
    rw [eq]
    exact m.right (by rw [none']; nofun) up
  rw [ite_eq_right ends'] at run
  obtain ⟨s, read, run⟩ := bound run
  obtain ⟨p, read', run⟩ := bound run
  have less : core.cmp.PartialOrd.lt.trait_default event.PayloadId.Insts.CoreCmpPartialOrdPayloadId s.id p.id = ok (decide (s.id.val < p.id.val)) := by
    simp only [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, event.PayloadId.Insts.CoreCmpPartialOrdPayloadId.partial_cmp,
      DispatchProof.Library.compared, bind_tc_ok, bind_ok]
    rcases Nat.lt_trichotomy s.id.val p.id.val with lt | eq | gt
    · simp [Nat.compare_eq_lt.mpr lt, lt]
    · simp [eq]
    · simp [Nat.compare_eq_gt.mpr gt, Nat.not_lt.mpr gt.le]
  rw [less, bind_ok] at run
  by_cases lt : s.id.val < p.id.val
  · rw [ite_eq_left (by simpa using lt)] at run
    obtain ⟨k, add, run⟩ := bound run
    cases same run
    obtain ⟨one, two, eq, up⟩ := split orderS read add
    refine ⟨low, two, by omega, fun w m => ?_⟩
    rw [eq]
    refine m.right (fun q mem => ?_) up
    obtain ⟨inside, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read')
    have := orderP.sublist (List.drop_sublist i.val _)
    rw [List.drop_eq_getElem_cons inside, at'] at this mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact lt
    · exact lt.trans ((List.pairwise_cons.mp this).1 q mem)
  rw [ite_eq_right (by simpa using lt)] at run
  have equal : event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq s.id p.id = ok (decide (s.id = p.id)) := by simp [event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
  rw [equal, bind_ok] at run
  by_cases one : s.id = p.id
  · rw [ite_eq_left (by simpa using one)] at run
    obtain ⟨k, add, run⟩ := bound run
    obtain ⟨k', add', run⟩ := bound run
    cases same run
    obtain ⟨_, two, eq, up⟩ := split orderP read' add
    obtain ⟨_, two', eq', up'⟩ := split orderS read add'
    refine ⟨two, two', by omega, fun w m => ?_⟩
    rw [eq, eq']
    exact m.both up up' (congrArg UScalar.val one)
  · rw [ite_eq_right (by simpa using one)] at run
    obtain ⟨k, add, run⟩ := bound run
    cases same run
    obtain ⟨_, two, eq, up⟩ := split orderP read' add
    refine ⟨two, low', by omega, fun w m => ?_⟩
    rw [eq]
    refine m.left up fun q mem => ?_
    have gt : a.id.val < s.id.val := by
      have : s.id.val ≠ a.id.val := fun eq => one (UScalar.eq_of_val_eq eq)
      omega
    obtain ⟨inside, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
    have := orderS.sublist (List.drop_sublist j.val _)
    rw [List.drop_eq_getElem_cons inside, at'] at this mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact gt
    · exact gt.trans ((List.pairwise_cons.mp this).1 q mem)

private theorem merge_loop {P : alloc.vec.Vec Descriptor} {S : Slice Descriptor} (orderP : Ascending P.val) (orderS : Ascending S.val) (n : Nat) :
    ∀ {m t : alloc.vec.Vec Descriptor} {i j : Usize}, P.val.length + S.val.length - (i.val + j.val) = n → i.val ≤ P.val.length → j.val ≤ S.val.length →
      cpu.end.with_segments_loop P S m i j = ok t → ∃ w, t.val = m.val ++ w ∧ Merged (P.val.drop i.val) (S.val.drop j.val) w := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro m t i j size low low' run
    rw [cpu.end.with_segments_loop.eq_def] at run
    dsimp only at run
    have goes (run : (do
        let (packet, next_i, next_j) ← cpu.end.first_of (alloc.vec.Vec.deref P) i S j
        let merged1 ← alloc.vec.Vec.push m packet
        cpu.end.with_segments_loop P S merged1 next_i next_j) = ok t) : ∃ w, t.val = m.val ++ w ∧ Merged (P.val.drop i.val) (S.val.drop j.val) w := by
      obtain ⟨⟨a, i', j'⟩, first, run⟩ := bound run
      obtain ⟨m', push, run⟩ := bound run
      obtain ⟨le, le', more, all⟩ := step (P := alloc.vec.Vec.deref P) (by simpa [alloc.vec.Vec.deref] using orderP) orderS (by simpa [alloc.vec.Vec.deref] using low) low' first
      have le : i'.val ≤ P.val.length := by simpa [alloc.vec.Vec.deref] using le
      obtain ⟨w, eq, merged⟩ := ih _ (by omega) rfl le le' run
      exact ⟨a :: w, by rw [eq, pushed push, List.append_assoc]; rfl, by simpa [alloc.vec.Vec.deref] using all w (by simpa [alloc.vec.Vec.deref] using merged)⟩
    split at run
    · exact goes run
    · split at run
      · exact goes run
      · next done done' =>
        cases same run
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, Slice.len_val, Slice.length] at done done'
        refine ⟨[], by simp, ?_⟩
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
        exact ⟨.nil, by simp⟩

/-- **What `with_segments` returns.** -/
theorem with_segments_is {P t : alloc.vec.Vec Descriptor} {S : Slice Descriptor} (orderP : Ascending P.val) (orderS : Ascending S.val) (run : cpu.end.with_segments P S = ok t) :
    Merged P.val S.val t.val := by
  unfold cpu.end.with_segments core.slice.Slice.is_empty at run
  rw [bind_ok] at run
  split at run
  · next none' =>
    cases same run
    have none' : S.val = [] := by simpa [Slice.length] using none'
    exact ⟨orderP, fun v => by simp [none']⟩
  · dsimp only at run
    obtain ⟨n, _, run⟩ := bound run
    obtain ⟨w, eq, merged⟩ := merge_loop orderP orderS _ rfl (Nat.zero_le _) (Nat.zero_le _) run
    rw [eq]
    simpa [alloc.vec.Vec.with_capacity] using merged

end EndCode
