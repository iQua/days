import Proof.Dispatch.Opening
import Proof.Dispatch.CreditLaws

/-! # The index of a host finds each of its senders

`Starts.finds` says that a sender which the index of a host finds has the flow of the question. This file says the other direction:
the index finds a sender for each flow that has one at the host. The table is in the order of the flows, and `first_entry` is a binary
search in it. The stage rows need this for a packet that joins the queue of a host "without a sender" (`Sources.preloaded`): its flow
has none at the host. The witness is in `StageWitness`. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- The entries are in the order of their flows. -/
abbrev ByFlow (l : List (event.FlowId × Usize)) : Prop := l.Pairwise fun a b => a.1.val ≤ b.1.val

/-- The comparison of the sort, on the flows. -/
theorem compared {a b : event.FlowId × Usize} {order : Ordering}
    (run : (Pair.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp a b = ok order) :
    (order = .lt → a.1.val ≤ b.1.val) ∧ (order ≠ .lt → b.1.val ≤ a.1.val) := by
  change Pair.Insts.CoreCmpOrd.cmp _ _ a b = _ at run
  unfold Pair.Insts.CoreCmpOrd.cmp at run
  obtain ⟨first, one, run⟩ := bound run
  have one : first = compare a.1.val b.1.val := by
    simpa [event.FlowId.Insts.CoreCmpOrd, event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp, eq_comm] using one
  subst one
  rcases lt_trichotomy a.1.val b.1.val with less | same' | more
  · rw [compare_lt_iff_lt.mpr less] at run
    cases same run; exact ⟨fun _ => less.le, fun no => absurd rfl no⟩
  · exact ⟨fun _ => same'.le, fun _ => same'.ge⟩
  · rw [compare_gt_iff_gt.mpr more] at run
    cases same run; exact ⟨fun is => (by cases is), fun _ => more.le⟩

theorem insert_order {a : event.FlowId × Usize} : ∀ {l m : List (event.FlowId × Usize)},
    Sorted.insert (Pair.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp a l = ok m → ByFlow l → ByFlow m
  | [], _, run, _ => by cases same run; simp
  | c :: l, m, run, order => by
    unfold Sorted.insert at run
    obtain ⟨way, how, run⟩ := bound run
    obtain ⟨less, more⟩ := compared how
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
    split at run
    · cases same run
      refine List.pairwise_cons.mpr ⟨fun b mem => ?_, order⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact less rfl
      · exact (less rfl).trans (head b mem)
    · rename_i other
      obtain ⟨rest, put, run⟩ := bound run
      cases same run
      refine List.pairwise_cons.mpr ⟨fun b mem => ?_, insert_order put tail⟩
      rcases inserted put b mem with rfl | mem
      · exact more fun is => other is
      · exact head b mem

theorem of_order : ∀ {l done m : List (event.FlowId × Usize)},
    Sorted.of (Pair.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp done l = ok m → ByFlow done → ByFlow m
  | [], _, _, run, order => by cases same run; exact order
  | _ :: _, _, _, run, order => by
    unfold Sorted.of at run
    obtain ⟨_, one, run⟩ := bound run
    exact of_order run (insert_order one order)

/-- **The binary search stops at the first entry whose flow is not smaller.** -/
theorem search_stops {entries : Slice (event.FlowId × Usize)} {flow : event.FlowId} (order : ByFlow entries.val) (n : Nat) :
    ∀ {low high r : Usize}, high.val - low.val = n → low.val ≤ high.val → high.val ≤ entries.val.length →
      (∀ (j : Nat) e, j < low.val → entries.val[j]? = some e → e.1.val < flow.val) →
      (∀ (j : Nat) e, high.val ≤ j → entries.val[j]? = some e → flow.val ≤ e.1.val) →
      stage_index.first_entry_loop entries flow low high = ok r →
      (∀ (j : Nat) e, j < r.val → entries.val[j]? = some e → e.1.val < flow.val) ∧
        ∀ (j : Nat) e, r.val ≤ j → entries.val[j]? = some e → flow.val ≤ e.1.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro low high r left below inside small large run
    rw [stage_index.first_entry_loop] at run
    split at run
    · rename_i more
      have more : low.val < high.val := more
      obtain ⟨i, minus, run⟩ := bound run
      obtain ⟨i1, half, run⟩ := bound run
      obtain ⟨middle, plus, run⟩ := bound run
      obtain ⟨d, half', mid, _, minus', half2, plus', _, above, under, _⟩ := Protocols.midpoint more
      cases same (minus.symm.trans minus')
      cases same (half.symm.trans half2)
      cases same (plus.symm.trans plus')
      obtain ⟨⟨fi, _⟩, look, run⟩ := bound run
      have here := slice_at look
      simp only [uncurry] at run
      split at run
      · rename_i less
        have less : fi.val < flow.val := less
        obtain ⟨low1, step, run⟩ := bound run
        have step : low1.val = middle.val + 1 := _root_.DispatchProof.Start.next step
        refine ih (high.val - low1.val) (by omega) rfl (by omega) inside (fun j e lt at' => ?_) large run
        by_cases eq : j = middle.val
        · subst eq; cases Option.some.inj (here.symm.trans at'); exact less
        · by_cases old : j < low.val
          · exact small j e old at'
          · have := List.pairwise_iff_getElem.mp order j middle.val (List.getElem?_eq_some_iff.mp at').1 (List.getElem?_eq_some_iff.mp here).1 (by omega)
            rw [(List.getElem?_eq_some_iff.mp at').2, (List.getElem?_eq_some_iff.mp here).2] at this
            exact this.trans_lt less
      · rename_i less
        have less : flow.val ≤ fi.val := Nat.le_of_not_lt less
        refine ih (middle.val - low.val) (by omega) rfl (by omega) (by omega) small (fun j e le at' => ?_) run
        rcases Nat.eq_or_lt_of_le le with eq | lt
        · subst eq; cases Option.some.inj (here.symm.trans at'); exact less
        · have := List.pairwise_iff_getElem.mp order middle.val j (List.getElem?_eq_some_iff.mp here).1 (List.getElem?_eq_some_iff.mp at').1 lt
          rw [(List.getElem?_eq_some_iff.mp at').2, (List.getElem?_eq_some_iff.mp here).2] at this
          exact less.trans this
    · rename_i stop
      have stop : ¬low.val < high.val := stop
      cases same run
      exact ⟨small, fun j e le at' => large j e (by omega) at'⟩

section
variable {F : Type} {inst : core.ops.function.Fn F Usize event.FlowId} {read : F}

/-- The loop lists each position. -/
theorem lists_all {count : Usize} (n : Nat) :
    ∀ {i : Usize} {a b : alloc.vec.Vec (event.FlowId × Usize)}, count.val - i.val = n →
      (∀ k < i.val, ∃ e ∈ a.val, e.2.val = k) → stage_index.by_flow_loop inst count read a i = ok b →
      ∀ k < count.val, ∃ e ∈ b.val, e.2.val = k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left done run
    rw [stage_index.by_flow_loop] at run
    split at run
    · next more =>
      obtain ⟨flow, look, run⟩ := bound run
      obtain ⟨c, push, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have step := _root_.DispatchProof.Start.next step
      have grown : c.val = a.val ++ [(flow, i)] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · cases same push; simp
        · simp at push
      have less : i.val < count.val := more
      refine ih _ (by omega) rfl (fun k lt => ?_) run
      by_cases eq : k = i.val
      · exact ⟨(flow, i), by rw [grown]; simp, eq.symm⟩
      · obtain ⟨e, mem, is⟩ := done k (by omega)
        exact ⟨e, by rw [grown]; exact List.mem_append_left _ mem, is⟩
    · rename_i stop
      have stop : ¬i.val < count.val := stop
      cases same run
      exact fun k lt => done k (by omega)

/-- **The table finds an entry for the flow of each position.** -/
theorem finds_some {count : Usize} {table : stage_index.KeyedList} {flow : event.FlowId} {k : Usize}
    (build : stage_index.by_flow inst count read = ok table) (inside : k.val < count.val) (own : inst.call read k = ok flow) :
    stage_index.KeyedList.first_position table flow ≠ ok none := by
  intro none'
  -- An answer `none` at the place where the search stops means that no entry has the flow.
  have missing : ∀ {s : Slice (event.FlowId × Usize)} {i : Usize}, stage_index.position_at s i flow = ok none →
      ∀ e, s.val[i.val]? = some e → e.1 ≠ flow := by
    intro s i look e at' eq
    unfold stage_index.position_at at look
    dsimp only at look
    rw [ite_eq_left (show i < Slice.len s from by
      have := (List.getElem?_eq_some_iff.mp at').1
      simpa [UScalar.lt_equiv, Slice.len_val, Slice.length] using this)] at look
    obtain ⟨⟨f, p⟩, entry, look⟩ := bound look
    cases Option.some.inj ((slice_at entry).symm.trans at')
    subst eq
    simp [uncurry, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] at look
  unfold stage_index.by_flow at build
  split at build
  · rename_i one
    obtain ⟨f, look, build⟩ := bound build
    cases same build
    obtain rfl : k = 0#usize := UScalar.eq_of_val_eq (by rw [one] at inside; simpa using inside)
    obtain rfl := same (look.symm.trans own)
    refine missing (s := Array.to_slice _) (by simpa [stage_index.KeyedList.first_position, lift] using none') (f, 0#usize) ?_ rfl
    simp [Array.to_slice, Array.make]
  · obtain ⟨entries, list, build⟩ := bound build
    have all := listed_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) list
    have each := lists_all _ rfl (by simp) list
    obtain ⟨⟨s, back⟩, open', build⟩ := bound build
    simp only [uncurry] at build
    obtain ⟨sorted, sort, build⟩ := bound build
    cases same build
    have parts := same open'
    simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at parts
    obtain ⟨rfl, rfl⟩ := parts
    have perm := HostArm.sorted_perm sort
    have order : ByFlow sorted.val := by
      unfold core.slice.Slice.sort_unstable at sort
      obtain ⟨m, order, cut⟩ := bound sort
      have view : sorted.val = m := by
        unfold sliceOf at cut
        split at cut
        · cases same cut; simp
        · simp at cut
      rw [view]; exact of_order order List.Pairwise.nil
    unfold stage_index.KeyedList.first_position at none'
    dsimp only at none'
    obtain ⟨i, search, look⟩ := bound none'
    have deref : (alloc.vec.Vec.deref ⟨sorted⟩).val = sorted.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    obtain ⟨e, mem, place⟩ := each k.val inside
    have flow' : e.1 = flow := by
      have := all e mem
      rw [show e.2 = k from UScalar.eq_of_val_eq place, own] at this
      exact (same this).symm
    obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp (perm.symm.mem_iff.mp mem)
    unfold stage_index.first_entry at search
    obtain ⟨small, large⟩ := search_stops (entries := alloc.vec.Vec.deref ⟨sorted⟩) (deref ▸ order) _ rfl (by simp) (by simp) (fun j e lt => by simp at lt)
      (fun j e le there => absurd (List.getElem?_eq_some_iff.mp there).1 (by simp at le ⊢; omega)) search
    have at2 : (alloc.vec.Vec.deref ⟨sorted⟩).val[j]? = some e := by rw [deref]; exact at'
    have ge : i.val ≤ j := Nat.le_of_not_lt fun lt => absurd (small j e lt at2) (by rw [flow']; exact lt_irrefl _)
    have inside' : i.val < (alloc.vec.Vec.deref ⟨sorted⟩).val.length := ge.trans_lt (List.getElem?_eq_some_iff.mp at2).1
    have at3 := List.getElem?_eq_getElem inside'
    refine missing look _ at3 (UScalar.eq_of_val_eq (Nat.le_antisymm ?_ (large _ _ le_rfl at3)))
    have := List.pairwise_iff_getElem.mp order
    rcases Nat.eq_or_lt_of_le ge with eq | lt
    · subst eq
      rw [at3] at at2; rw [Option.some.inj at2, flow']
    · have le := this i.val j (by rw [← deref]; exact inside') (List.getElem?_eq_some_iff.mp at').1 lt
      rw [(List.getElem?_eq_some_iff.mp at').2, flow'] at le
      simp only [deref]; exact le

end

/-- **The index of a host finds a sender of each flow that has one at the host.** -/
theorem Starts.complete {im mode x} (h : Starts im mode x) {slot : Nat} {i : stage_index.HostStageSlot} {s : image.HostState}
    (index : (HostArm.indices x.hosts)[slot]? = some i) (host : (HostArm.states x.hosts)[slot]? = some s)
    {k : Nat} {g : image.FlowGeneratorState} (here : s.generators.val[k]? = some g) :
    stage_index.KeyedList.first_position i.index.generators_by_flow g.flow ≠ ok none := by
  have build := h.built slot i s index host
  unfold stage_index.HostStageSlot.build stage_index.HostStageIndex.build at build
  obtain ⟨index', build', build⟩ := bound build
  obtain ⟨_, _, build⟩ := bound build
  cases same build
  obtain ⟨table, one, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  cases same build'
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have fits : k ≤ Usize.max := by have := s.generators.property; omega
  obtain ⟨u, rfl⟩ : ∃ u : Usize, u.val = k := ⟨UScalar.ofNatCore k (by scalar_tac), by simp⟩
  refine finds_some (k := u) one (by simpa using inside) ?_
  change stage_index.HostStageIndex.build.closure.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call s u = _
  unfold stage_index.HostStageIndex.build.closure.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call
  rw [StoreProof.vindex _ u inside, bind_ok, (List.getElem?_eq_some_iff.mp here).2]

end DispatchProof.Start
