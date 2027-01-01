import Proof.Round.Loaded
import Proof.Accept.AdaptiveRuntime
import Proof.Local.Spray

/-! # The sprayer of a worker at the start

The serial engine keeps the path choices of the image, and the spraying state of every flow in a table. A worker keeps the choices of the packets that it got, and the state of the flows that
start at its host, in a list that it searches (`sorted_position`). So both find the same choice for a packet of the worker, and the same state for a flow of the host. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof
open DispatchProof.Start hiding State Packet Table
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (choiceOf)

/-! ## The search -/

private theorem position_loop {ids : Slice event.FlowId} {f : event.FlowId} (sorted : ids.val.Pairwise (·.val < ·.val)) (n : Nat) :
    ∀ {low high k : Usize}, high.val - low.val = n → high.val ≤ ids.val.length → low.val ≤ high.val →
      (∀ (j : Nat) i, j < low.val → ids.val[j]? = some i → i.val < f.val) → (∀ (j : Nat) i, high.val ≤ j → ids.val[j]? = some i → f.val ≤ i.val) →
      scalar.sorted_position_loop ids f low high = ok k →
      (∀ (j : Nat) i, j < k.val → ids.val[j]? = some i → i.val < f.val) ∧ ∀ (j : Nat) i, k.val ≤ j → ids.val[j]? = some i → f.val ≤ i.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro low high k size inside order below above run
    rw [scalar.sorted_position_loop] at run
    split at run
    · rename_i more
      have more : low.val < high.val := by simpa using more
      obtain ⟨d, sub, run⟩ := bound run
      obtain ⟨h, half, run⟩ := bound run
      obtain ⟨middle, add, run⟩ := bound run
      obtain ⟨i, read, run⟩ := bound run
      have sub : d.val = high.val - low.val := by
        have := UScalar.sub_equiv high low; rw [sub] at this; simp at this; omega
      have half : h.val = d.val / 2 := by
        obtain ⟨h', run', val⟩ := Protocols.success (Usize.div_spec d (y := 2#usize) (by simp))
        cases same (half.symm.trans run'); simpa using val
      have add : middle.val = low.val + h.val := by
        have := UScalar.add_equiv low h; rw [add] at this; simpa using this.2.1
      have at' := slice_at read
      obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp at'
      split at run
      · rename_i less
        have less : i.val < f.val := by simpa using less
        obtain ⟨low1, step, run⟩ := bound run
        have step := next step
        refine ih _ (by omega) rfl inside (by omega) (fun j i' small there => ?_) above run
        rcases Nat.lt_or_eq_of_le (show j ≤ middle.val by omega) with before | rfl
        · obtain ⟨in', is'⟩ := List.getElem?_eq_some_iff.mp there
          have := List.pairwise_iff_getElem.mp sorted j middle.val in' (by omega) before
          rw [is, is'] at this; omega
        · cases at'.symm.trans there; exact less
      · rename_i no
        have no : f.val ≤ i.val := by simpa using no
        refine ih _ (by omega) rfl (by omega) (by omega) below (fun j i' big there => ?_) run
        rcases Nat.lt_or_eq_of_le big with after | rfl
        · obtain ⟨in', is'⟩ := List.getElem?_eq_some_iff.mp there
          have := List.pairwise_iff_getElem.mp sorted middle.val j (by omega) in' after
          rw [is, is'] at this; omega
        · cases at'.symm.trans there; exact no
    · rename_i done
      cases same run
      have : low.val = high.val := by have : ¬low.val < high.val := by simpa using done
                                      omega
      exact ⟨below, this ▸ above⟩

private theorem position_ends {ids : Slice event.FlowId} {f : event.FlowId} (n : Nat) :
    ∀ {low high : Usize}, high.val - low.val = n → high.val ≤ ids.val.length → low.val ≤ high.val → ∃ k, scalar.sorted_position_loop ids f low high = ok k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro low high size inside order
    rw [scalar.sorted_position_loop]
    split
    · rename_i more
      have more : low.val < high.val := by simpa using more
      obtain ⟨d, sub, vd⟩ := Protocols.success (Usize.sub_spec (x := high) (y := low) (by scalar_tac))
      obtain ⟨h, half, vh⟩ := Protocols.success (Usize.div_spec d (y := 2#usize) (by simp))
      have vd : d.val = high.val - low.val := by omega
      have vh : h.val = d.val / 2 := by simpa using vh
      obtain ⟨m, add, vm⟩ := Protocols.success (Usize.add_spec (x := low) (y := h) (by scalar_tac))
      have vm : m.val = low.val + h.val := by simpa using vm
      have low' : m.val < ids.val.length := by omega
      rw [sub, bind_ok, half, bind_ok, add, bind_ok]
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem low', bind_ok]
      split
      · obtain ⟨j, step, vj⟩ := Protocols.success (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
        have vj : j.val = m.val + 1 := by simpa using vj
        rw [step, bind_ok]
        exact ih _ (by omega) rfl inside (by omega)
      · exact ih _ (by omega) rfl (by omega) (by omega)
    · exact ⟨_, rfl⟩

/-- **The search finds a flow that is in the list.** -/
theorem position_found {ids : Slice event.FlowId} {f : event.FlowId} (sorted : ids.val.Pairwise (·.val < ·.val)) {k : Nat} (at' : ids.val[k]? = some f) :
    ∃ p, scalar.sorted_position ids f = ok p ∧ p.val = k := by
  unfold scalar.sorted_position
  have zero : (0#usize : Usize).val = 0 := rfl
  have len : (Slice.len ids).val = ids.val.length := by simp
  obtain ⟨p, run⟩ := position_ends (ids := ids) (f := f) _ (low := 0#usize) (high := Slice.len ids) rfl (by omega) (by omega)
  refine ⟨p, run, ?_⟩
  obtain ⟨below, above⟩ := position_loop sorted _ rfl (by omega) (by omega) (fun j i low _ => by omega) (fun j i high there => by
    have := (List.getElem?_eq_some_iff.mp there).1; omega) run
  rcases Nat.lt_trichotomy k p.val with less | eq | more
  · have := below k f less at'; omega
  · exact eq.symm
  · obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
    have first := above p.val _ (Nat.le_refl _) (List.getElem?_eq_getElem (by omega))
    have := List.pairwise_iff_getElem.mp sorted p.val k (by omega) inside more
    rw [is] at this; omega

/-! ## The state of a flow -/

/-- What a flow table of the serial engine keeps for a flow. -/
theorem sprayed_dense {fl : alloc.vec.Vec spray.SprayFlowState} {ca : alloc.vec.Vec spray.SprayEpochCache} {f : event.FlowId} :
    sprayed (.Dense fl ca) f = ok ((fl.val[(index f).val]?).bind fun a => (ca.val[(index f).val]?).map (a, ·)) := by
  simp only [sprayed, scalar.SprayFlowStore.flow_mut, lift, bind_ok]
  by_cases h : (index f).val < fl.val.length
  · obtain ⟨_, ra⟩ := mut_of (List.getElem?_eq_getElem h)
    rw [ite_eq_left (by simpa [UScalar.lt_equiv] using h), List.getElem?_eq_getElem h]
    by_cases h' : (index f).val < ca.val.length
    · obtain ⟨_, rc⟩ := mut_of (List.getElem?_eq_getElem h')
      rw [ite_eq_left (by simpa [UScalar.lt_equiv] using h'), ra, bind_ok]
      simp only [uncurry, rc, bind_ok, List.getElem?_eq_getElem h', Option.bind_some, Option.map_some]
    · rw [ite_eq_right (by simpa [UScalar.lt_equiv] using h'), List.getElem?_eq_none (Nat.not_lt.mp h')]; simp
  · rw [ite_eq_right (by simpa [UScalar.lt_equiv] using h), List.getElem?_eq_none (Nat.not_lt.mp h)]; simp

/-- What the table of a worker keeps for a flow that is in its list. -/
theorem sprayed_local {ids : alloc.vec.Vec event.FlowId} {fl : alloc.vec.Vec spray.SprayFlowState} {ca : alloc.vec.Vec spray.SprayEpochCache} {f : event.FlowId} {k : Nat} {a c}
    (sorted : ids.val.Pairwise (·.val < ·.val)) (at' : ids.val[k]? = some f) (one : fl.val[k]? = some a) (two : ca.val[k]? = some c) :
    sprayed (.Local ids fl ca) f = ok (some (a, c)) := by
  have whole : (alloc.vec.Vec.deref ids).val = ids.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨p, run, rfl⟩ := position_found (ids := ids.deref) (whole ▸ sorted) (whole ▸ at')
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
  obtain ⟨_, ra⟩ := mut_of one
  obtain ⟨_, rc⟩ := mut_of two
  simp only [sprayed, scalar.SprayFlowStore.flow_mut, run, bind_ok]
  rw [ite_eq_left (by simpa [UScalar.lt_equiv] using inside)]
  simp only [StoreProof.vindex _ _ inside, is, bind_ok, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, decide_true, ite_true, ra, uncurry, rc]

/-- The table of a worker has nothing for a flow that is not in its list. -/
theorem sprayed_absent {ids : alloc.vec.Vec event.FlowId} {fl : alloc.vec.Vec spray.SprayFlowState} {ca : alloc.vec.Vec spray.SprayEpochCache} {f : event.FlowId}
    (out : f ∉ ids.val) : sprayed (.Local ids fl ca) f = ok none := by
  have whole : (alloc.vec.Vec.deref ids).val = ids.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨p, run⟩ : ∃ p, scalar.sorted_position ids.deref f = ok p := by
    unfold scalar.sorted_position
    have zero : (0#usize : Usize).val = 0 := rfl
    exact position_ends _ rfl (by simp) (by omega)
  simp only [sprayed, scalar.SprayFlowStore.flow_mut, run, bind_ok]
  split
  · rename_i less
    have inside : p.val < ids.val.length := by simpa [UScalar.lt_equiv] using less
    have other : ids.val[p.val] ≠ f := fun h => out (h ▸ List.getElem_mem inside)
    simp only [StoreProof.vindex _ _ inside, bind_ok, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, other, decide_false, Bool.false_eq_true, ite_false]
    simp
  · simp

abbrev cloneFlow := spray.SprayFlowState.Insts.CoreCloneClone.clone

private theorem sourced_loop {im : image.SimulationImage} {plan : spray.SprayImage} {source : event.NodeId} (dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i) (n : Nat) :
    ∀ {ids ids' : alloc.vec.Vec event.FlowId} {fl fl' : alloc.vec.Vec spray.SprayFlowState} {i : Usize}, im.flows.val.length - i.val = n →
      ids.val.length = fl.val.length → ids.val.Pairwise (·.val < ·.val) → (∀ (k : Nat) f, ids.val[k]? = some f → f.val < i.val ∧ ∃ s c, plan.flows.val[f.val]? = some s ∧ cloneFlow s = ok c ∧ fl.val[k]? = some c) →
      (∀ (j : Nat) w, j < i.val → im.flows.val[j]? = some w → w.source = source → w.id ∈ ids.val) →
      scalar.SprayFlowStore.sourced_loop im plan source ids fl i = ok (ids', fl') →
      ids'.val.length = fl'.val.length ∧ ids'.val.Pairwise (·.val < ·.val) ∧ (∀ (k : Nat) f, ids'.val[k]? = some f → ∃ s c, plan.flows.val[f.val]? = some s ∧ cloneFlow s = ok c ∧ fl'.val[k]? = some c) ∧
        ∀ (j : Nat) w, j < plan.flows.val.length → im.flows.val[j]? = some w → w.source = source → w.id ∈ ids'.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ids ids' fl fl' i left size sorted each all run
    have pushed : ∀ {α : Type} {v w : alloc.vec.Vec α} {x : α}, alloc.vec.Vec.push v x = ok w → w.val = v.val ++ [x] := fun {α v w x} run => by
      unfold alloc.vec.Vec.push at run
      dsimp only at run
      split at run
      · cases same run; simp
      · simp at run
    rw [scalar.SprayFlowStore.sourced_loop] at run
    split at run
    swap
    · rename_i done
      cases same run
      refine ⟨size, sorted, fun k f at' => (each k f at').2, fun j w low at' is => all j w ?_ at' is⟩
      have := (List.getElem?_eq_some_iff.mp at').1
      have : ¬i.val < im.flows.val.length := by simpa using done
      omega
    dsimp only at run
    split at run
    swap
    · rename_i done
      cases same run
      refine ⟨size, sorted, fun k f at' => (each k f at').2, fun j w low at' is => all j w ?_ at' is⟩
      have : ¬i.val < plan.flows.val.length := by simpa using done
      omega
    rename_i more _
    have more : i.val < im.flows.val.length := by simpa using more
    obtain ⟨w, read, run⟩ := bound run
    have here := vec_at read
    obtain ⟨b, ask, run⟩ := bound run
    have ask : b = decide (w.source = source) := by unfold event.NodeId.Insts.CoreCmpPartialEqNodeId.eq at ask; exact (same ask).symm
    obtain ⟨⟨ids1, fl1⟩, grow, run⟩ := bound run
    obtain ⟨j, step, last⟩ := bound run
    have step := next step
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at grow
      cases same grow
      refine ih _ (by omega) rfl size sorted (fun k f at' => ⟨by have := (each k f at').1; omega, (each k f at').2⟩) (fun j' w' low at' is => ?_) last
      rcases Nat.lt_or_eq_of_le (show j' ≤ i.val by omega) with before | rfl
      · exact all j' w' before at' is
      · cases here.symm.trans at'; simp [is] at ask
    | true =>
      simp only [ite_true] at grow
      obtain ⟨ids2, one, grow⟩ := bound grow
      obtain ⟨s, plan', grow⟩ := bound grow
      obtain ⟨c, clone, grow⟩ := bound grow
      obtain ⟨fl2, two, grow⟩ := bound grow
      cases same grow
      have one := pushed one
      have two := pushed two
      have id := dense _ _ here
      refine ih _ (by omega) rfl (by rw [one, two]; simp [size]) ?_ (fun k f at' => ?_) (fun j' w' low at' is => ?_) last
      · rw [one]
        refine List.pairwise_append.mpr ⟨sorted, List.pairwise_singleton _ _, fun a mem b mem' => ?_⟩
        obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
        have := (each k a at').1
        cases List.mem_singleton.mp mem'; omega
      · rw [one, List.getElem?_append] at at'
        split at at'
        · rename_i low
          obtain ⟨less, s', c', a₁, a₂, a₃⟩ := each k f at'
          exact ⟨by omega, s', c', a₁, a₂, by rw [two, List.getElem?_append_left (by omega)]; exact a₃⟩
        · rename_i high
          obtain ⟨rfl, zero⟩ : w.id = f ∧ k = ids.val.length := by
            have := (List.getElem?_eq_some_iff.mp at').1
            simp at this
            have eq : k = ids.val.length := by omega
            subst eq; simpa using at'
          refine ⟨by omega, s, c, by rw [id]; exact vec_at plan', clone, ?_⟩
          rw [two, zero, size, List.getElem?_append_right (Nat.le_refl _)]; simp
      · rw [one]
        rcases Nat.lt_or_eq_of_le (show j' ≤ i.val by omega) with before | rfl
        · exact List.mem_append_left _ (all j' w' before at' is)
        · cases here.symm.trans at'; simp

/-! ## The path choices -/

private theorem choices_local {plan : spray.SprayImage} {t : Packets} (ht : inv t) (n : Nat) :
    ∀ {i : Usize} {a b : packet_store.PacketStore scalar.SprayPacketEntry} {ps ps' : packet_store.PacketStore scalar.SprayPacketEntry} {flows co fa ch sw sw'},
      plan.packet_choices.val.length - i.val = n → StoreProof.StoreInv choiceOf a → StoreProof.StoreInv choiceOf b →
      (∀ p, StoreProof.storeMap choiceOf b p = if found t p = none then none else StoreProof.storeMap choiceOf a p) →
      scalar.SprayRuntime.for_scalar_loop plan a i = ok (flows, sw, ps) →
      scalar.SprayRuntime.for_local_loop plan t b i = ok (co, fa, flows', ch, sw', ps') →
      StoreProof.StoreInv choiceOf ps ∧ StoreProof.StoreInv choiceOf ps' ∧ flows = plan.flows ∧ flows' = plan.flows ∧ sw' = plan.switches ∧
        ∀ p, StoreProof.storeMap choiceOf ps' p = if found t p = none then none else StoreProof.storeMap choiceOf ps p := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b ps ps' flows co fa ch sw sw' left ha hb agree one two
    rw [scalar.SprayRuntime.for_scalar_loop] at one
    rw [scalar.SprayRuntime.for_local_loop] at two
    by_cases more : i < alloc.vec.Vec.len plan.packet_choices
    · have inside : i.val < plan.packet_choices.val.length := by simpa using more
      simp only [more, ite_true] at one two
      obtain ⟨c, read, one⟩ := bound one
      simp only [read, bind_ok] at two
      obtain ⟨e, made, one⟩ := bound one
      cases same made
      obtain ⟨⟨old, a'⟩, put, one⟩ := bound one
      obtain ⟨j, add, one⟩ := bound one
      obtain ⟨has, ask, two⟩ := bound two
      obtain ⟨b', grow, last⟩ := bound two
      simp only [add, bind_ok] at last
      have add := next add
      have ask : has = (found t c.payload.val).isSome := by
        have := (StoreProof.store_contains StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf StoreProof.reads t ht c.payload).symm.trans ask
        rw [← same this]; simp [found, StoreProof.specOf, StoreProof.storeView_eq]
      obtain ⟨t1, put1, inv1, view1, _⟩ := StoreProof.store_insert Completion.choiceInst Completion.choiceCopy choiceOf Completion.choice_reads a ha ⟨c.payload, c.value⟩
        (StoreProof.store_insert_room Completion.choiceInst Completion.choiceCopy choiceOf Completion.choice_reads a ha _ put)
      obtain rfl : a' = t1 := congrArg Prod.snd (same (put.symm.trans put1))
      cases has with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at grow
        cases same grow
        refine ih _ (by omega) rfl inv1 hb (fun p => ?_) one last
        rw [agree p, view1]
        split
        · rfl
        · rename_i there
          rw [StoreSpec.Map.put, ite_eq_right]
          rintro rfl
          have : found t c.payload.val = none := by simpa using ask.symm
          exact there this
      | true =>
        simp only [ite_true] at grow
        obtain ⟨e', made, grow⟩ := bound grow
        cases same made
        obtain ⟨⟨old', b1⟩, put', grow⟩ := bound grow
        cases same grow
        obtain ⟨t2, put2, inv2, view2, _⟩ := StoreProof.store_insert Completion.choiceInst Completion.choiceCopy choiceOf Completion.choice_reads b hb ⟨c.payload, c.value⟩
          (StoreProof.store_insert_room Completion.choiceInst Completion.choiceCopy choiceOf Completion.choice_reads b hb _ put')
        obtain rfl : b' = t2 := congrArg Prod.snd (same (put'.symm.trans put2))
        refine ih _ (by omega) rfl inv1 inv2 (fun p => ?_) one last
        rw [view1, view2]
        simp only [StoreSpec.Map.put]
        split
        · rename_i is
          rw [ite_eq_right]
          rw [is]
          intro no
          change found t c.payload.val = none at no
          simp [no] at ask
        · exact agree p
    · simp only [more, ite_false] at one two
      cases same one; cases same two
      exact ⟨ha, hb, rfl, rfl, rfl, agree⟩

/-! ## Both sprayers -/

private theorem blanks {n : Usize} {blank : spray.SprayEpochCache} {ca : alloc.vec.Vec spray.SprayEpochCache}
    (run : alloc.vec.from_elem_global spray.SprayEpochCache.Insts.CoreCloneClone blank n = ok ca) (i : Nat) (low : i < n.val) : ca.val[i]? = some blank := by
  obtain ⟨v, make, all, size⟩ := Protocols.success (alloc.vec.from_elem_global_spec spray.SprayEpochCache.Insts.CoreCloneClone blank n rfl)
  obtain rfl : v = ca := same (make.symm.trans run)
  rw [all, List.getElem?_replicate]; simp [low]

/-- The worker reads the physical slot or, for a host or a plan
    without that row, imports an empty vector. -/
private theorem owned_memory {n : Node} {kind : model.NodeKind} {s : scalar.SprayRuntime}
    {flows ps log v} {plan : spray.SprayImage} (rows : s.switches = plan.switches)
    (role : kind = n.kind)
    (read : scalar.own_memory plan { n with kind } = ok v) :
    OwnMemory n (some s) (some ⟨flows, ps, log, v⟩) := by
  subst kind
  unfold OwnMemory memoryAt home
  rw [Option.bind_some, Option.bind_some, rows]
  cases kind : n.kind with
  | Host =>
    simp only [scalar.own_memory, lift, bind_ok, kind] at read
    cases same read
    rw [ite_eq_right (by nofun)]
    rfl
  | Switch =>
    rw [ite_eq_left rfl]
    simp only [scalar.own_memory, lift, bind_ok, kind] at read
    split at read
    · obtain ⟨_, atRow, done⟩ := bound read
      cases same done
      rw [Start.vec_at atRow]
      simp [alloc.slice.Slice.into_vec, Array.to_slice, alloc.vec.Vec.val]
    · next outside =>
      cases same read
      rw [List.getElem?_eq_none (Nat.le_of_not_lt outside)]
      rfl

/-- **The sprayer of a worker is the part of the serial sprayer that belongs to it.** `dense`: the number of a flow is its place. `noted`: the image has no path choice for a packet that
    the serial engine does not keep. -/
theorem sprays_exact {im : image.SimulationImage} {n : Node} {segments : Slice Packet} {x y : State} (X : Loads im x) (Y : LoadsLocal im n segments y) (hy : inv y.packets)
    (dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i) (noted : ∀ p, found x.packets p = none → picked x.spray p = none) :
    Sprays n im x.spray y.spray (found x.packets) (found y.packets) x.observation_mode ∧ (∀ p, ¬Earlier x.spray y.spray p) := by
  have one := X.sprays
  have two := Y.sprays
  cases which : im.spray with
  | none =>
    rw [which] at one two
    rw [one, two]
    refine ⟨?_, fun _ old => old.1 rfl⟩
    exact ⟨rfl, fun _ no => (nomatch no), fun _ no => (nomatch no), fun _ _ => rfl, fun p => .inl (by simp [picked]), fun _ _ => rfl,
      by rintro _ ⟨_, _, _, ⟨⟩, _⟩, by unfold OwnMemory; split <;> rfl⟩
  | some plan =>
    rw [which] at one two
    obtain ⟨s, is, serial⟩ := one
    obtain ⟨t, is', mine⟩ := two
    have rows := AdaptiveProof.Initial.load_rows.1 serial
    rw [is] at noted ⊢
    rw [is']
    unfold scalar.SprayRuntime.for_scalar at serial
    obtain ⟨a, start, serial⟩ := bound serial
    obtain ⟨⟨flows, sw, ps⟩, load, serial⟩ := bound serial
    obtain ⟨v1, clone, serial⟩ := bound serial
    obtain ⟨blank, unseen, serial⟩ := bound serial
    obtain ⟨v2, filled, serial⟩ := bound serial
    obtain ⟨memory, kept, serial⟩ := bound serial
    cases same serial
    unfold scalar.SprayRuntime.for_local at mine
    obtain ⟨b, start', mine⟩ := bound mine
    obtain ⟨⟨co, fa, flows', ch, sw', ps'⟩, load', mine⟩ := bound mine
    obtain ⟨⟨kind, store⟩, sourced, mine⟩ := bound mine
    obtain ⟨own', kept', mine⟩ := bound mine
    cases same mine
    have empty : a = .Small (alloc.vec.Vec.new _) := by unfold packet_store.PacketStore.new at start; exact (same start).symm
    have empty' : b = .Small (alloc.vec.Vec.new _) := by unfold packet_store.PacketStore.new at start'; exact (same start').symm
    subst empty; subst empty'
    have nothing : ∀ p, StoreProof.storeMap choiceOf (.Small (alloc.vec.Vec.new _)) p = none := fun p => by simp [StoreProof.storeMap, StoreProof.lookup]
    obtain ⟨hs, ht, rfl, rfl, rfl, agree⟩ := choices_local hy _ rfl (by simp [StoreProof.StoreInv, StoreProof.Distinct]) (by simp [StoreProof.StoreInv, StoreProof.Distinct])
      (fun p => by rw [nothing]; simp) load load'
    have role : kind = n.kind := by
      cases k : n.kind <;> rw [k] at sourced
      · obtain ⟨_, _, result⟩ := bound sourced
        cases same result; rfl
      · cases same sourced; rfl
    refine ⟨?_, fun p old => ?_⟩
    case refine_2 =>
      by_cases h : found y.packets p = none
      · exact old.1 ((agree p).trans (ite_eq_left h))
      · exact old.2 ((agree p).trans (ite_eq_right h))
    refine ⟨rfl, fun r eq => by cases eq; exact hs, fun r eq => by cases eq; exact ht, noted, fun p => .inl (agree p), fun f own => ?_, ?_, owned_memory (plan := ⟨co, fa, plan.flows, ch, plan.switches⟩) rows role kept'⟩
    case refine_2 => rintro _ ⟨_, _, _, ⟨⟩, miss⟩; exact (miss rfl).elim
    have ⟨⟨host, _⟩, w, at', src⟩ : (hosts n = true ∧ fits f = true) ∧ ∃ w, im.flows.val[(index f).val]? = some w ∧ w.source = n.id := by
      simpa [owns, Option.any_eq_true, alloc.vec.Vec.deref, Slice.from_val] using own
    have kind : n.kind = .Host := by unfold hosts at host; cases h : n.kind <;> simp [h] at host ⊢
    have number : w.id = f := UScalar.eq_of_val_eq ((dense _ _ at').trans (by simpa [fits] using (show fits f = true from ‹_›)))
    rw [kind] at sourced
    obtain ⟨_, sourced, eq⟩ := bound sourced
    cases same eq
    unfold scalar.SprayFlowStore.sourced at sourced
    obtain ⟨⟨ids, fl⟩, walk, sourced⟩ := bound sourced
    obtain ⟨blank', unseen', sourced⟩ := bound sourced
    obtain ⟨ca, filled', sourced⟩ := bound sourced
    cases same sourced
    cases same (unseen.symm.trans unseen')
    obtain ⟨size, sorted, each, all⟩ := sourced_loop dense _ rfl (by simp) (by simp) (fun k f no => by simp at no) (fun j w low => absurd low (Nat.not_lt_zero _)) walk
    change some (sprayed _ f) = some (sprayed _ f)
    rw [sprayed_dense]
    have copies := copied_vec (R := fun a b => cloneFlow a = ok b) (fun _ _ one => one) clone
    have place : (index f).val = f.val := by simpa [fits] using (show fits f = true from ‹_›)
    by_cases low : (index f).val < plan.flows.val.length
    · have inside := all _ w low at' src
      rw [number] at inside
      obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨s, c, from', cloned, put⟩ := each k f there
      have cached := blanks filled' k (by have := (List.getElem?_eq_some_iff.mp put).1; simpa using this)
      rw [sprayed_local sorted there put cached]
      have low' : (index f).val < v1.val.length := by rw [← copies.length_eq]; exact low
      have same' := List.forall₂_iff_get.mp copies |>.2 (index f).val low low'
      have copy : v1.val[(index f).val]? = some c := by
        rw [List.getElem?_eq_getElem low']
        rw [← place, List.getElem?_eq_getElem low] at from'
        simp only [List.get_eq_getElem] at same'
        rw [Option.some.inj from'] at same'
        exact congrArg some (same (same'.symm.trans cloned))
      rw [copy, blanks filled _ (by simpa using low)]; rfl
    · have out : f ∉ ids.val := fun mem => by
        obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp mem
        obtain ⟨s, _, from', _⟩ := each k f there
        exact low (place ▸ (List.getElem?_eq_some_iff.mp from').1)
      rw [sprayed_absent out, List.getElem?_eq_none (by rw [← copies.length_eq]; omega)]; rfl

/-- The sprayer component of the initial state relation. -/
theorem sprays_agree {im : image.SimulationImage} {n : Node} {segments : Slice Packet} {x y : State} (X : Loads im x) (Y : LoadsLocal im n segments y) (hy : inv y.packets)
    (dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i) (noted : ∀ p, found x.packets p = none → picked x.spray p = none) :
    Sprays n im x.spray y.spray (found x.packets) (found y.packets) x.observation_mode :=
  (sprays_exact X Y hy dense noted).1

end RoundProof.Opening
