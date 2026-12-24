import Proof.Round.End.Sorts
import Proof.Round.Sprayers
import Proof.PacketStore.Listed

/-! # The parts of the result that come from several processes

`join_sprayed` (`cpu/end.rs`) puts the state of each sprayed flow at the place of the flow, and sorts the path choices of all processes. `owned_states` takes the states of the hosts and of the
switches out of their places. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at carried)
open DispatchProof.Completion (choiceOf choiceInst choiceCopy)
open StoreProof (StoreInv storeMap)
open LocalProof (sprayed index)

/-- Two lists with the same elements are equal if a key ascends in both. -/
theorem one_list {α : Type} {key : α → Nat} {l m : List α} (sl : (l.map key).Pairwise (· < ·)) (sm : (m.map key).Pairwise (· < ·)) (same : ∀ a, a ∈ l ↔ a ∈ m) : l = m := by
  have sl := List.pairwise_map.mp sl
  have sm := List.pairwise_map.mp sm
  have once : ∀ {xs : List α}, (xs.Pairwise fun a b => key a < key b) → xs.Nodup := fun s => s.imp fun lt eq => by subst eq; exact Nat.lt_irrefl _ lt
  exact List.Perm.eq_of_pairwise (fun a b _ _ ab ba => absurd ab (Nat.lt_asymm ba)) sl sm ((List.perm_ext_iff_of_nodup (once sl) (once sm)).mpr same)

section
variable {α : Type}

theorem next_none {it : alloc.vec.into_iter.IntoIter α} (none' : it.val = []) : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · next eq => simp [none'] at eq

theorem next_some {it : alloc.vec.into_iter.IntoIter α} {a : α} {l : List α} (is : it.val = a :: l) :
    ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some a, it') ∧ it'.val = l := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · next eq => simp [is] at eq
  · next eq => rw [is] at eq; cases eq; exact ⟨_, rfl, by simp⟩

/-! ## Places -/

/-- A list with `n` free places. -/
theorem absent_is {n : Usize} {l : alloc.vec.Vec (Option α)} (run : cpu.end.absent α n = ok l) : l.val = List.replicate n.val none := by
  have loop (k : Nat) : ∀ {a : alloc.vec.Vec (Option α)}, n.val - a.val.length = k → a.val.length ≤ n.val → a.val = List.replicate a.val.length none →
      cpu.end.absent_loop n a = ok l → l.val = List.replicate n.val none := by
    induction k with
    | zero =>
      intro a size le is run
      rw [cpu.end.absent_loop.eq_def] at run
      dsimp only at run
      rw [ite_eq_right (by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)] at run
      cases same run
      rw [is, show l.val.length = n.val by omega]
    | succ k ih =>
      intro a size le is run
      rw [cpu.end.absent_loop.eq_def] at run
      dsimp only at run
      rw [ite_eq_left (by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)] at run
      obtain ⟨b, push, run⟩ := bound run
      have push := pushed push
      have long : b.val.length = a.val.length + 1 := by rw [push]; simp
      exact ih (by omega) (by omega) (by rw [long, List.replicate_succ', ← is, push]) run
  exact loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) run

/-- **`owned_states` returns the states** if each place has one. -/
theorem owned_states_is {states : alloc.vec.Vec (Option α)} {t : alloc.vec.Vec α} (run : cpu.end.owned_states states = ok t) : states.val = t.val.map some := by
  have loop (k : Nat) : ∀ {it : alloc.vec.into_iter.IntoIter (Option α)} {a : alloc.vec.Vec α}, it.val.length = k → cpu.end.owned_states_loop it a = ok t → t.val.map some = a.val.map some ++ it.val := by
    induction k with
    | zero =>
      intro it a size run
      have none' := List.eq_nil_of_length_eq_zero size
      rw [cpu.end.owned_states_loop.eq_def, next_none none'] at run
      simp only [bind_ok] at run
      cases same run
      rw [none', List.append_nil]
    | succ k ih =>
      intro it a size run
      obtain ⟨o, l, is⟩ := List.exists_cons_of_length_eq_add_one size
      obtain ⟨it', step, rest⟩ := next_some is
      rw [cpu.end.owned_states_loop.eq_def, step] at run
      cases o with
      | none => simp at run
      | some s =>
        simp only [bind_ok] at run
        obtain ⟨b, push, run⟩ := bound run
        rw [ih (by rw [rest]; rw [is] at size; simpa using size) run, pushed push, rest, is]
        simp
  unfold cpu.end.owned_states at run
  obtain ⟨it, start, run⟩ := bound run
  cases same start
  simpa [alloc.vec.Vec.with_capacity] using (loop _ rfl run).symm

end

/-- `every_flow` returns the states if each flow has one. -/
theorem every_flow_is {flows : alloc.vec.Vec (Option spray.SprayFlowState)} {t : alloc.vec.Vec spray.SprayFlowState} (run : cpu.end.every_flow flows = ok (.Ok t)) :
    flows.val = t.val.map some := by
  have loop (k : Nat) : ∀ {it : alloc.vec.into_iter.IntoIter (Option spray.SprayFlowState)} {a : alloc.vec.Vec spray.SprayFlowState}, it.val.length = k →
      cpu.end.every_flow_loop it a = ok (.Ok t) → t.val.map some = a.val.map some ++ it.val := by
    induction k with
    | zero =>
      intro it a size run
      have none' := List.eq_nil_of_length_eq_zero size
      rw [cpu.end.every_flow_loop.eq_def, next_none none'] at run
      simp only [bind_ok] at run
      cases same run
      rw [none', List.append_nil]
    | succ k ih =>
      intro it a size run
      obtain ⟨o, l, is⟩ := List.exists_cons_of_length_eq_add_one size
      obtain ⟨it', step, rest⟩ := next_some is
      rw [cpu.end.every_flow_loop.eq_def, step] at run
      cases o with
      | none => simp [lift] at run
      | some s =>
        simp only [bind_ok] at run
        obtain ⟨b, push, run⟩ := bound run
        rw [ih (by rw [rest]; rw [is] at size; simpa using size) run, pushed push, rest, is]
        simp
  unfold cpu.end.every_flow at run
  dsimp only at run
  obtain ⟨it, start, run⟩ := bound run
  cases same start
  simpa [alloc.vec.Vec.with_capacity] using (loop _ rfl run).symm

/-- **What `place_flows` does**: each state goes to the place of its flow, and no place is written twice. -/
theorem place_flows_is {ids : Slice event.FlowId} {states : alloc.vec.Vec spray.SprayFlowState} {flows t : Slice (Option spray.SprayFlowState)}
    (run : cpu.end.place_flows ids states flows = ok (.Ok (), t)) :
    t.val.length = flows.val.length ∧ (∀ (i : Nat) s, flows.val[i]? = some (some s) → t.val[i]? = some (some s)) ∧
      ∀ (k : Nat) s, states.val[k]? = some s → ∃ f, ids.val[k]? = some f ∧ t.val[(index f).val]? = some (some s) := by
  have loop (n : Nat) : ∀ {states : alloc.vec.Vec spray.SprayFlowState} {flows : Slice (Option spray.SprayFlowState)}, states.val.length = n →
      cpu.end.place_flows_loop states ids flows = ok (.Ok (), t) →
      t.val.length = flows.val.length ∧ (∀ (i : Nat) s, flows.val[i]? = some (some s) → t.val[i]? = some (some s)) ∧
        ∀ (k : Nat) s, states.val[k]? = some s → ∃ f, ids.val[k]? = some f ∧ t.val[(index f).val]? = some (some s) := by
    induction n with
    | zero =>
      intro states flows size run
      have none' := List.eq_nil_of_length_eq_zero size
      rw [cpu.end.place_flows_loop.eq_def] at run
      simp only [alloc.vec.Vec.pop, none', List.getLast?_nil, bind_ok] at run
      cases same run
      exact ⟨rfl, fun _ _ h => h, fun k s at' => by simp [none'] at at'⟩
    | succ n ih =>
      intro states flows size run
      obtain ⟨front, last, is⟩ : ∃ front last, states.val = front ++ [last] := ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one size)).symm⟩
      rw [cpu.end.place_flows_loop.eq_def] at run
      obtain ⟨⟨o, rest⟩, pop, run⟩ := bound run
      obtain ⟨rfl, rest'⟩ : o = some last ∧ rest.val = front := by
        have pop := same pop
        refine ⟨(congrArg Prod.fst pop).symm.trans (show states.val.getLast? = _ by rw [is]; simp), (congrArg (fun p => p.2.val) pop).symm.trans ?_⟩
        refine (Slice.from_val _ _).trans ?_
        rw [is]; simp
      obtain ⟨f, read, run⟩ := bound run
      simp only [lift, bind_ok] at run
      split at run
      · simp at run
      next inside =>
      have inside : (index f).val < flows.val.length := by simpa [UScalar.le_equiv, index] using inside
      obtain ⟨free, look, run⟩ := bound run
      have look := slice_at look
      cases free with
      | some _ => simp [core.option.Option.is_some] at run
      | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨old, back⟩, lend, run⟩ := bound run
      obtain ⟨flows', put, run⟩ := bound run
      have now : flows'.val = flows.val.set (index f).val (some last) := by
        unfold Slice.index_mut_usize at lend
        obtain ⟨old', look', lend⟩ := bound lend
        cases same lend
        have look' := slice_at look'
        unfold Slice.update at put
        split at put
        · simp at put
        · cases same put; rw [Slice.from_val]; simp [index]
      obtain ⟨long, keep, all⟩ := ih (states := rest) (by rw [rest']; rw [is] at size; simpa using size) run
      have here : ids.val[front.length]? = some f := by
        have := slice_at read
        rwa [show (alloc.vec.Vec.len rest).val = front.length by simp [rest']] at this
      refine ⟨by rw [long, now, List.length_set], fun i s at' => keep i s ?_, fun k s at' => ?_⟩
      · rw [now, List.getElem?_set_ne]
        · exact at'
        · rintro rfl; exact absurd (look.symm.trans at') (by simp)
      · rw [is, List.getElem?_append] at at'
        split at at'
        · exact all k s (by rw [rest']; exact at')
        · next high =>
          have low := (List.getElem?_eq_some_iff.mp at').1
          have : k = front.length := by simp at low; omega
          subst this
          have : last = s := by simpa using at'
          subst this
          exact ⟨f, here, keep _ _ (by rw [now, List.getElem?_set_self inside])⟩
  exact loop _ rfl run

/-! ## One process -/

/-- The path choice of a packet, as the result has it. -/
def chosen (e : scalar.SprayPacketEntry) : spray.SprayPacketChoice := ⟨e.payload, e.value⟩

theorem choices_are {s : Slice scalar.SprayPacketEntry} {v : alloc.vec.Vec spray.SprayPacketChoice} (run : scalar.choices s = ok v) : v.val = s.val.map chosen := by
  have := over_slice (s := s) (loop := fun x i => scalar.choices_loop s x i) (f := fun r x => alloc.vec.Vec.push x (chosen r)) (fun x i => scalar.choices_loop.eq_1 ..) _ (i := 0#usize) rfl run
  rw [this.pushes (out := fun r => [chosen r]) fun p _ x y one => pushed one]
  simp [alloc.vec.Vec.with_capacity, ← List.map_eq_flatMap]

/-- The path choices `l` are those of the table `t`, in ascending order of the packets. -/
def Chooses (t : packet_store.PacketStore scalar.SprayPacketEntry) (l : List spray.SprayPacketChoice) : Prop :=
  (l.map (·.payload.val)).Pairwise (· < ·) ∧ ∀ c, c ∈ l ↔ ∃ e, storeMap choiceOf t c.payload.val = some e ∧ chosen e = c

/-- **What a sprayer has at the end.** -/
theorem finish_is {y : scalar.SprayRuntime} {ids : alloc.vec.Vec event.FlowId} {parts : result.SprayParts} (run : scalar.SprayRuntime.finish y = ok (ids, parts)) :
    (match y.flows with
      | .Empty => ids.val = [] ∧ parts.flows.val = []
      | .Dense flows _ => ids.val = [] ∧ parts.flows = flows
      | .Local ids' flows _ => ids = ids' ∧ parts.flows = flows) ∧
    (StoreInv choiceOf y.packets → Chooses y.packets parts.packets.val) := by
  unfold scalar.SprayRuntime.finish at run
  obtain ⟨⟨ids', flows⟩, table, run⟩ := bound run
  obtain ⟨v, list, run⟩ := bound run
  obtain ⟨w, take, run⟩ := bound run
  cases same run
  constructor
  · cases is : y.flows <;> rw [is] at table <;> cases same table <;> simp
  · intro inv
    have orders : StoreProof.Orders choiceOf (P.Insts.CoreOpsFunctionFnOnceTupleVecVec scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident)
        (packet_store.sort_by_payload scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident) := fun v out run => by_payload (fun _ => rfl) run
    obtain ⟨strict, all⟩ := StoreProof.store_sorted choiceInst choiceCopy inv orders list
    rw [Chooses, choices_are take]
    refine ⟨by simpa [List.map_map, chosen, Function.comp_def, choiceOf] using strict, fun c => ?_⟩
    rw [List.mem_map]
    constructor
    · rintro ⟨e, mem, rfl⟩
      exact ⟨e, (all _ e).mpr ⟨by simpa [alloc.vec.Vec.deref] using mem, rfl⟩, rfl⟩
    · rintro ⟨e, at', is⟩
      exact ⟨e, by simpa [alloc.vec.Vec.deref] using ((all _ e).mp at').1, is⟩

/-- A flow of the table of a process is in its list. -/
theorem flow_listed {y : scalar.SprayRuntime} {ids : alloc.vec.Vec event.FlowId} {parts : result.SprayParts} (run : scalar.SprayRuntime.finish y = ok (ids, parts)) {f : event.FlowId}
    {s c} (has : sprayed y.flows f = ok (some (s, c))) : ∃ k : Nat, parts.flows.val[k]? = some s ∧ ∀ g, ids.val[k]? = some g → g = f := by
  have lists := (finish_is run).1
  cases is : y.flows with
  | Empty => rw [is, sprayed, scalar.SprayFlowStore.flow_mut] at has; simp only [bind_ok] at has; cases same has
  | Dense fl ca =>
    rw [is] at has lists
    rw [RoundProof.Opening.sprayed_dense] at has
    obtain ⟨a, at', rest⟩ := Option.bind_eq_some_iff.mp (same has)
    obtain ⟨b, _, eq⟩ := Option.map_eq_some_iff.mp rest
    cases eq
    exact ⟨_, by rw [lists.2]; exact at', fun g at' => by rw [lists.1] at at'; simp at at'⟩
  | Local ids' fl ca =>
    rw [is] at has lists
    obtain ⟨rfl, eq⟩ := lists
    simp only [sprayed, scalar.SprayFlowStore.flow_mut] at has
    obtain ⟨⟨o, back⟩, run, has⟩ := bound has
    cases same has
    obtain ⟨k, _, run⟩ := bound run
    split at run
    swap
    · cases same run
    obtain ⟨g, own, run⟩ := bound run
    obtain ⟨b, ask, run⟩ := bound run
    split at run
    swap
    · cases same run
    next yes =>
    have ask : g = f := by
      have := yes ▸ ask
      simpa [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] using this
    refine ⟨k.val, ?_, fun g' at' => ?_⟩
    · rw [eq]
      obtain ⟨⟨a, back₁⟩, lend, run⟩ := bound run
      obtain ⟨⟨a', back₂⟩, _, run⟩ := bound run
      cases same run
      exact (LocalProof.mut_get lend).1
    · exact (Option.some.inj ((vec_at own).symm.trans at')).symm.trans ask

/-! ## All processes -/

/-- **What `join_sprayed` returns**: one state for each of the `n` flows, that of the process that has the flow, and the path choices of all processes. -/
theorem join_sprayed_is {n : Usize} {ys : alloc.vec.Vec scalar.SprayRuntime} {parts : result.SprayParts} (stores : ∀ y ∈ ys.val, StoreInv choiceOf y.packets)
    (run : cpu.end.join_sprayed n ys = ok (.Ok parts)) :
    parts.flows.val.length = n.val ∧ (∀ y ∈ ys.val, ∀ f s c, sprayed y.flows f = ok (some (s, c)) → parts.flows.val[(index f).val]? = some s) ∧
      (parts.packets.val.map (·.payload.val)).Pairwise (· < ·) ∧
      ∀ c, c ∈ parts.packets.val ↔ ∃ y ∈ ys.val, ∃ e, storeMap choiceOf y.packets c.payload.val = some e ∧ chosen e = c := by
  have loop (k : Nat) : ∀ {it : alloc.vec.into_iter.IntoIter scalar.SprayRuntime} {flows : alloc.vec.Vec (Option spray.SprayFlowState)} {packets departed : alloc.vec.Vec spray.SprayPacketChoice},
      it.val.length = k → (∀ y ∈ it.val, StoreInv choiceOf y.packets) → cpu.end.join_sprayed_loop it flows packets departed = ok (.Ok parts) →
      parts.flows.val.length = flows.val.length ∧ (∀ (i : Nat) s, flows.val[i]? = some (some s) → parts.flows.val[i]? = some s) ∧
        (∀ y ∈ it.val, ∀ f s c, sprayed y.flows f = ok (some (s, c)) → parts.flows.val[(index f).val]? = some s) ∧
        (parts.packets.val.map (·.payload.val)).Pairwise (· < ·) ∧
        ∀ c, c ∈ parts.packets.val ↔ c ∈ packets.val ∨ ∃ y ∈ it.val, ∃ e, storeMap choiceOf y.packets c.payload.val = some e ∧ chosen e = c := by
    induction k with
    | zero =>
      intro it flows packets departed size _ run
      have none' := List.eq_nil_of_length_eq_zero size
      rw [cpu.end.join_sprayed_loop.eq_def, next_none none'] at run
      simp only [bind_ok] at run
      obtain ⟨⟨r, sorted⟩, sort, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨r, every, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      rcases carried branch with ⟨all, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      cases same run
      have every := every_flow_is every
      obtain ⟨strict, members⟩ := sort_packets_is (pay := (·.payload)) (fun _ => rfl) (fun a b run => by
        simp only [core.cmp.PartialEq.ne.default, spray.SprayPacketChoice.Insts.CoreCmpPartialEqSprayPacketChoice.eq,
          event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at run
        cases a; cases b
        split at run <;> simp_all) sort
      refine ⟨by rw [every, List.length_map], fun i s at' => ?_, by simp [none'], strict, fun c => by simp [members, none']⟩
      rw [every, List.getElem?_map] at at'
      obtain ⟨_, is, eq⟩ := Option.map_eq_some_iff.mp at'
      cases eq; exact is
    | succ k ih =>
      intro it flows packets departed size stores run
      obtain ⟨y, l, is⟩ := List.exists_cons_of_length_eq_add_one size
      obtain ⟨it', step, rest⟩ := next_some is
      rw [cpu.end.join_sprayed_loop.eq_def, step] at run
      simp only [bind_ok] at run
      obtain ⟨⟨ids, mine⟩, finish, run⟩ := bound run
      simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at run
      obtain ⟨⟨r, flows'⟩, place, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨⟨packets', _⟩, more, run⟩ := bound run
      obtain ⟨⟨departed', _⟩, _, run⟩ := bound run
      obtain ⟨long, keep, put⟩ := place_flows_is place
      obtain ⟨long', keep', all, strict, members⟩ := ih (it := it') (by rw [rest]; rw [is] at size; simpa using size) (fun y mem => stores y (by rw [is]; rw [rest] at mem; exact List.mem_cons_of_mem _ mem)) run
      refine ⟨long'.trans long, fun i s at' => keep' i s (keep i s at'), fun z mem f s c has => ?_, strict, fun c => ?_⟩
      · rw [is] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · obtain ⟨j, at', one⟩ := flow_listed finish has
          obtain ⟨g, named, there⟩ := put j s at'
          cases one g (by simpa [alloc.vec.Vec.deref, Slice.from_val] using named)
          exact keep' _ _ there
        · exact all z (by rw [rest]; exact mem) f s c has
      · have own := ((finish_is finish).2 (stores y (by rw [is]; exact List.mem_cons_self))).2
        rw [members, appended more, List.mem_append, own, rest, is]
        simp only [List.mem_cons, exists_eq_or_imp]
        exact or_assoc
  unfold cpu.end.join_sprayed at run
  obtain ⟨flows, free, run⟩ := bound run
  obtain ⟨it, start, run⟩ := bound run
  cases same start
  obtain ⟨long, _, all, strict, members⟩ := loop _ rfl stores run
  exact ⟨by rw [long, absent_is free, List.length_replicate], all, strict, fun c => by simpa using members c⟩

end EndCode
