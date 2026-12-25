import Proof.Dispatch.Route
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.Sizes
import Proof.Dispatch.Armed

/-! # The table of selective records at a host

A step of a selective pair writes back the record that it found in the host's table. The table then has the same flows, a
search finds the same records for all other flows (`records_kept`), and for this flow the new one (`found_before`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

abbrev Record := roce_selective.RoceSelectiveSenderState

/-- **A search finds the same place** after one entry was rewritten that keeps its flow. -/
theorem place_kept {items items' : Slice Record} (same' : ∀ i : Nat, (items'.val[i]?).map (·.flow) = (items.val[i]?).map (·.flow))
    {flow : event.FlowId} {o : Option Usize}
    (run : scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items' flow = ok o) :
    scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow = ok o := by
  have length : items'.val.length = items.val.length := by
    have := congrArg List.length (List.ext_getElem? (l₁ := items'.val.map (·.flow)) (l₂ := items.val.map (·.flow))
      fun i => by simpa only [List.getElem?_map] using same' i)
    simpa using this
  have reads : ∀ {i : Usize} {t : Record}, Slice.index_usize items' i = ok t →
      ∃ t', Slice.index_usize items i = ok t' ∧ t'.flow = t.flow := by
    intro i t read
    have at' := DispatchProof.Route.slice_at read
    have one := same' i.val
    rw [at'] at one
    obtain ⟨t', here, eq⟩ := Option.map_eq_some_iff.mp one.symm
    exact ⟨t', by unfold Slice.index_usize; simp [here], eq⟩
  have loop : ∀ low high, Holds (scalar.flow_position_loop
      roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items' flow low high) fun res =>
      scalar.flow_position_loop roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow low high =
        ok res := by
    refine scalar.flow_position_loop.fixpoint_induct _ items' flow
      (fun loop => ∀ low high, Holds (loop low high) fun res =>
        scalar.flow_position_loop roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow low
          high = ok res) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step low high res run
      beta_reduce at run
      rw [scalar.flow_position_loop]
      split at run
      · rename_i less
        rw [ite_eq_left less]
        obtain ⟨_, one, run⟩ := bound run
        obtain ⟨_, two, run⟩ := bound run
        obtain ⟨_, three, run⟩ := bound run
        obtain ⟨t, read, run⟩ := bound run
        obtain ⟨t', read', eq⟩ := reads read
        obtain ⟨f, called, run⟩ := bound run
        have called' : scalar.OfFlow.flow roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow t' = ok f := by
          rw [← called]
          simp only [
            roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, eq]
        rw [one, bind_ok, two, bind_ok, three, bind_ok, read', bind_ok, called', bind_ok]
        split at run
        · rename_i below
          rw [ite_eq_left below]
          obtain ⟨_, four, run⟩ := bound run
          rw [four, bind_ok]
          exact step _ _ _ run
        · rename_i below
          rw [ite_eq_right below]
          exact step _ _ _ run
      · rename_i less
        rw [ite_eq_right less]; exact run
  unfold scalar.flow_position at run ⊢
  have len : Slice.len items' = Slice.len items := UScalar.eq_of_val_eq (by simpa using length)
  rw [len] at run
  obtain ⟨⟨f, low⟩, search, run⟩ := bound run
  dsimp only at run ⊢
  rw [loop _ _ _ search, bind_ok]
  change (if low < Slice.len items then _ else _) = _ at run
  change (if low < Slice.len items then _ else _) = _
  split at run
  · rename_i less
    rw [ite_eq_left less]
    obtain ⟨t, read, run⟩ := bound run
    obtain ⟨t', read', eq⟩ := reads read
    obtain ⟨f', called, run⟩ := bound run
    have called' : scalar.OfFlow.flow roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow t' = ok f' := by
      rw [← called]
      simp only [
        roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, eq]
    rw [read', bind_ok]
    exact (congrArg (fun m => Aeneas.Std.bind m _) called').trans ((bind_ok _ _).trans run)
  · rename_i less
    rw [ite_eq_right less]; exact run

/-- **The record that was found, rewritten.** The table has the same flows, and a search in it
    finds the record that the old table has for this flow, or the new one in place of `s`. -/
theorem found_before {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {s s' : Record} {back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back)) (keeps : s'.flow = s.flow) :
    recorded (back (some s')) = recorded sel ∧
      (∀ {other o back'}, scalar.selective.find_sender_mut (back (some s')) other = ok (o, back') →
        ∃ o0 back0, scalar.selective.find_sender_mut sel other = ok (o0, back0) ∧ Option.Rel (fun a b => a = b ∨ a = s ∧ b = s') o0 o) ∧
      ∃ back', scalar.selective.find_sender_mut (back (some s')) flow = ok (some s', back') := by
  cases sel with
  | none => cases same found
  | some state =>
  unfold scalar.selective.find_sender_mut at found
  dsimp only at found
  obtain ⟨o, search, found⟩ := bound found
  cases o with
  | none => cases same found
  | some position =>
  dsimp only at found
  obtain ⟨⟨s0, put⟩, index, found⟩ := bound found
  have e := same found
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold Slice.index_mut_usize at index
  obtain ⟨s1, read, index⟩ := bound index
  have e := same index
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have at' := DispatchProof.Route.slice_at read
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
  dsimp only
  have value : (state.senders.set position s').val = state.senders.val.set position.val s' := Slice.set_val_eq _ _ _
  have flows : ∀ i : Nat, ((state.senders.set position s').val[i]?).map (·.flow) = (state.senders.val[i]?).map (·.flow) := by
    intro i
    rw [value]
    by_cases here : position.val = i
    · subst here
      rw [List.getElem?_set_self inside, at']; exact congrArg some keeps
    · rw [List.getElem?_set_ne here]
  have entry : ∀ (p : Usize) (t : Record), Slice.index_usize (state.senders.set position s') p = ok t →
      ∃ t0, Slice.index_usize state.senders p = ok t0 ∧ (t0 = t ∨ t0 = s1 ∧ t = s') := by
    intro p t got
    have now := DispatchProof.Route.slice_at got
    rw [value] at now
    by_cases here : position.val = p.val
    · obtain rfl := UScalar.eq_of_val_eq here
      rw [List.getElem?_set_self inside] at now
      obtain rfl := Option.some.inj now
      exact ⟨_, read, .inr ⟨rfl, rfl⟩⟩
    · rw [List.getElem?_set_ne here] at now
      exact ⟨t, by unfold Slice.index_usize; simp [now], .inl rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold recorded
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [value]; exact List.ext_getElem? fun i => by simpa only [List.getElem?_map, value] using flows i
  · intro other o back' run
    unfold scalar.selective.find_sender_mut at run ⊢
    dsimp only at run ⊢
    obtain ⟨o1, search', run⟩ := bound run
    rw [place_kept flows search', bind_ok]
    cases o1 with
    | none => obtain ⟨rfl, _⟩ := Prod.mk.inj (same run); exact ⟨_, _, rfl, .none⟩
    | some p =>
      dsimp only at run ⊢
      obtain ⟨⟨t, put⟩, index', run⟩ := bound run
      obtain ⟨rfl, _⟩ := Prod.mk.inj (same run)
      unfold Slice.index_mut_usize at index' ⊢
      obtain ⟨t1, got, index'⟩ := bound index'
      obtain ⟨rfl, _⟩ := Prod.mk.inj (same index')
      obtain ⟨t0, was, kin'⟩ := entry p t1 got
      rw [was]
      exact ⟨_, _, by simp only [bind_tc_ok, bind_ok, uncurry]; rfl, .some kin'⟩
  · unfold scalar.selective.find_sender_mut
    dsimp only
    rw [place_kept (items := state.senders.set position s') (fun i => (flows i).symm) search, bind_ok]
    unfold Slice.index_mut_usize
    have now : Slice.index_usize (state.senders.set position s') position = ok s' := by
      unfold Slice.index_usize; simp [value, inside]
    dsimp only
    rw [now]
    exact ⟨_, by simp only [bind_tc_ok, bind_ok, uncurry]; rfl⟩

/-- The search finds a record of the flow that it looks for. -/
private theorem record_flow {items : Slice Record} {flow : event.FlowId} {position : Usize}
    (run : scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow =
      ok (some position)) : ∃ t, items.val[position.val]? = some t ∧ t.flow = flow := by
  obtain ⟨t, at', named⟩ := position_flow run
  exact ⟨t, at', same named⟩

private theorem found_in {old new : roce_selective.HostSelectiveRoceState} {place : Nat} {flow f : event.FlowId}
    (flows : ∀ i : Nat, (old.senders.val[i]?).map (·.flow) = (new.senders.val[i]?).map (·.flow))
    (others : ∀ i : Nat, i ≠ place → new.senders.val[i]? = old.senders.val[i]?)
    (here : ∀ t, old.senders.val[place]? = some t → t.flow = flow) (other : f ≠ flow) {t back}
    (run : scalar.selective.find_sender_mut (some old) f = ok (some t, back)) :
    ∃ back', scalar.selective.find_sender_mut (some new) f = ok (some t, back') := by
  unfold scalar.selective.find_sender_mut at run ⊢
  dsimp only at run ⊢
  obtain ⟨o, search, run⟩ := bound run
  rw [place_kept flows search, bind_ok]
  cases o with
  | none => cases same run
  | some p =>
    obtain ⟨u, at', named⟩ := record_flow search
    have away : p.val ≠ place := fun eq => other (named.symm.trans (here u (eq ▸ at')))
    dsimp only at run ⊢
    obtain ⟨⟨t', put⟩, index, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, -⟩ := e
    unfold Slice.index_mut_usize at index ⊢
    obtain ⟨t1, got, index⟩ := bound index
    obtain ⟨rfl, -⟩ := Prod.mk.inj (same index)
    have now := DispatchProof.Route.slice_at got
    have got' : Slice.index_usize new.senders p = ok t1 := by
      unfold Slice.index_usize; simp [others _ away, now]
    rw [got']
    exact ⟨_, by simp only [bind_tc_ok, bind_ok, uncurry]; rfl⟩

/-- **To write back the record of one flow** keeps the records of the other flows. -/
theorem records_kept {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {s s' : Record} {back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back)) (keeps : s'.flow = s.flow) {f : event.FlowId}
    (other : f ≠ flow) : recordFor (back (some s')) f = recordFor sel f := by
  cases sel with
  | none => cases same found
  | some state =>
  unfold scalar.selective.find_sender_mut at found
  dsimp only at found
  obtain ⟨o, search, found⟩ := bound found
  cases o with
  | none => cases same found
  | some position =>
  obtain ⟨u, at', named⟩ := record_flow search
  dsimp only at found
  obtain ⟨⟨s0, put⟩, index, found⟩ := bound found
  have e := same found
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold Slice.index_mut_usize at index
  obtain ⟨s1, read, index⟩ := bound index
  have e := same index
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl := Option.some.inj (at'.symm.trans (DispatchProof.Route.slice_at read))
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
  dsimp only
  let new : roce_selective.HostSelectiveRoceState := { state with senders := state.senders.set position s' }
  change recordFor (some new) f = _
  have value : new.senders.val = state.senders.val.set position.val s' := Slice.set_val_eq _ _ _
  have others : ∀ i : Nat, i ≠ position.val → new.senders.val[i]? = state.senders.val[i]? := fun i ne => by
    rw [value, List.getElem?_set_ne ne.symm]
  have mine : new.senders.val[position.val]? = some s' := by rw [value, List.getElem?_set_self inside]
  have flows : ∀ i : Nat, (new.senders.val[i]?).map (·.flow) = (state.senders.val[i]?).map (·.flow) := fun i => by
    by_cases here : i = position.val
    · subst here; rw [mine, at']; exact congrArg some keeps
    · rw [others i here]
  have forth := fun {t back} => found_in (old := state) (new := new) (t := t) (back := back) (fun i => (flows i).symm) others
    (fun t is => by rw [at'] at is; exact Option.some.inj is ▸ named) other
  have back' := fun {t back} => found_in (old := new) (new := state) (t := t) (back := back) flows (fun i ne => (others i ne).symm)
    (fun t is => by rw [mine] at is; exact Option.some.inj is ▸ keeps.trans named) other
  cases one : recordFor (some state) f with
  | some t =>
    unfold recordFor at one
    split at one
    · rename_i has
      obtain ⟨b, look⟩ := has.choose_spec
      obtain ⟨_, look⟩ := forth look
      rw [recordFor_some look]; exact one
    · cases one
  | none =>
    cases two : recordFor (some new) f with
    | none => rfl
    | some t =>
      unfold recordFor at two
      split at two
      · rename_i has
        obtain ⟨b, look⟩ := has.choose_spec
        obtain ⟨_, look⟩ := back' look
        rw [recordFor_some look] at one; cases one
      · cases two

end DispatchProof.HostArm
