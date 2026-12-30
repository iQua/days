import Proof.Dispatch.Route
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.Sizes
import Proof.Dispatch.RecordSearch

/-! # The table of selective records at a host

A step of a selective pair writes back the record that it found in the host's table. The table then has the same flows, a
search finds the same records for all other flows (`WrotePair.others`), and for this flow the new one (`found_before`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

abbrev Record := roce_selective.RoceSelectiveSenderState

/-- **A search finds the same place** after one entry was rewritten that keeps its flow. -/
theorem position_kept {T : Type} (inst : scalar.OfFlow T) (key : T → event.FlowId)
    (readsFlow : ∀ t, inst.flow t = ok (key t)) {items items' : Slice T}
    (same' : ∀ i : Nat, (items'.val[i]?).map key = (items.val[i]?).map key)
    {flow : event.FlowId} {o : Option Usize}
    (run : scalar.flow_position inst items' flow = ok o) :
    scalar.flow_position inst items flow = ok o := by
  have length : items'.val.length = items.val.length := by
    have := congrArg List.length (List.ext_getElem? (l₁ := items'.val.map key) (l₂ := items.val.map key)
      fun i => by simpa only [List.getElem?_map] using same' i)
    simpa using this
  have reads : ∀ {i : Usize} {t : T}, Slice.index_usize items' i = ok t →
      ∃ t', Slice.index_usize items i = ok t' ∧ key t' = key t := by
    intro i t read
    have at' := DispatchProof.Route.slice_at read
    have one := same' i.val
    rw [at'] at one
    obtain ⟨t', here, eq⟩ := Option.map_eq_some_iff.mp one.symm
    exact ⟨t', by unfold Slice.index_usize; simp [here], eq⟩
  have loop : ∀ low high, Holds (scalar.flow_position_loop
      inst items' flow low high) fun res =>
      scalar.flow_position_loop inst items flow low high =
        ok res := by
    refine scalar.flow_position_loop.fixpoint_induct _ items' flow
      (fun loop => ∀ low high, Holds (loop low high) fun res =>
        scalar.flow_position_loop inst items flow low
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
        have called' : scalar.OfFlow.flow inst t' = ok f := by
          rw [← called, readsFlow, readsFlow, eq]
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
    have called' : scalar.OfFlow.flow inst t' = ok f' := by
      rw [← called, readsFlow, readsFlow, eq]
    rw [read', bind_ok]
    exact (congrArg (fun m => Aeneas.Std.bind m _) called').trans ((bind_ok _ _).trans run)
  · rename_i less
    rw [ite_eq_right less]; exact run

/-- The sender lookup specializes the common flow search. -/
theorem place_kept {items items' : Slice Record} (same' : ∀ i : Nat, (items'.val[i]?).map (·.flow) = (items.val[i]?).map (·.flow))
    {flow : event.FlowId} {o : Option Usize}
    (run : scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items' flow = ok o) :
    scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow = ok o :=
  position_kept _ (·.flow) (fun _ => rfl) same' run

/-- A mutable lookup lends the sender and controller together. Returning the pair changes neither
    any other sender nor anything on the receiving side, even on a host that mixes the two modes. -/
structure WrotePair (sel next : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId)
    (s : Record) (c : Option nscc.NsccSender) : Prop where
  records : recorded next = recorded sel
  record : recordFor next flow = some s
  others : ∀ f, f ≠ flow → recordFor next f = recordFor sel f
  control : controlFor next flow = c
  controls : ∀ f, f ≠ flow → controlFor next f = controlFor sel f
  receivers : next.map (·.receivers) = sel.map (·.receivers)
  received : ∀ f, receivedFor next f = receivedFor sel f

open SelectiveProof (rowsOf controlOf)

theorem Counted.of_record {sel sel' : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    (eq : recordFor sel' g.flow = recordFor sel g.flow) (h : Counted sel g) : Counted sel' g := by
  apply h.of_search
  rw [record_search, record_search sel, eq]

private theorem after_set {old new : roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {position : Usize} {s s' : Record} {c' : Option nscc.NsccSender}
    (search : scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow
      old.senders flow = ok (some position))
    (read : old.senders.index_usize position = ok s) (keeps : s'.flow = s.flow)
    (put : SelectiveProof.SenderPut old flow (old.senders.set position s') c' new) :
    WrotePair (some old) (some new) flow s' c' := by
  have at' := DispatchProof.Route.slice_at read
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
  have value : new.senders.val = old.senders.val.set position.val s' := by
    unfold roce_selective.HostSelectiveRoceState.senders
    rw [put.rows]
    exact Slice.set_val_eq _ _ _
  have recv : new.receivers = old.receivers := by
    unfold roce_selective.HostSelectiveRoceState.receivers
    rw [put.rows]
  have flows : ∀ i : Nat, (new.senders.val[i]?).map (·.flow) = (old.senders.val[i]?).map (·.flow) := by
    intro i
    rw [value]
    by_cases here : position.val = i
    · subst here
      rw [List.getElem?_set_self inside, at']; exact congrArg some keeps
    · rw [List.getElem?_set_ne here]
  refine ⟨?_, ?_, fun f away => ?_, put.control, put.others, congrArg some recv, put.received⟩
  · simp only [recorded, Option.map_some, recv, Option.some.injEq, Prod.mk.injEq, and_true]
    exact List.ext_getElem? fun i => by simpa only [List.getElem?_map] using flows i
  · apply recordFor_of
    have now := place_kept (items := new.senders) (fun i => (flows i).symm) search
    have got : new.senders.index_usize position = ok s' := by
      unfold Slice.index_usize; simp [value, inside]
    unfold roce_selective.HostSelectiveRoceState.senders at now got
    simp only [scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok, now, got]
  · obtain ⟨p, was⟩ := search_ends old f
    have now := place_kept (items := new.senders) (fun i => (flows i).symm) was
    unfold roce_selective.HostSelectiveRoceState.senders at now was
    simp only [recordFor, scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok, now, was]
    cases p with
    | none => rfl
    | some i =>
      have ne : position.val ≠ i.val := by
        intro eq
        obtain rfl := UScalar.eq_of_val_eq eq
        obtain ⟨t, here, named⟩ := position_flow was
        obtain ⟨t', here', named'⟩ := position_flow search
        cases Option.some.inj (here.symm.trans here')
        exact away (same (named.symm.trans named'))
      unfold roce_selective.HostSelectiveRoceState.senders at value
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, value, List.getElem?_set_ne ne]

/-- **The record that was found, rewritten.** A controller cannot appear or disappear. -/
theorem found_before {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {s s' : Record} {c c' : Option nscc.NsccSender} {back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some (s, c), back)) (keeps : s'.flow = s.flow)
    (shape : c'.isSome = c.isSome) : WrotePair sel (back (some (s', c'))) flow s' c' := by
  cases sel with
  | none => cases same found
  | some state =>
    obtain ⟨put, parts, _, changed⟩ := SelectiveProof.sender_parts_refines state flow
    simp only [scalar.selective.find_sender_mut, parts, bind_ok, uncurry] at found
    obtain ⟨o, search, found⟩ := bound found
    cases o with
    | none => cases same found
    | some position =>
      obtain ⟨⟨t, set⟩, index, found⟩ := bound found
      unfold Slice.index_mut_usize at index
      obtain ⟨s0, read, index⟩ := bound index
      cases same index
      simp only [uncurry, ok.injEq, Prod.mk.injEq, Option.some.injEq] at found
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := found
      exact after_set search read keeps (changed _ _ shape)

end DispatchProof.HostArm
