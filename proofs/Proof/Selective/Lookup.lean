import Proof.Time.Funs

/-!
# The rows of one flow at a host

A host has a sorted table of senders and one of receivers. A host with a pair under NSCC has two more maps, from the flow to its
controller and to the bytes that its receiver has counted. `find_sender_mut` and `find_receiver_mut` give the row of a flow with the entry
of the same flow. A host can have pairs with NSCC and pairs without it, so a row says nothing about the map: only the entry does.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective
open alloc.collections.btree.map (BTreeMap)

/-! ## A map from flows -/

/-- What the map has under the flow. -/
def entry {V : Type} (m : BTreeMap event.FlowId V alloc.alloc.Global) (f : event.FlowId) : Option V :=
  (m.entries.find? fun e => decide (e.1 = f)).map (·.2)

private theorem compared (a b : event.FlowId) : event.FlowId.Insts.CoreCmpOrd.cmp a b = ok (compare a.val b.val) := rfl

private theorem split_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    (Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok none ∧ ∀ e ∈ es, e.1 ≠ k) ∨
    ∃ before w after, Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es =
      ok (some (before, k, w, after)) ∧ es = before ++ (k, w) :: after ∧ ∀ e ∈ before, e.1 ≠ k := by
  induction es with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases eq : k = t
    · subst eq
      refine .inr ⟨[], w, es, ?_, rfl, by simp⟩
      simp only [Entries.split, bind_ok, compared, Nat.compare_eq_eq.mpr]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h))
      rcases ih with ⟨run, absent⟩ | ⟨before, v, after, run, rfl, first⟩
      · refine .inl ⟨by simp only [Entries.split, bind_ok, compared, run], ?_⟩
        intro e mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact fun h => eq h.symm
        · exact absent e mem
      · refine .inr ⟨(t, w) :: before, v, after, by simp only [Entries.split, bind_ok, compared, run], rfl, ?_⟩
        intro e mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact fun h => eq h.symm
        · exact first e mem

/-- **`get_mut` gives the entry of the flow.** Writing it back unchanged gives the same map. Writing another value changes only it. -/
theorem entry_mut {V : Type} (m : BTreeMap event.FlowId V alloc.alloc.Global) (f : event.FlowId) :
    ∃ back, BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.FlowId)
        event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m f = ok (entry m f, back) ∧
      back (entry m f) = m ∧
      ∀ v, (entry m f).isSome → entry (back (some v)) f = some v ∧ ∀ g, g ≠ f → entry (back (some v)) g = entry m g := by
  have look : (core.borrow.Borrow.Blanket event.FlowId).borrow = ok := rfl
  unfold BTreeMap.get_mut
  rw [look]
  rcases split_flow f m.entries with ⟨run, absent⟩ | ⟨before, w, after, run, eq, first⟩
  · have none_ : entry m f = none := by
      unfold entry
      rw [List.find?_eq_none.mpr fun e mem => by simp [absent e mem]]
      rfl
    simp only [run, none_, bind_ok]
    exact ⟨fun _ => m, rfl, rfl, by simp⟩
  · have find : ∀ v g, (before ++ (f, v) :: after).find? (fun e => decide (e.1 = g)) =
        if g = f then some (f, v) else (before ++ (f, w) :: after).find? (fun e => decide (e.1 = g)) := by
      intro v g
      rw [List.find?_append, List.find?_append]
      split
      · rename_i same; subst same
        rw [List.find?_eq_none.mpr fun e mem => by simp [first e mem]]
        simp
      · rename_i other
        simp [List.find?_cons, show decide (f = g) = false from decide_eq_false (Ne.symm other)]
    have found : entry m f = some w := by
      unfold entry
      rw [eq, find w f]
      simp
    simp only [run, found, bind_ok]
    refine ⟨_, rfl, ?_, fun v _ => ⟨?_, fun g other => ?_⟩⟩
    · exact congrArg BTreeMap.mk eq.symm
    · show Option.map _ (List.find? _ (before ++ (f, v) :: after)) = _
      rw [find v f]; simp
    · show Option.map _ (List.find? _ (before ++ (f, v) :: after)) = Option.map _ (List.find? _ m.entries)
      rw [find v g, ite_eq_right other, eq]

/-! ## The two forms of a host -/

def rowsOf : HostSelectiveRoceState → SelectiveRows
  | .Plain rows => rows
  | .WithNscc both => both.1

def tableOf : HostSelectiveRoceState → Option NsccHost
  | .Plain _ => none
  | .WithNscc both => some both.2

/-- The controller of the sender of a flow, if it has one. -/
def controlOf (h : HostSelectiveRoceState) (f : event.FlowId) : Option nscc.NsccSender :=
  (tableOf h).bind fun t => entry t.senders f

/-- The bytes that the receiver of a flow has counted, if its pair has NSCC. -/
def receivedOf (h : HostSelectiveRoceState) (f : event.FlowId) : Option U64 :=
  (tableOf h).bind fun t => entry t.received f

theorem deref_refines (h : HostSelectiveRoceState) :
    HostSelectiveRoceState.Insts.CoreOpsDerefDerefSelectiveRows.deref h = ok (rowsOf h) := by
  cases h <;> rfl

/-- `next` differs from `h` only in the table of the senders and in the controller of `f`, which is now `c`. -/
structure SenderPut (h : HostSelectiveRoceState) (f : event.FlowId) (senders : Slice RoceSelectiveSenderState)
    (c : Option nscc.NsccSender) (next : HostSelectiveRoceState) : Prop where
  rows : rowsOf next = { rowsOf h with senders }
  table : (tableOf next).isSome = (tableOf h).isSome
  control : controlOf next f = c
  others : ∀ g, g ≠ f → controlOf next g = controlOf h g
  received : ∀ g, receivedOf next g = receivedOf h g

theorem sender_parts_refines (h : HostSelectiveRoceState) (f : event.FlowId) :
    ∃ back, h.sender_parts f = ok ((rowsOf h, controlOf h f), back) ∧ back (rowsOf h, controlOf h f) = h ∧
      ∀ senders c, c.isSome = (controlOf h f).isSome → SenderPut h f senders c (back ({ rowsOf h with senders }, c)) := by
  cases h with
  | Plain rows =>
    refine ⟨_, rfl, rfl, fun senders c same => ?_⟩
    obtain rfl : c = none := Option.isSome_eq_false_iff.mp same |> Option.isNone_iff_eq_none.mp
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | WithNscc both =>
    obtain ⟨rows, table⟩ := both
    obtain ⟨back, run, same, put⟩ := entry_mut table.senders f
    unfold HostSelectiveRoceState.sender_parts
    simp only [uncurry_apply_pair, run, bind_ok]
    refine ⟨_, rfl, ?_, fun senders c some_ => ?_⟩
    · show HostSelectiveRoceState.WithNscc (rows, { table with senders := back (entry table.senders f) }) = _
      rw [same]
    · change c.isSome = (entry table.senders f).isSome at some_
      cases c with
      | none =>
        have gone : entry table.senders f = none := by simpa using some_.symm
        have still : back none = table.senders := by rw [← gone]; exact same
        exact ⟨rfl, rfl, by show entry (back none) f = none; rw [still, gone],
          fun g _ => by show entry (back none) g = entry table.senders g; rw [still], fun _ => rfl⟩
      | some v =>
        obtain ⟨mine, rest⟩ := put v (by rw [← some_]; rfl)
        exact ⟨rfl, rfl, mine, rest, fun _ => rfl⟩

/-- `next` differs from `h` only in the table of the receivers and in the bytes that `f` has received, which are now `c`. -/
structure ReceiverPut (h : HostSelectiveRoceState) (f : event.FlowId) (receivers : Slice RoceSelectiveReceiverState)
    (c : Option U64) (next : HostSelectiveRoceState) : Prop where
  rows : rowsOf next = { rowsOf h with receivers }
  table : (tableOf next).isSome = (tableOf h).isSome
  received : receivedOf next f = c
  others : ∀ g, g ≠ f → receivedOf next g = receivedOf h g
  control : ∀ g, controlOf next g = controlOf h g

theorem receiver_parts_refines (h : HostSelectiveRoceState) (f : event.FlowId) :
    ∃ back, h.receiver_parts f = ok ((rowsOf h, receivedOf h f), back) ∧ back (rowsOf h, receivedOf h f) = h ∧
      ∀ receivers c, c.isSome = (receivedOf h f).isSome →
        ReceiverPut h f receivers c (back ({ rowsOf h with receivers }, c)) := by
  cases h with
  | Plain rows =>
    refine ⟨_, rfl, rfl, fun receivers c same => ?_⟩
    obtain rfl : c = none := Option.isSome_eq_false_iff.mp same |> Option.isNone_iff_eq_none.mp
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | WithNscc both =>
    obtain ⟨rows, table⟩ := both
    obtain ⟨back, run, same, put⟩ := entry_mut table.received f
    unfold HostSelectiveRoceState.receiver_parts
    simp only [uncurry_apply_pair, run, bind_ok]
    refine ⟨_, rfl, ?_, fun receivers c some_ => ?_⟩
    · show HostSelectiveRoceState.WithNscc (rows, { table with received := back (entry table.received f) }) = _
      rw [same]
    · change c.isSome = (entry table.received f).isSome at some_
      cases c with
      | none =>
        have gone : entry table.received f = none := by simpa using some_.symm
        have still : back none = table.received := by rw [← gone]; exact same
        exact ⟨rfl, rfl, by show entry (back none) f = none; rw [still, gone],
          fun g _ => by show entry (back none) g = entry table.received g; rw [still], fun _ => rfl⟩
      | some v =>
        obtain ⟨mine, rest⟩ := put v (by rw [← some_]; rfl)
        exact ⟨rfl, rfl, mine, rest, fun _ => rfl⟩

/-! ## The row and the entry together -/

private theorem bound {α β : Type} {x : Result α} {k : α → Result β} {y : β} (h : Aeneas.Std.bind x k = ok y) :
    ∃ a, x = ok a ∧ k a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa only [bind_ok] using h⟩
  | vis | div => simp at h

private theorem slot {α : Type} {xs : Slice α} {i : Usize} {x : α} {put : α → Slice α}
    (run : xs.index_mut_usize i = ok (x, put)) :
    xs.val[i.val]? = some x ∧ xs.index_usize i = ok x ∧ put = xs.set i ∧ xs.set i x = xs := by
  unfold Slice.index_mut_usize at run
  obtain ⟨y, got, eq⟩ := bound run
  rw [ok.injEq] at eq
  cases eq
  have read : xs.val[i.val]? = some x := by
    have := got
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at this
    cases hf : xs.val[i.val]? <;> simp [hf] at this ⊢
    exact this
  obtain ⟨hi, value⟩ := List.getElem?_eq_some_iff.mp read
  exact ⟨read, got, rfl, by rw [Slice.eq_iff]; simp [← value]⟩

/-- **The sender of a flow, with its controller.** Writing both back unchanged gives the same host. Writing others changes only the row
and the controller of this flow. A controller does not appear or disappear. -/
theorem find_sender_spec {sel : Option HostSelectiveRoceState} {f : event.FlowId} {s : RoceSelectiveSenderState}
    {c : Option nscc.NsccSender} {back} (run : scalar.selective.find_sender_mut sel f = ok (some (s, c), back)) :
    ∃ h i, sel = some h ∧ (rowsOf h).senders.val[i.val]? = some s ∧ c = controlOf h f ∧
      scalar.selective.find_sender sel f = ok (some s) ∧ back (some (s, c)) = sel ∧
      ∀ s' c', c'.isSome = c.isSome → ∃ h', back (some (s', c')) = some h' ∧
        SenderPut h f ((rowsOf h).senders.set i s') c' h' := by
  unfold scalar.selective.find_sender_mut at run
  cases sel with
  | none => rw [ok.injEq] at run; cases run
  | some h =>
    obtain ⟨put, parts, keep, change⟩ := sender_parts_refines h f
    simp only [parts, bind_ok, uncurry] at run
    obtain ⟨pos, at_, run⟩ := bound run
    cases pos with
    | none => rw [ok.injEq] at run; cases run
    | some i =>
      obtain ⟨⟨v, write⟩, got, run⟩ := bound run
      obtain ⟨here, read, rfl, same⟩ := slot got
      simp only [uncurry, ok.injEq, Prod.mk.injEq, Option.some.injEq] at run
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
      refine ⟨h, i, rfl, here, rfl, ?_, ?_, fun s' c' some_ => ⟨_, rfl, change _ _ some_⟩⟩
      · simp only [scalar.selective.find_sender, deref_refines, at_, read, bind_ok]
      · show some (put ({ rowsOf h with senders := (rowsOf h).senders.set i v }, controlOf h f)) = _
        rw [same]
        exact congrArg some keep

/-- **The receiver of a flow, with the bytes that it has counted.** See `find_sender_spec`. -/
theorem find_receiver_spec {sel : Option HostSelectiveRoceState} {f : event.FlowId} {r : RoceSelectiveReceiverState}
    {c : Option U64} {back} (run : scalar.selective.find_receiver_mut sel f = ok (some (r, c), back)) :
    ∃ h i, sel = some h ∧ (rowsOf h).receivers.val[i.val]? = some r ∧ c = receivedOf h f ∧
      scalar.flow_position RoceSelectiveReceiverState.Insts.Days_executorScalarOfFlow (rowsOf h).receivers f = ok (some i) ∧
      (rowsOf h).receivers.index_usize i = ok r ∧ back (some (r, c)) = sel ∧
      ∀ r' c', c'.isSome = c.isSome → ∃ h', back (some (r', c')) = some h' ∧
        ReceiverPut h f ((rowsOf h).receivers.set i r') c' h' := by
  unfold scalar.selective.find_receiver_mut at run
  cases sel with
  | none => rw [ok.injEq] at run; cases run
  | some h =>
    obtain ⟨put, parts, keep, change⟩ := receiver_parts_refines h f
    simp only [parts, bind_ok, uncurry] at run
    obtain ⟨pos, at_, run⟩ := bound run
    cases pos with
    | none => rw [ok.injEq] at run; cases run
    | some i =>
      obtain ⟨⟨v, write⟩, got, run⟩ := bound run
      obtain ⟨here, read, rfl, same⟩ := slot got
      simp only [uncurry, ok.injEq, Prod.mk.injEq, Option.some.injEq] at run
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
      refine ⟨h, i, rfl, here, rfl, at_, read, ?_, fun r' c' some_ => ⟨_, rfl, change _ _ some_⟩⟩
      show some (put ({ rowsOf h with receivers := (rowsOf h).receivers.set i v }, receivedOf h f)) = _
      rw [same]
      exact congrArg some keep

end SelectiveProof
