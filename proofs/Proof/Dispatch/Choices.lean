import Proof.PacketStore.Shipped2
import Proof.PacketStore.Store

/-! # The chosen path of a stored packet does not change

A sprayed run chooses a path for each data packet when it injects the packet,
and keeps the choice in a table of its own. `drop_spray_choice` removes a choice
only after the packet has left the packet table, and a Full run then moves it to
a list. So the path that `spray_decoded_data_path` decodes for a packet stays
the same for as long as the packet is stored. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime StoreProof

abbrev choiceInst := scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident
abbrev choiceCopy := scalar.SprayPacketEntry.Insts.CoreMarkerCopy

def choiceOf (entry : scalar.SprayPacketEntry) : U64 := entry.payload

theorem choice_reads : StoreProof.Reads choiceInst choiceOf := fun _ => rfl

/-- The table of path choices is well formed. -/
def Choosing (x : scalar.TransitionState) : Prop :=
  ∀ runtime, x.spray = some runtime → StoreInv choiceOf runtime.packets

/-- The newest recorded choice for a packet that left. -/
def newest (l : List spray.SprayPacketChoice) (p : U64) : Option U32 :=
  (l.reverse.find? fun c => decide (c.payload = p)).map (·.value)

theorem newest_push (l : List spray.SprayPacketChoice) {c : spray.SprayPacketChoice} {p : U64}
    (other : c.payload ≠ p) : newest (l ++ [c]) p = newest l p := by
  simp [newest, other]

theorem departed_loop (s : Slice spray.SprayPacketChoice) (p : event.PayloadId) (k : Nat) :
    ∀ e : Usize, e.val = k → k ≤ s.val.length → ∃ r, scalar.departed_choice_loop s p e = ok r ∧ r.val ≤ k ∧
      (if r.val = 0 then none else s.val[r.val - 1]?.map (·.value)) = newest (s.val.take k) p := by
  induction k with
  | zero =>
    intro e zero _
    rw [scalar.departed_choice_loop]
    have : ¬e > 0#usize := by scalar_tac
    exact ⟨e, by simp [this], by omega, by simp [zero, newest]⟩
  | succ k ih =>
    intro e at' fits
    rw [scalar.departed_choice_loop]
    have more : e > 0#usize := by scalar_tac
    obtain ⟨i, sub, value⟩ := Protocols.success (Usize.sub_spec (x := e) (y := 1#usize) (by scalar_tac))
    have at'' : i.val = k := by scalar_tac
    have inside : i.val < s.val.length := by omega
    have read : Slice.index_usize s i = ok s.val[i.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem inside]
    simp only [more, ite_true, sub, bind_ok, read]
    have cut : s.val.take (k + 1) = s.val.take k ++ [s.val[i.val]] := by
      subst at''; exact (List.take_append_getElem inside).symm
    by_cases hit : s.val[i.val].payload = p
    · refine ⟨e, ?_, by omega, ?_⟩
      · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, hit]
      · rw [cut]
        have at3 : s.val[k]? = some s.val[i.val] := by rw [← at'']; exact List.getElem?_eq_getElem inside
        simp [newest, hit, at', at3]
    · obtain ⟨r, run, low, value⟩ := ih i at'' (by omega)
      refine ⟨r, ?_, by omega, ?_⟩
      · simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          event.PayloadId.Insts.CoreCmpPartialEqPayloadId, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
          hit] using run
      · rw [cut, newest_push _ hit]; exact value

theorem departed_read (s : Slice spray.SprayPacketChoice) (p : event.PayloadId) :
    scalar.departed_choice s p = ok (newest s.val p) := by
  obtain ⟨r, run, low, value⟩ := departed_loop s p s.val.length (Slice.len s) (by simp) le_rfl
  rw [List.take_length] at value
  unfold scalar.departed_choice
  simp only [run, bind_ok]
  by_cases zero : r.val = 0
  · have : ¬r > 0#usize := by scalar_tac
    simp only [this, ite_false, ← value, zero, ite_true]
  · have : r > 0#usize := by scalar_tac
    obtain ⟨i, sub, at'⟩ := Protocols.success (Usize.sub_spec (x := r) (y := 1#usize) (by scalar_tac))
    have at' : i.val = r.val - 1 := by scalar_tac
    have inside : i.val < s.val.length := by omega
    have read : Slice.index_usize s i = ok s.val[i.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem inside]
    simp only [this, ite_true, sub, bind_ok, read, ← value, zero, ite_false, ← at',
      List.getElem?_eq_getElem inside, Option.map_some]

/-- The choice that a run holds for a packet. -/
def choiceAt (runtime : scalar.SprayRuntime) (p : U64) : Option U32 :=
  match storeMap choiceOf runtime.packets p.val with
  | some entry => some entry.value
  | none => newest runtime.departed.val p

/-- Two states with the same image and the same choice for a packet decode the
    same path. -/
theorem path_congr {x y : scalar.TransitionState} (net : y.image = x.image) {d : image.PacketDescriptor}
    (before : Choosing x) (after : Choosing y)
    (same : y.spray.map (choiceAt · d.id) = x.spray.map (choiceAt · d.id)) :
    scalar.TransitionState.spray_decoded_data_path y d = scalar.TransitionState.spray_decoded_data_path x d := by
  unfold scalar.TransitionState.spray_decoded_data_path
  rw [net]
  cases left : y.spray with
  | none =>
    cases right : x.spray with
    | none => rfl
    | some _ => simp [left, right] at same
  | some rt =>
    cases right : x.spray with
    | none => simp [left, right] at same
    | some rt' =>
      simp only [left, right, Option.map_some, Option.some.injEq] at same
      have gets : ∀ rt : scalar.SprayRuntime,
          scalar.departed_choice (alloc.vec.Vec.deref rt.departed) d.id = ok (newest rt.departed.val d.id) :=
        fun rt => by rw [departed_read]; simp [alloc.vec.Vec.deref]
      simp only [store_get choiceInst choiceCopy choiceOf choice_reads _ (after rt left),
        store_get choiceInst choiceCopy choiceOf choice_reads _ (before rt' right), bind_ok, gets]
      unfold choiceAt at same
      cases one : storeMap choiceOf rt.packets d.id.val <;>
        cases two : storeMap choiceOf rt'.packets d.id.val <;> simp only [one, two] at same ⊢
      · rw [same]
      · simp only [same]
      · simp only [← same]
      · rw [Option.some.inj same]

/-- **What a call does to the path choices**: the table stays well formed, and a
    packet that was stored and still is keeps its path. A new packet may get a choice.
    A run has the table from start to end, or never. -/
structure KeepsPaths (x y : scalar.TransitionState) : Prop where
  choosing : Choosing x → Choosing y
  path : Choosing x → ∀ d : image.PacketDescriptor, storeMap payloadOf y.packets d.id.val ≠ none →
    storeMap payloadOf x.packets d.id.val ≠ none →
    scalar.TransitionState.spray_decoded_data_path y d = scalar.TransitionState.spray_decoded_data_path x d
  sprays : y.spray.isSome = x.spray.isSome

/-- Most calls touch neither the image nor the choices. -/
theorem KeepsPaths.of {x y : scalar.TransitionState} (net : y.image = x.image) (same : y.spray = x.spray) :
    KeepsPaths x y :=
  ⟨fun before rt eq => before rt (same ▸ eq), fun before _ _ _ =>
    path_congr net before (fun rt eq => before rt (same ▸ eq)) (by rw [same]), by rw [same]⟩

/-- The rest of the call touches neither the image, nor the choices. It changes no packets
    after the inner call, and the inner call or the part before it changes none. -/
theorem KeepsPaths.around {x z w y : scalar.TransitionState} (keeps : KeepsPaths z w)
    (net : z.image = x.image) (spray : z.spray = x.spray) (net' : y.image = w.image) (spray' : y.spray = w.spray)
    (packets : y.packets = w.packets)
    (older : ∀ p, storeMap payloadOf w.packets p ≠ none → storeMap payloadOf x.packets p ≠ none →
      storeMap payloadOf z.packets p ≠ none := by first | exact fun _ h _ => h | exact fun _ _ h => h) :
    KeepsPaths x y := by
  have first := KeepsPaths.of net spray
  have last := KeepsPaths.of net' spray'
  refine ⟨fun before => last.choosing (keeps.choosing (first.choosing before)), fun before d stored was => ?_,
    last.sprays.trans (keeps.sprays.trans first.sprays)⟩
  have middle := first.choosing before
  have here : scalar.TransitionState.spray_decoded_data_path z d =
      scalar.TransitionState.spray_decoded_data_path x d :=
    path_congr net before middle (by rw [spray])
  rw [path_congr net' (keeps.choosing middle) (last.choosing (keeps.choosing middle)) (by rw [spray']),
    keeps.path middle d (packets ▸ stored) (older _ (packets ▸ stored) was), here]

theorem dropped_choice {x y : scalar.TransitionState} {payload : event.PayloadId}
    (run : scalar.TransitionState.drop_spray_choice x payload = ok y)
    (gone : storeMap payloadOf x.packets payload.val = none) : KeepsPaths x y := by
  have split : ∀ {α β : Type} {m : Result α} {f : α → Result β} {b : β},
      (do let a ← m; f a) = ok b → ∃ a, m = ok a ∧ f a = ok b := by
    intro α β m f b h
    cases m with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis e k => cases e; simp at h
    | div => simp at h
  have same : ∀ {α : Type} {a b : α}, ok a = ok b → a = b := fun h => by simpa using h
  have sprays : y.spray.isSome = x.spray.isSome := by
    have run := run
    unfold scalar.TransitionState.drop_spray_choice at run
    obtain ⟨full, _, run⟩ := split run
    cases kind : x.spray with
    | none => simp only [kind] at run; cases same run; rw [kind]
    | some runtime =>
      simp only [kind] at run
      obtain ⟨⟨o, ps⟩, _, run⟩ := split run
      cases o with
      | none => cases same run; rfl
      | some found =>
        cases full with
        | false => cases same run; rfl
        | true =>
          obtain ⟨list, _, run⟩ := split run
          cases same run; rfl
  by_cases before : Choosing x
  swap
  · exact ⟨fun b => absurd b before, fun b => absurd b before, sprays⟩
  unfold scalar.TransitionState.drop_spray_choice at run
  obtain ⟨full, _, run⟩ := split run
  cases kind : x.spray with
  | none => simp only [kind] at run; cases same run; exact .of rfl rfl
  | some runtime =>
  simp only [kind] at run
  obtain ⟨ps, removed, inv, view, _⟩ :=
    store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets (before _ kind) payload
  rw [removed] at run
  simp only [bind_ok] at run
  have other : ∀ d : image.PacketDescriptor, storeMap payloadOf x.packets d.id.val ≠ none →
      d.id ≠ payload := fun d stored eq => stored (eq ▸ gone)
  have mapped : ∀ d : image.PacketDescriptor, d.id ≠ payload →
      storeMap choiceOf ps d.id.val = storeMap choiceOf runtime.packets d.id.val := by
    intro d ne
    have : d.id.val ≠ payload.val := fun eq => ne (UScalar.eq_of_val_eq eq)
    rw [view]; simp [StoreSpec.Map.erase, this]
  have finish : ∀ list : alloc.vec.Vec spray.SprayPacketChoice,
      (∀ p, p ≠ payload → newest list.val p = newest runtime.departed.val p) →
      KeepsPaths x { x with spray := some { runtime with packets := ps, departed := list } } := by
    intro list agree
    have after : Choosing { x with spray := some { runtime with packets := ps, departed := list } } :=
      fun rt eq => by cases eq; exact inv
    refine ⟨fun _ => after, fun _ d stored _ => path_congr (x := x)
      (y := { x with spray := some { runtime with packets := ps, departed := list } }) rfl before after ?_,
      by simp [kind]⟩
    have ne := other d stored
    simp only [kind, Option.map_some, choiceAt, mapped d ne, agree d.id ne]
  cases entry : storeMap choiceOf runtime.packets payload.val with
  | none => simp only [entry] at run; cases same run; exact finish runtime.departed fun _ _ => rfl
  | some found =>
  simp only [entry] at run
  cases full with
  | false => cases same run; exact finish runtime.departed fun _ _ => rfl
  | true =>
    obtain ⟨list, push, run⟩ := split run
    cases same run
    refine finish list fun p ne => ?_
    have grown : list.val = runtime.departed.val ++ [{ payload, value := found.value }] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      split at push
      · rw [← same push]; simp [List.concat_eq_append]
      · simp at push
    rw [grown]
    exact newest_push _ fun eq => ne eq.symm

end DispatchProof.Completion
