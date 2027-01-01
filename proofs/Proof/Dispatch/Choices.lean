import Proof.Dispatch.PortInventory
import Proof.PacketStore.Shipped2
import Proof.PacketStore.Store
import Proof.Dispatch.Steered
import Proof.Dispatch.AdaptiveMemory

/-! # Packet choices outside the routing decision

A host chooses a path on injection. Under Adaptive a reply starts again
at zero and a switch may refine the route before admission. The ordinary
arms preserve all existing paths. Dropping an entry at the end of a packet
may keep a copy in the list of departed choices. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime StoreProof

abbrev choiceInst := scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident
abbrev choiceCopy := scalar.SprayPacketEntry.Insts.CoreMarkerCopy

def choiceOf (entry : scalar.SprayPacketEntry) : U64 := entry.payload

theorem choice_reads : StoreProof.Reads choiceInst choiceOf := fun _ => rfl

/-- The label offered to a reply by the translated receiver. -/
def replyLabel (im : image.SimulationImage) (choice : Option U32) : Option U32 :=
  if Routing.adaptive im then some 0#u32 else choice

theorem echo_choice (x : scalar.TransitionState) (p : U64) :
    scalar.host.TransitionState.echoed_choice true x p =
      (if Routing.adaptive x.image then ok (some 0#u32) else x.spray_packet_choice p) := by
  unfold scalar.host.TransitionState.echoed_choice Routing.adaptive
  cases has : x.image.spray with
  | none => rfl
  | some plan => cases mode : plan.config.mode <;> simp [spray.SprayImage.adaptive, mode]

/-- **The sprayer's state is well formed**: its table of path choices, and its table of flows. -/
structure Choosing (x : scalar.TransitionState) : Prop where
  table : ∀ runtime, x.spray = some runtime → StoreInv choiceOf runtime.packets
  steered : Steered x
  memory : Remembers x

theorem Choosing.of {x y : scalar.TransitionState} (before : Choosing x) (net : y.image = x.image) (same : y.spray = x.spray) :
    Choosing y :=
  ⟨fun rt eq => before.table rt (same ▸ eq), .of net same before.steered,
    Remembers.kept before.memory net (by rw [same])⟩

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
    scalar.TransitionState.spray_decoded_path y d = scalar.TransitionState.spray_decoded_path x d := by
  unfold scalar.TransitionState.spray_decoded_path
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
      simp only [store_get choiceInst choiceCopy choiceOf choice_reads _ (after.table rt left),
        store_get choiceInst choiceCopy choiceOf choice_reads _ (before.table rt' right), bind_ok, gets]
      unfold choiceAt at same
      cases one : storeMap choiceOf rt.packets d.id.val <;>
        cases two : storeMap choiceOf rt'.packets d.id.val <;> simp only [one, two] at same ⊢
      · rw [same]
      · simp only [same]
      · simp only [← same]
      · rw [Option.some.inj same]

/-- The choice that a state holds for a packet, if the run sprays. -/
def drawnFor (x : scalar.TransitionState) (p : U64) : Option U32 := x.spray.bind (choiceAt · p)

/-- The run dropped a choice for the packet. A Full run keeps the choice in a list. -/
def Dropped (x : scalar.TransitionState) (p : U64) : Prop := ∃ rt, x.spray = some rt ∧ newest rt.departed.val p ≠ none

/-- **A call drops the choice of a packet only when the packet leaves the store.** -/
def Dropping (x y : scalar.TransitionState) : Prop :=
  Choosing x → ∀ p, Dropped y p → Dropped x p ∨
    drawnFor x p ≠ none ∧ (storeMap payloadOf y.packets p.val ≠ none → storeMap payloadOf x.packets p.val = none)

theorem Dropping.of {x y : scalar.TransitionState} (same : y.spray = x.spray) : Dropping x y :=
  fun _ _ ⟨rt, is, was⟩ => .inl ⟨rt, same ▸ is, was⟩

/-- **What a call that may choose paths does to them**: the sprayer's state stays well
    formed, and a packet that was stored and still is keeps the path that it has. A packet
    without a path may get one. A run has the sprayer from start to end, or never. -/
structure AddsPaths (x y : scalar.TransitionState) : Prop where
  choosing : Choosing x → Choosing y
  stays : Choosing x → ∀ (d : image.PacketDescriptor) (path : spray.DecodedPath), storeMap payloadOf y.packets d.id.val ≠ none →
    storeMap payloadOf x.packets d.id.val ≠ none →
    scalar.TransitionState.spray_decoded_path x d = ok (some path) →
    scalar.TransitionState.spray_decoded_path y d = ok (some path)
  sprays : y.spray.isSome = x.spray.isSome
  drops : Dropping x y

/-- The sprayer's entry of a flow, with its counters. -/
def entryNow (x : scalar.TransitionState) (flow : event.FlowId) : Option spray.SprayFlowState :=
  x.spray.bind fun runtime => match runtime.flows with
    | .Dense flows _ => flows.val[(UScalar.cast .Usize flow).val]?
    | _ => none

/-- **The call counts no draw**: each flow has the ordinal that it had, and the image is the same. -/
def Undrawing (x y : scalar.TransitionState) : Prop :=
  y.image = x.image ∧ ∀ flow, (entryNow y flow).map (·.send_ordinal) = (entryNow x flow).map (·.send_ordinal)

theorem Undrawing.of {x y : scalar.TransitionState} (net : y.image = x.image) (same : y.spray = x.spray) : Undrawing x y :=
  ⟨net, fun _ => by unfold entryNow; rw [same]⟩

/-- **A call that writes the entry of one flow and keeps its ordinal** counts no draw. -/
theorem Undrawing.borrowed {x : scalar.TransitionState} {plan : spray.SprayImage} {rt : scalar.SprayRuntime} {flow : event.FlowId} {o back}
    (before : Steered x) (is : x.image.spray = some plan) (has : x.spray = some rt)
    (lent : scalar.SprayFlowStore.flow_mut rt.flows flow = ok (o, back)) :
    (o = none → Undrawing x { x with spray := some { rt with flows := back none } }) ∧
    ∀ f c, o = some (f, c) → ∀ f' : spray.SprayFlowState, f'.send_ordinal = f.send_ordinal → ∀ c',
      Undrawing x { x with spray := some { rt with flows := back (some (f', c')) } } := by
  obtain ⟨flows, caches, dense, size, _, _⟩ := before plan rt is has
  rw [dense] at lent
  obtain ⟨rfl, _, back'⟩ | ⟨f, c, rfl, atF, _, put⟩ := flow_borrowed size lent
  · exact ⟨fun _ => ⟨rfl, fun _ => by simp only [entryNow, has, Option.bind_some, back', dense]⟩, fun _ _ eq => by cases eq⟩
  · refine ⟨fun eq => (by cases eq), fun g d eq f' ordinal c' => ⟨rfl, fun other => ?_⟩⟩
    cases eq
    obtain ⟨flows', caches', eq, one, _⟩ := put f' c'
    simp only [entryNow, has, Option.bind_some, eq, dense, one, List.getElem?_set]
    by_cases here : (UScalar.cast .Usize flow).val = (UScalar.cast .Usize other).val
    · have inside := (List.getElem?_eq_some_iff.mp atF).1
      rw [← here, atF, ite_eq_left rfl, ite_eq_left inside, Option.map_some, Option.map_some, ordinal]
    · rw [ite_eq_right here]

theorem Undrawing.trans {x z y : scalar.TransitionState} (one : Undrawing x z) (two : Undrawing z y) : Undrawing x y :=
  ⟨two.1.trans one.1, fun flow => (two.2 flow).trans (one.2 flow)⟩

/-- **What a call that injects no packet does to the path choices**: no stored packet gets
    another path, and only a packet of `answers` gets a choice. An answer takes the choice of
    the packet that it answers. No flow counts a draw. -/
structure KeepsPaths (x y : scalar.TransitionState) (answers : U64 → Prop := fun _ => False) : Prop where
  choosing : Choosing x → Choosing y
  path : Choosing x → ∀ d : image.PacketDescriptor, storeMap payloadOf y.packets d.id.val ≠ none →
    storeMap payloadOf x.packets d.id.val ≠ none →
    scalar.TransitionState.spray_decoded_path y d = scalar.TransitionState.spray_decoded_path x d
  sprays : y.spray.isSome = x.spray.isSome
  noted : Choosing x → ∀ p, drawnFor y p ≠ none → drawnFor x p ≠ none ∨ answers p
  counts : Choosing x → Undrawing x y
  drops : Dropping x y

theorem KeepsPaths.adds {x y : scalar.TransitionState} {answers : U64 → Prop} (keeps : KeepsPaths x y answers) : AddsPaths x y :=
  ⟨keeps.choosing, fun before d _ now was has => (keeps.path before d now was).trans has, keeps.sprays, keeps.drops⟩

instance {x y : scalar.TransitionState} {answers : U64 → Prop} : CoeOut (KeepsPaths x y answers) (AddsPaths x y) := ⟨KeepsPaths.adds⟩

/-- Most calls touch neither the image nor the choices. -/
theorem KeepsPaths.of {x y : scalar.TransitionState} (net : y.image = x.image) (same : y.spray = x.spray) :
    KeepsPaths x y :=
  ⟨fun before => before.of net same, fun before _ _ _ => path_congr net before (before.of net same) (by rw [same]),
    by rw [same], fun _ p drawn => .inl (by unfold drawnFor at drawn ⊢; rwa [same] at drawn), fun _ => .of net same, .of same⟩

theorem AddsPaths.of {x y : scalar.TransitionState} (net : y.image = x.image) (same : y.spray = x.spray) : AddsPaths x y :=
  (KeepsPaths.of net same).adds

/-- Two calls, one after the other. The first gives no packet a choice, or the second does not touch the sprayer. -/
theorem Dropping.trans {x z y : scalar.TransitionState} (first : Dropping x z) (last : Dropping z y) (sound : Choosing x → Choosing z)
    (none' : (Choosing x → ∀ p, drawnFor z p ≠ none → drawnFor x p ≠ none) ∨ y.spray = z.spray)
    (between : ∀ p, storeMap payloadOf y.packets p ≠ none → storeMap payloadOf x.packets p ≠ none →
      storeMap payloadOf z.packets p ≠ none) : Dropping x y := by
  have front : Choosing x → ∀ p, Dropped z p → Dropped x p ∨
      drawnFor x p ≠ none ∧ (storeMap payloadOf y.packets p.val ≠ none → storeMap payloadOf x.packets p.val = none) := fun before p now =>
    (first before p now).imp_right fun ⟨drawn, gone⟩ =>
      ⟨drawn, fun here => by_contra fun was => was (gone (between _ here was))⟩
  intro before p now
  rcases none' with old | same
  · rcases last (sound before) p now with was | ⟨drawn, gone⟩
    · exact front before p was
    · exact .inr ⟨old before p drawn, fun here => by_contra fun was => between _ here was (gone here)⟩
  · obtain ⟨rt, is, was⟩ := now
    exact front before p ⟨rt, same ▸ is, was⟩

/-- Two calls, one after the other. No packet leaves the store and comes back. -/
theorem KeepsPaths.trans {x z y : scalar.TransitionState} {one two : U64 → Prop} (first : KeepsPaths x z one)
    (last : KeepsPaths z y two) (between : ∀ p, storeMap payloadOf y.packets p ≠ none → storeMap payloadOf x.packets p ≠ none →
      storeMap payloadOf z.packets p ≠ none) (alone : (∀ p, ¬one p) ∨ y.spray = z.spray := by exact .inl fun _ => id) :
    KeepsPaths x y (fun p => one p ∨ two p) :=
  ⟨fun before => last.choosing (first.choosing before), fun before d now was =>
      (last.path (first.choosing before) d now (between _ now was)).trans (first.path before d (between _ now was) was),
    last.sprays.trans first.sprays, fun before p drawn => (last.noted (first.choosing before) p drawn).elim
      (fun old => (first.noted before p old).imp_right .inl) fun new => .inr (.inr new),
    fun before => (first.counts before).trans (last.counts (first.choosing before)),
    first.drops.trans last.drops first.choosing (alone.imp_left fun no before p drawn => (first.noted before p drawn).resolve_right (no p)) between⟩

theorem KeepsPaths.weaken {x y : scalar.TransitionState} {one two : U64 → Prop} (keeps : KeepsPaths x y one)
    (more : ∀ p, one p → two p) : KeepsPaths x y two :=
  ⟨keeps.choosing, keeps.path, keeps.sprays, fun before p drawn => (keeps.noted before p drawn).imp_right (more p), keeps.counts, keeps.drops⟩

/-- The rest of the call touches neither the image, nor the choices. It changes no packets
    after the inner call, and the inner call or the part before it changes none. -/
theorem KeepsPaths.around {x z w y : scalar.TransitionState} {answers : U64 → Prop} (keeps : KeepsPaths z w answers)
    (net : z.image = x.image) (spray : z.spray = x.spray) (net' : y.image = w.image) (spray' : y.spray = w.spray)
    (packets : y.packets = w.packets)
    (older : ∀ p, storeMap payloadOf w.packets p ≠ none → storeMap payloadOf x.packets p ≠ none →
      storeMap payloadOf z.packets p ≠ none := by first | exact fun _ h _ => h | exact fun _ _ h => h) :
    KeepsPaths x y answers :=
  (((KeepsPaths.of net spray).trans keeps older).trans (KeepsPaths.of net' spray') (fun _ now _ => packets ▸ now) (.inr spray')).weaken
    fun _ who => who.elim (fun who => who.elim False.elim id) False.elim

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
  · exact ⟨fun b => absurd b before, fun b => absurd b before, sprays, fun b => absurd b before, fun b => absurd b before, fun b => absurd b before⟩
  unfold scalar.TransitionState.drop_spray_choice at run
  obtain ⟨full, _, run⟩ := split run
  cases kind : x.spray with
  | none => simp only [kind] at run; cases same run; exact .of rfl rfl
  | some runtime =>
  simp only [kind] at run
  obtain ⟨ps, removed, inv, view, _⟩ :=
    store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets (before.table _ kind) payload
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
      (storeMap choiceOf runtime.packets payload.val = none → list = runtime.departed) →
      KeepsPaths x { x with spray := some { runtime with packets := ps, departed := list } } := by
    intro list agree had
    have after : Choosing { x with spray := some { runtime with packets := ps, departed := list } } :=
      ⟨fun rt eq => by cases eq; exact inv, .kept (x := x) rfl (by rw [kind]; rfl) before.steered,
        Remembers.kept before.memory rfl (by rw [kind]; rfl)⟩
    refine ⟨fun _ => after, fun _ d stored _ => path_congr (x := x)
      (y := { x with spray := some { runtime with packets := ps, departed := list } }) rfl before after ?_,
      by simp [kind], fun _ p drawn => .inl ?_, fun _ => ⟨rfl, fun _ => by simp only [entryNow, kind, Option.bind_some]⟩, fun _ p now => ?_⟩
    · have ne := other d stored
      simp only [kind, Option.map_some, choiceAt, mapped d ne, agree d.id ne]
    · by_cases eq : p = payload
      · subst eq
        cases entry : storeMap choiceOf runtime.packets p.val with
        | some _ => simp [drawnFor, kind, choiceAt, entry]
        | none =>
          have gone' : storeMap choiceOf ps p.val = none := by rw [view]; simp [StoreSpec.Map.erase]
          simpa only [drawnFor, kind, Option.bind_some, choiceAt, entry, gone', had entry] using drawn
      · have : storeMap choiceOf ps p.val = storeMap choiceOf runtime.packets p.val := by
          have : p.val ≠ payload.val := fun eq' => eq (UScalar.eq_of_val_eq eq')
          rw [view]; simp [StoreSpec.Map.erase, this]
        simpa only [drawnFor, kind, Option.bind_some, choiceAt, this, agree p eq] using drawn
    · obtain ⟨_, is, was⟩ := now
      cases is
      by_cases eq : p = payload
      · subst eq
        cases entry : storeMap choiceOf runtime.packets p.val with
        | some _ => exact .inr ⟨by simp [drawnFor, kind, choiceAt, entry], fun _ => gone⟩
        | none => exact .inl ⟨_, kind, had entry ▸ was⟩
      · exact .inl ⟨_, kind, agree p eq ▸ was⟩
  cases entry : storeMap choiceOf runtime.packets payload.val with
  | none => simp only [entry] at run; cases same run; exact finish runtime.departed (fun _ _ => rfl) fun _ => rfl
  | some found =>
  simp only [entry] at run
  cases full with
  | false => cases same run; exact finish runtime.departed (fun _ _ => rfl) fun _ => rfl
  | true =>
    obtain ⟨list, push, run⟩ := split run
    cases same run
    refine finish list (fun p ne => ?_) fun none' => by rw [entry] at none'; cases none'
    have grown : list.val = runtime.departed.val ++ [{ payload, value := found.value }] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      split at push
      · rw [← same push]; simp [List.concat_eq_append]
      · simp at push
    rw [grown]
    exact newest_push _ fun eq => ne eq.symm

end DispatchProof.Completion
