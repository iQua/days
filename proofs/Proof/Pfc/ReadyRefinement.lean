import Proof.Pfc.Ready
import Proof.Pfc.PortStateControllers

/-!
The host and switch checkpoint checks read the two physical slices of the
queue, immutable packet and flow descriptors and the same controller sets
as reception. Packet class selection, the controller slot and the refusal
decision are computed inside the two extracted calls.
-/

namespace PfcControl.Ready

open Aeneas Aeneas.Std Result RustTime.validate.pfc
open RustTime.event (NodeId PayloadId)
open RustTime.image (FlowDescriptor PacketDescriptor)
open LeanGuard.Days.Semantics
open Reception (Holds Sets)

def Controllers {S : Type} (ids : S → List NodeId) (sets : Option (Sets S))
    (mask : Pfc.PauseMask) : Prop :=
  match sets with
  | some slots => Holds ids slots mask
  | none => ∀ i : Nat, i < 8 → mask.getD i [] = []

/-- A failed host lookup also reports work. The switch's two validated
lookups, and both owners on a well-formed image, have a descriptor pair. -/
def available (m : Pfc.PauseMask) (inventory : Admission.Inventory) (id : PayloadId) : Bool :=
  match Admission.waitingFrame inventory id with
  | none => true
  | some f => Pfc.eligible m f.priority

variable {S E T : Type} {empty : core.ops.function.Fn E S Bool} {ectx : E}
  {ids : S → List NodeId} {sets : Option (Sets S)} {m : Pfc.PauseMask}
  {read : Admission.PacketRead T} {ctx : T} {inventory : Admission.Inventory}

private theorem scan (check : ∀ s, empty.call ectx s = ok (ids s).isEmpty)
    (controllers : Controllers ids sets m) (q : Slice PayloadId)
    (resolve : ∀ id ∈ q.val, Admission.Resolved read ctx inventory id)
    (i : Usize) (bound : i.val ≤ q.val.length) :
    ready.any_loop empty read q sets ectx ctx i =
      ok ((q.val.drop i.val).any (available m inventory)) := by
  rw [ready.any_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    simp [show i.val = q.val.length by omega]
  case isTrue =>
    rename_i more
    obtain ⟨next, add, eq⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change next.val = i.val + 1 at eq
    have tail := scan check controllers q resolve next (by omega)
    rw [List.drop_eq_getElem_cons more, List.any_cons]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem more, bind_ok]
    rcases (resolve _ (List.getElem_mem more)).classify with
      ⟨absent, unknown⟩ | ⟨flow, packet, classId, present, classified, hp, frame⟩
    · simp [absent, available, unknown]
    simp only [present, classified, lift, bind_ok, uncurry, available, frame]
    generalize core.convert.num.FromUsizeU8.from classId = k at hp ⊢
    cases sets with
    | none =>
      simp [Pfc.eligible, controllers k.val hp]
    | some slots =>
      obtain ⟨s, slot, eqMask⟩ := controllers k.val hp
      simp only [Array.index_usize, Array.getElem?_Usize_eq, slot, bind_ok, check,
        Pfc.eligible, ← eqMask, List.isEmpty_map]
      cases free : (ids s).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, add, bind_ok, Bool.false_or, ← eq]
        exact tail
      · simp
termination_by q.val.length - i.val
decreasing_by omega

variable {left right : Slice PayloadId}

/-- The first available descriptor in either slice suffices. The equation
also covers a host that encountered a missing packet or flow. -/
theorem eligible_refines (check : ∀ s, empty.call ectx s = ok (ids s).isEmpty)
    (controllers : Controllers ids sets m)
    (resolve : ∀ id ∈ left.val ++ right.val, Admission.Resolved read ctx inventory id) :
    ready.eligible empty read (left, right) sets ectx ctx =
      ok ((left.val ++ right.val).any (available m inventory)) := by
  have run (q : Slice PayloadId) (sub : ∀ id ∈ q.val, id ∈ left.val ++ right.val) :
      ready.any empty read q sets ectx ctx = ok (q.val.any (available m inventory)) := by
    simpa only [ready.any, show (0#usize).val = 0 from rfl, List.drop_zero] using
      scan check controllers q (fun id h => resolve id (sub id h)) 0#usize (by simp)
  simp only [ready.eligible, uncurry, run left (fun _ h => List.mem_append_left _ h), bind_ok,
    run right (fun _ h => List.mem_append_right _ h), List.any_append]
  cases left.val.any (available m inventory) <;> rfl

theorem missing_refines (work : Bool) (busy : Option PayloadId) (pending : Bool) :
    ready.missing work busy pending = ok (work && busy.isNone && !pending) := by
  cases work <;> cases busy <;> rfl

variable {packets : List (FlowDescriptor × PacketDescriptor)}
  {p : Port} {busy : Option PayloadId} {pending : Bool}

/-- Both calls in `validate_owned_service_state`. The queue is supplied by
its two physical slices and a table of raw descriptors, with the same
projection used by service. The two booleans are outputs. Only a true
second result takes the corresponding host or switch refusal. -/
theorem checkpoint_refines (check : ∀ s, empty.call ectx s = ok (ids s).isEmpty)
    (controllers : Controllers ids sets p.mask)
    (resolve : ∀ id ∈ left.val ++ right.val, Admission.Resolved read ctx inventory id)
    (physical : left.val ++ right.val = packets.map (fun x => x.2.id))
    (descriptors : ∀ x ∈ packets, inventory x.2.id = some x)
    (waiting : p.waiting = packets.map Switch.waiter)
    (service : busy.map (·.val) = p.busy) (token : pending = p.ready) :
    ∃ work reject, ready.eligible empty read (left, right) sets ectx ctx = ok work ∧
      work = (Host.eligible p.mask p.waiting).isSome ∧
      ready.missing work busy pending = ok reject ∧ (reject = true ↔ uncovered p) := by
  have agrees : (left.val ++ right.val).any (available p.mask inventory) =
      (Host.eligible p.mask p.waiting).isSome := by
    rw [physical, waiting, Host.eligible, List.isSome_find?, List.any_map, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Function.comp_apply]
    exact exists_congr fun x => and_congr_right fun h => by
      simp [available, Admission.waitingFrame, descriptors x h, Switch.waiter]
  refine ⟨_, _, eligible_refines check controllers resolve, agrees, missing_refines _ _ _, ?_⟩
  rw [agrees]
  simp [uncovered, Host.eligible, List.find?_isSome, ← service, ← token,
    and_left_comm, and_comm]

end PfcControl.Ready
