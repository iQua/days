import Proof.Accept.Together

/-! # The premises about spraying

`spray_premises` proves for the image `compiled` of the open namespace what `validate_spray_image` checks, and the notes of the two
loops. The argument is the list of the hops of both paths of the one flow, as `for_each_forward_hop` gives them. No packet of the
image has a choice. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start DispatchProof.Wiring

set_option hygiene false in
macro "spray_premises" hops:term : command => `(
def plan : spray.SprayImage := (compiled.spray.toList.head (by simp [compiled]))
theorem planned : compiled.spray = some plan := rfl
theorem image_paths : imagePath compiled = fun _ => none := by
  funext id
  simp [imagePath, compiled, choices, StoreSpec.Map.empty, vec_val]
theorem tabled : FabricTables compiled plan.fabric := by
  unfold FabricTables plan
  constructor <;> intro x hx y hy
  all_goals
    replace hx : x < 2 := hx
    replace hy : y < 2 := hy
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    all_goals obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    all_goals
      unfold Linked
      first
        | refine ⟨_, 0#u64, 2#u64, rfl, rfl, rfl, ?_⟩
        | refine ⟨_, 0#u64, 3#u64, rfl, rfl, rfl, ?_⟩
        | refine ⟨_, 1#u64, 2#u64, rfl, rfl, rfl, ?_⟩
        | refine ⟨_, 1#u64, 3#u64, rfl, rfl, rfl, ?_⟩
        | refine ⟨_, 2#u64, 0#u64, rfl, rfl, rfl, ?_⟩
        | refine ⟨_, 2#u64, 1#u64, rfl, rfl, rfl, ?_⟩
        | refine ⟨_, 3#u64, 0#u64, rfl, rfl, rfl, ?_⟩
        | refine ⟨_, 3#u64, 1#u64, rfl, rfl, rfl, ?_⟩
      compute [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, lit_val, switches]
theorem rows : SprayRows compiled plan where
  tables := tabled
  hosts := by
    each [List.zipIdx_cons, List.zipIdx_nil]
    · exact ⟨0#usize, rfl, nodes[0], by look [], rfl, rfl, by unfold plan; compute [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, lit_val, switches]⟩
    · exact ⟨1#usize, rfl, nodes[1], by look [], rfl, rfl, by unfold plan; compute [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, lit_val, switches]⟩
  flows := by
    refine ⟨some 0#u64, by compute, ?_⟩
    intro f mf
    look [plan] at mf
    subst mf
    refine ⟨false, false, ?_⟩
    unfold plan
    compute
  pairs := by
    rintro flow ⟨h, mh, pair⟩
    exfalso
    revert h
    look [HostArm.receiversOf]
    all_goals
      intro same
      subst same
      compute
  seats := by
    intro f mf s is _
    look [] at mf
    subst mf
    look [plan, entryOf] at is
    subst is
    exact ⟨nodes[0], by look [], nodes[1], by look [], rfl, rfl, by unfold plan; compute [Array.index_usize, Array.make]⟩
  sorted := by unfold plan; compute
  chosen := by
    intro q mq on
    exfalso
    revert q
    look [Underway, heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held]
  listed := by look [plan]
theorem sprayed : Sprayed compiled := fun p is => by rw [planned] at is; cases is; exact rows
theorem plan_accepted : ∀ p, compiled.spray = some p → validate.spray.plan compiled p = ok (.Ok ()) := by
  intro p is
  rw [planned] at is
  cases is
  refine plan_accepted_of ?_ flag ?_ ((plan_fits_iff _ _).mpr ⟨?_, ?_⟩) ?_ ?_ ?_
  · compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
  · unfold plan
    compute
  · look [plan]
  · look [plan]
  · unfold plan
    compute [four_fit]
  · exact UScalar.eq_of_val_eq rfl
  · exact UScalar.eq_of_val_eq rfl
theorem forward : ∀ f ∈ compiled.flows.val, Start.forwardHops compiled f =
    some $hops := by
  intro f mem
  look [] at mem
  subst mem
  have found : (spray.collect_pair_forward_hops plan.fabric 0#usize 1#usize (alloc.vec.Vec.new _)) = ok (true, ?_) := by
    unfold plan
    compute; rfl
  look [plan] at found
  have one : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by simp)
  have two : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (by simp)
  look [Start.forwardHops, planned, entryOf, one, two, found, Option.filter_some, Option.map_some, Option.bind_some]
  rw [show ∀ (l : Slice (event.LinkId × Option event.LinkId)), (⟨l⟩ : alloc.vec.Vec _).val = l.val from fun _ => rfl, lit_val _ (by decide)]
  look []
theorem noted : ∃ last, Noted compiled last := by
  refine ⟨?last, Unit, Unit, Unit, answers _ _ (.Ok ()), reads fun _ => ⟨lit $hops⟩, (), (), ?first, fun _ f mem all is => by
    cases Completion.same is; rw [forward f mem]; exact congrArg some (lit_val _ (by decide)).symm, ?one, ?two⟩
  case one =>
    compute [answers, reads, token, ownToken, HostArm.sprays, HostArm.forward, image.PacketKind.is_data, reader, wayOf, senderOf, staged, computes, HostArm.receiversOf, no_links, noting, Notes.put, note, leastAt,
      imagePath, choices, StoreSpec.Map.empty]
    rfl
  case two =>
    compute [reads, answers, replyBytes, hasData, HostArm.receiversOf, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_max, lit_sum]
    rfl)

end DispatchProof.Accept
