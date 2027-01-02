import Proof.Accept.Together

/-! # The premises about spraying

`spray_premises` proves for the image `compiled` of the open namespace what `validate_spray_image` checks, and the notes of the two
loops. The lists give the hops of both paths of the flow in each direction, as `route_hops` reports them. No packet of the
image has a choice. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start DispatchProof.Wiring

/-- The two routes in each direction share their last hop. The third column of a
    channel row is the link, and the second is the next LP. -/
def railHops (reply : Bool) : List (event.LinkId × event.NodeId) :=
  if reply then
    [(1#u64, 6#u64), (6#u64, 8#u64), (8#u64, 2#u64), (1#u64, 7#u64), (7#u64, 10#u64), (10#u64, 2#u64), (2#u64, 0#u64)]
  else
    [(0#u64, 3#u64), (3#u64, 9#u64), (9#u64, 5#u64), (0#u64, 4#u64), (4#u64, 11#u64), (11#u64, 5#u64), (5#u64, 1#u64)]

set_option hygiene false in
/-- The plan of the image, and the returns of the checks of its rows and tables. -/
macro "sprayed_rows" : command => `(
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
  adaptiveRoutes mode := by
    simp [plan, compiled] at mode
    all_goals
      intro f mem
      look [] at mem
      subst mem
      have row : entryOf plan 0#u64 = some ?_ := by
        look [plan, entryOf]
        rfl
      refine ⟨_, false, some 0#u64, row, ?_⟩
      unfold plan
      compute
  pairs := by
    rintro flow ⟨h, mh, pair⟩
    exfalso
    revert h
    look [HostArm.receiversOf, HostArm.tcpRows]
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
    look [Underway, heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held, Completion.waitingPackets, Completion.high]
  listed := by look [plan]
theorem sprayed : Sprayed compiled := fun p is => by rw [planned] at is; cases is; exact rows)

set_option hygiene false in
/-- `spray::plan` returned `Ok`, for a plan that sprays the packets. -/
macro "sprayed_plan" : command => `(
theorem plan_accepted : Planned compiled := by
  intro p is
  rw [planned] at is
  cases is
  refine ⟨?_, by unfold plan; compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]⟩
  refine plan_accepted_of (labels := false) ?_ (fun _ => ⟨?_, ?_⟩) nofun flag ?_ ((plan_fits_iff _ _).mpr ⟨?_, ?_⟩) ?_ ?_ ?_
  · compute
  · compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
  · unfold plan
    simp [compiled]
  · unfold plan
    compute
  · look [plan]
  · look [plan]
  · unfold plan
    compute [four_fit]
  · exact UScalar.eq_of_val_eq rfl
  · exact UScalar.eq_of_val_eq rfl)

set_option hygiene false in
/-- The hops of the flow, and the notes of the three loops with them. -/
macro "sprayed_notes" : command => `(
theorem route_hops : ∀ f ∈ compiled.flows.val, ∀ reply,
    Start.routeHops compiled f reply = some (railHops reply) := by
  intro f mem reply
  look [] at mem
  subst mem
  have one : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by simp)
  have two : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (by simp)
  have out : spray.collect_pair_forward_hops plan.fabric 0#usize 1#usize (alloc.vec.Vec.new _) = ok (true, ?_) := by
    unfold plan
    compute; rfl
  have back : spray.collect_pair_forward_hops plan.fabric 1#usize 0#usize (alloc.vec.Vec.new _) = ok (true, ?_) := by
    unfold plan
    compute; rfl
  look [plan] at out back
  cases reply <;> look [Start.routeHops, planned, entryOf, Completion.fromSlot, Completion.toSlot, one, two, out, back, Option.filter_some, Option.bind_some]
  all_goals
    rw [show ∀ (l : Slice (event.LinkId × Option event.LinkId)), (⟨l⟩ : alloc.vec.Vec _).val = l.val from fun _ => rfl, lit_val _ (by decide)]
    look [railHops]
theorem noted : ∃ last, Noted compiled last := by
  refine ⟨?last, Unit, Unit, Unit, answers _ _ (.Ok ()), reads fun pair => ⟨lit (railHops pair.2)⟩, (), (), ?first, ?last, none, fun _ f mem back all is => by
    cases Completion.same is
    rw [route_hops f mem]
    cases back <;> exact congrArg some (lit_val _ (by decide)).symm, ?one, ?two, untrimmed, rfl⟩
  case one =>
    compute [usesPaths, railHops, answers, reads, token, ownToken, HostArm.sprays, HostArm.needsChoice, HostArm.forward, HostArm.kindOf, image.PacketKind.is_data, reader, wayOf, senderOf, staged, computes, HostArm.receiversOf, HostArm.tcpRows, no_links, noting, Notes.put, note, leastAt,
      settledPath, Routing.adaptive, imagePath, choices, StoreSpec.Map.empty]
    rfl
  case two =>
    compute [usesPaths, railHops, reads, answers, replyBytes, hasData, HostArm.receiversOf, HostArm.tcpRows, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_max, lit_sum]
    rfl)

set_option hygiene false in
/-- All of these, for an image that sprays the packets of its flow. -/
macro "spray_premises" : command => `(
sprayed_rows
sprayed_plan
sprayed_notes)

end DispatchProof.Accept
