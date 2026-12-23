import Proof.Accept.Together

/-! # The premises about spraying

`spray_premises` proves for the image `compiled` of the open namespace what `validate_spray_image` checks, and the notes of the two
loops. The argument is the list of the hops of both paths of the one flow, as `for_each_forward_hop` gives them. No packet of the
image has a choice. Either no packet is data, or the data waits at its source and its sender sends it next (`early`). -/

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
theorem joined : Joined compiled plan.fabric := by
  unfold Joined SprayProof.HostsWired SprayProof.RailWired SprayProof.Joins
  look [plan, endsOf, placeOf]
theorem woven : Woven compiled plan where
  joined := joined
  flows := by
    intro f mf
    look [plan] at mf
    subst mf
    refine ⟨false, false, some 0#u64, ?_⟩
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
theorem seated : Seated compiled plan := by
  constructor
  · look [plan, entryOf]
  · look [plan, entryOf]
  · intro f mf s is _
    look [] at mf
    subst mf
    look [plan, entryOf] at is
    subst is
    unfold plan
    exact ⟨_, by compute; rfl, by simp [SprayProof.decodedLinks, vec_val, Array.make]⟩
theorem sprayable : Sprayable compiled where
  woven p is := by rw [planned] at is; cases is; exact woven
  seated p is := by rw [planned] at is; cases is; exact seated
  lively := by
    constructor
    · look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held]
    · look []
theorem configured : ∀ p, compiled.spray = some p → spray.config_valid p.config = ok true := by
  intro p is
  rw [planned] at is
  cases is
  unfold plan
  compute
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
    compute [answers, reads, token, ownToken, held, senderOf, staged, computes, HostArm.receiversOf, no_links, noting, Notes.put, note, leastAt,
      sprayedPath, imagePath, choices, StoreSpec.Map.empty]
    rfl
  case two =>
    compute [reads, answers, replyBytes, hasData, HostArm.receiversOf, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_max, lit_sum]
    rfl
theorem early : ∀ q ∈ compiled.initial_packets.val, HostArm.sprays compiled q = true → imagePath compiled q.id = none →
    ∃ s ∈ compiled.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧ ¬HostArm.Idle g ∧
      (HostArm.fixedOf g).2.least ≤ q.size_bytes.val := by
  each []
  first
    | (intro on; simp [HostArm.sprays, HostArm.forward, image.PacketKind.is_data] at on; done)
    | (intro _ _; look [HostArm.Idle, HostArm.fixedOf, HostArm.Transport.least]))

end DispatchProof.Accept
