import Proof.Dispatch.AdaptiveSlot
import Proof.Dispatch.PortAddress

/-! # The link of the queue selected by the dispatcher -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime Completion AdaptiveProof

variable {im : image.SimulationImage} {route : Slice event.LinkId} {node : event.NodeId} {j : Usize}
    {x : Rust} {n : image.NodeDescriptor} {id : event.PayloadId} {s : image.SwitchState} {slot : Usize}

def Numbered (im : image.SimulationImage) : Prop :=
  ∀ (i : Nat) (l : image.LinkDescriptor), im.links.val[i]? = some l → l.id.val = i

private theorem seek_source (ids : Numbered im) (k : Usize)
    (run : scalar.route_position_loop im.links.deref route node k = ok (none, j))
    (inside : j.val < route.val.length) :
    ∃ l, route.val[j.val]? = some l ∧ Route.sourceOf im.links.deref l = node := by
  rw [scalar.route_position_loop.eq_def] at run
  by_cases lt : k.val < route.val.length
  · have test : k < Slice.len route := lt
    have here := List.getElem?_eq_getElem lt
    simp only [test, ↓reduceIte, readSlice (v := route) (i := k) here, bind_ok] at run
    obtain ⟨opt, look, run⟩ := bound run
    cases opt with
    | none => cases same run
    | some link =>
      obtain ⟨b, diff, run⟩ := bound run
      cases b with
      | true =>
        obtain ⟨t, add, val⟩ := StoreProof.succ_usize k (Nat.le_trans lt route.property)
        simp only [↓reduceIte, add, bind_ok] at run
        exact seek_source ids t run inside
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        cases same run
        obtain ⟨mem, matchesId⟩ := DispatchProof.indexed _ _ _ _ _ look
        have named : link.id = route.val[j.val] := of_decide_eq_true (same matchesId)
        rw [viewVec] at mem
        obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
        refine ⟨link.id, here.trans (congrArg some named.symm), ?_⟩
        rw [Route.sourceOf, viewVec, ids i link found, found]
        exact Route.same_node diff
  · have test : ¬k < Slice.len route := lt
    simp only [test, ↓reduceIte] at run
    cases same run
    exact (lt inside).elim
termination_by route.val.length - k.val

theorem source (ids : Numbered im)
    (run : scalar.route_position im.links.deref route node = ok (.Ok j))
    (inside : j < Slice.len route) :
    ∃ l, route.val[j.val]? = some l ∧ Route.sourceOf im.links.deref l = node := by
  obtain ⟨⟨o, k⟩, scan, run⟩ := bound run
  cases o
  · cases same run
    exact seek_source ids _ scan inside
  · cases same run

theorem egress (whole : x.local_node = none)
    (at' : x.switch_states.val[n.state_slot.val]? = some s) (many : s.queues.val.length ≠ 1)
    (run : scalar.TransitionState.switch_port x n id = ok (.Ok (slot, j))) :
    ∃ d out, x.packet id = ok (.Ok d) ∧ x.packet_egress_link d n.id = ok (.Ok out) ∧
      ∀ l, out = some l → ∃ q, s.queues.val[j.val]? = some q ∧ q.egress_link = some l := by
  unfold scalar.TransitionState.switch_port at run
  obtain ⟨r, look, run⟩ := bound run
  unfold scalar.TransitionState.switch_slot_and_state scalar.TransitionState.local_state_slot
    scalar.state_slot at look
  simp only [whole, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at look
  split at look
  swap
  · cases same look; stopped run
  obtain ⟨state, read, look⟩ := bound look
  cases same look
  kept run
  have found := looked read
  rw [SprayProof.u32_to_usize_val] at found
  cases found.symm.trans at'
  have ne : alloc.vec.Vec.len s.queues ≠ 1#usize :=
    fun eq => many (congrArg UScalar.val eq)
  change (if alloc.vec.Vec.len s.queues = 1#usize then _ else _) = _ at run
  rw [ite_eq_right ne] at run
  unfold scalar.TransitionState.routed_port at run
  obtain ⟨r, packet, run⟩ := bound run
  cases r with
  | Err _ => stopped run
  | Ok d =>
  kept run
  obtain ⟨e, out, run⟩ := bound run
  cases e with
  | Err _ => stopped run
  | Ok link =>
  kept run
  obtain ⟨v, again, run⟩ := bound run
  cases same (read.symm.trans again)
  obtain ⟨k, port, run⟩ := bound run
  dsimp only at run
  split at run
  · rename_i fits
    cases same run
    refine ⟨_, _, packet, out, ?_⟩
    rintro l rfl
    exact addressed port fits
  · cases same run

end DispatchProof.AdaptiveArm
