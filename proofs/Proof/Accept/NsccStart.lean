import Proof.Accept.NsccInitial
import Proof.Dispatch.OnSpec.NsccSteps

/-!
# Where the history of a pair with NSCC starts

A pair that has sent nothing in an image that the validator accepts has the empty history, at its sender (`Checked.known`) and at its
receiver (`Checked.hears`). A pair whose stage starts in the run gets it then (`Dormant.known`).
-/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce_selective
open SelectiveSpec (minAckSizeBytes)
open SelectiveProof (selectiveSenderState conf receiverState)
open RoceProof (Inventory)
open NsccProof (configOf)

variable {g g' : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} {n : nscc.NsccSender} {stop : Nat}

/-- **What the validator checks for the whole run.** -/
theorem Checked.limits {p : RoceSelectiveReceiverState} {received rate : U64} {i : Inventory RoceSelectiveReceiverState}
    (h : Checked g r s n p received rate i) (pair : Paired g r) : Limits (conf r s) (configOf n.config) i.stop.val := by
  have interval := h.interval pair
  have mtu := h.state.paced.mtu
  have link := (NsccProof.ranges h.controller.good.admitted.valid).link
  have room := h.controller.room
  rw [interval] at room
  refine ⟨h.controller.early, ?_, mtu, room⟩
  show 0 < (r.pacer.mtu_bytes.val * (8 * 1_000_000_000) + n.config.link_bps.val - 1) / n.config.link_bps.val
  have link : 1 ≤ n.config.link_bps.val := link
  exact Nat.div_pos (by omega) link

/-- **A pair that has sent nothing in an accepted image** starts with the empty history. -/
theorem Checked.known {p : RoceSelectiveReceiverState} {received rate : U64} {i : Inventory RoceSelectiveReceiverState}
    (h : Checked g r s n p received rate i) (pair : Paired g r) (silent : s.high_ord.val = 0) (started : i.gated = false) (at_ : Nat) :
    Known g r s n i.stop.val [] 0 at_ (firstSender g r s n) := by
  have holds := h.holds pair silent started
  refine ⟨holds, Story.start _ _ _ _ silent ?_ rfl rfl, h.limits pair⟩
  have valid := NsccProof.valid_of_inv minAckSizeBytes holds.stands.recovered
  obtain ⟨-, -, -, inside⟩ := SelectiveProof.valid_parts valid
  refine List.eq_nil_iff_forall_not_mem.mpr fun o is => ?_
  have := (inside o ((SelectiveProof.mem_iff_in _ _).mpr is)).2.1
  have high : (selectiveSenderState g r s).highOrd = 0 := silent
  omega

/-- **A pair whose stage starts in the run** starts with the empty history too. `limits`: `Checked.limits`, from the first image. No event
reaches the pair before, so its rows are still those of that image. -/
theorem Dormant.known {h : HostSelectiveRoceState} {pairs' : Option HostSelectiveRoceState} {host : NodeId} {now : U64}
    {child : Option scalar.ChildEmission} {back} (d : Dormant g r s n (flowBytes r)) (limits : Limits (conf r s) (configOf n.config) stop)
    (found : scalar.selective.find_sender_mut (some h) g.flow = ok (some (s, some n), back))
    (run : scalar.stage.start_roce g (some h) host now = ok (child, g', pairs')) (at_ : Nat) :
    ∃ r' n' h', g'.kind = .Roce r' ∧ pairs' = some h' ∧ SelectiveProof.controlOf h' g.flow = some n' ∧ n'.config = n.config ∧
      (∀ f, f ≠ g.flow → SelectiveProof.controlOf h' f = SelectiveProof.controlOf h f) ∧
      (∀ f, SelectiveProof.receivedOf h' f = SelectiveProof.receivedOf h f) ∧
      Known g' r' s n' stop [] 0 at_ (NsccSpec.initSender (configOf n.config) now.val false) ∧
      child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ := by
  obtain ⟨r', n', h', kind, is, put, control, config, others, received, holds, child'⟩ := d.starts found run
  refine ⟨r', n', h', kind, put, control, config, others, received, ⟨?_, Story.start _ _ _ _ rfl rfl rfl rfl, ?_⟩, child'⟩
  · rw [is] at holds ⊢; exact holds
  · rw [is, config]; exact limits

/-- **The receiver of a pair that has sent nothing in an accepted image**, also if its stage starts later. -/
theorem Checked.hears {p : RoceSelectiveReceiverState} {received rate : U64} {i : Inventory RoceSelectiveReceiverState}
    (h : Checked g r s n p received rate i) (silent : s.high_ord.val = 0) : Hears (conf r s) [] p received := by
  obtain ⟨low, high, none_⟩ := h.receiver_empty silent
  have mtu := congrArg UScalar.val h.receiver.mtu
  have total := congrArg UScalar.val h.receiver.total
  have empty : (receiverState p).received = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun o is => ?_
    have valid := SelectiveProof.validReceiverState_of_ReceiverInv
      (c := ⟨⟨p.mtu_bytes.val, p.total_bytes.val, 0, 0, false, 0, 0, .none⟩, 0, p.reorder_packets.val, 0⟩) rfl rfl rfl h.receiver.inv
    simp only [SelectiveSpec.validReceiverState, Bool.and_eq_true] at valid
    have inside := List.all_eq_true.mp valid.1.2 o is
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    have top : (receiverState p).highOrd = 0 := high
    omega
  have start : Receives (conf r s) [] (receiverState p) 0 := Receives.start _ low empty
  have start : Receives (conf r s) [] (receiverState p) received.val := by rw [none_]; exact start
  refine ⟨⟨h.receiver.inv, ?_, by rw [mtu, total]; exact h.controller.packets, ?_⟩, mtu.symm, total.symm,
    (congrArg UScalar.val h.receiver.reorder).symm, start⟩
  · rw [start.count]
    show heldBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val _ = _
    rw [mtu, total]
  · have := h.controller.good.admitted.size
    rw [total]
    omega

end DispatchProof.OnSpec.Nscc
