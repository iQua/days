import Proof.Local.RowsBase

/-! # SACK sender and receiver transitions

Only feedback can take a live row from the sender table. Its payload is that of the
current arrival, excluded by the arrival branch of `Undue`. -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (optionsOf)
open scalar.sack.TransitionState

variable {F : Rows} {s : image.HostState} {R : Owed} {g k : State} {n : Node}

abbrev SackLoan := Option image.SackHost × (Option image.SackHost → image.TcpReceivers)

inductive BorrowSack (F : Rows) : SackLoan → SackLoan → Prop
  | empty {b c} : BorrowSack F (none, b) (none, c)
  | present {h : image.SackHost} :
      Holding F h.live →
      BorrowSack F (some h, fun o => .WithSack (match o with | some a => a | _ => h))
        (some { h with live := lessRows F h.live }, fun o => .WithSack
          (match o with | some a => a | _ => { h with live := lessRows F h.live }))

@[agree] theorem borrow {t : image.TcpReceivers} (H : Holding F (optionsOf t)) :
    Follow (Calls (BorrowSack F)) (image.TcpReceivers.sack_mut t) (image.TcpReceivers.sack_mut (lessReceivers F t)) := by
  rintro x run -
  cases t with
  | Plain => cases Completion.same run; exact ⟨_, rfl, .empty⟩
  | WithSack h =>
    cases Completion.same run
    exact ⟨_, rfl, .present (h := h) H⟩

inductive Ready (F : Rows) : scalar.sack.Input → Prop
  | start : Ready F .Start
  | expiry : Ready F .Expiry
  | feedback {p : Packet} : F p.id.val = none → Ready F (.Feedback p)

/-- Expose the live map after rewrapping a changed sender or receiver table. -/
@[write] theorem keep_table {t u} (H : Holding F t) (same : u = t) : Holding F u := same.symm ▸ H

set_option maxHeartbeats 1600000 in
@[agree] theorem step {source pos input} {B : Rows} (H : Holding F (optionsOf s.tcp_receivers))
    (bits : Holding B (HostArm.bitmapsOf s.swift_receivers)) (visible : Ready F input) :
    Follow (Steps fun a b x y => a = b ∧ y = { x with tcp_receivers := lessReceivers F x.tcp_receivers, swift_receivers := lessEnds B x.swift_receivers } ∧
      Holding F (optionsOf x.tcp_receivers) ∧ Holding B (HostArm.bitmapsOf x.swift_receivers))
      (scalar.sack.step source s pos input)
      (scalar.sack.step source { s with tcp_receivers := lessReceivers F s.tcp_receivers, swift_receivers := lessEnds B s.swift_receivers } pos input) := by
  unfold scalar.sack.step
  cases visible <;> walk

@[agree] theorem run_step {flow now input} (O : Owing R g k) (visible : Ready (R.host (home n).val false) input) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (sack_step g n flow now input) (sack_step k n flow now input) := by
  unfold sack_step
  walk

@[agree] theorem receive {p h} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (sack_receive g n p h) (sack_receive k n p h) := by
  unfold sack_receive
  walk

@[agree] theorem attach {a blocks} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (attach_sack g n a blocks) (attach_sack k n a blocks) := by
  unfold attach_sack
  walk

@[agree] theorem host_activate_wrapped_stage {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.activate_wrapped_stage g node parent flow) (scalar.host.TransitionState.activate_wrapped_stage k node parent flow) := by
  unfold scalar.host.TransitionState.activate_wrapped_stage
  walk

end LocalProof.Rows
