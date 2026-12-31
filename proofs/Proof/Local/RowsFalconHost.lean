import Proof.Local.RowsArrival

/-! # Falcon packet reception and timers with reply rows in flight -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.host.falcon.TransitionState

variable {S : Bool} {R : Owed} {g k : State} {n : Node} {parent : event.Event}
  {p : Packet} {children : alloc.vec.Vec event.Event}

open DispatchProof.HostArm (bitmapsOf)
open DispatchProof.Completion (same)

variable {F : Rows} {rs : Option image.SwiftHostReceivers}

abbrev EndLoan := Option image.FalconHost × (Option image.FalconHost → Option image.SwiftHostReceivers)

inductive BorrowEnds (F : Rows) : EndLoan → EndLoan → Prop
  | missing {rs : Option image.SwiftHostReceivers} : Holding F (bitmapsOf rs) →
      BorrowEnds F (none, fun _ => rs) (none, fun _ => lessEnds F rs)
  | present {e : image.FalconHost} {rows : Slice image.SwiftReceiverState} :
      Holding F e.live →
      BorrowEnds F (some e, fun o => some ⟨rows, some (match o with | some v => v | _ => e)⟩)
        (some { e with live := lessRows F e.live }, fun o => some ⟨rows, some (match o with | some v => v | _ => { e with live := lessRows F e.live })⟩)

@[agree] theorem ends (H : Holding F (bitmapsOf rs)) :
    Follow (Calls (BorrowEnds F)) (scalar.host.falcon.ends rs) (scalar.host.falcon.ends (lessEnds F rs)) := by
  rintro x run -
  rcases rs with _ | ⟨rows, _ | e⟩ <;> cases same run
  · exact ⟨_, rfl, .missing H⟩
  · exact ⟨_, rfl, .missing H⟩
  · exact ⟨_, rfl, .present (e := e) (rows := rows) H⟩

@[agree] theorem labelled {flow} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.has_label g flow) (scalar.TransitionState.has_label k flow) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem answer {reply} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (falcon_answer S g n parent reply children) (falcon_answer S k n parent reply children) := by
  unfold falcon_answer
  walk

@[agree] theorem ack_timer {flow} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (falcon_ack_timer g n parent flow children) (falcon_ack_timer k n parent flow children) := by
  unfold falcon_ack_timer
  walk

@[agree] theorem held_ack {flow} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (falcon_held_ack g n parent flow) (falcon_held_ack k n parent flow) := by
  unfold falcon_held_ack
  walk

@[agree] theorem due_ack {flow} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_falcon_ack_due S g n parent flow children) (host_falcon_ack_due S k n parent flow children) := by
  unfold host_falcon_ack_due
  walk

@[agree] theorem receive_data {header label causes} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (falcon_receive g n parent p header label causes) (falcon_receive k n parent p header label causes) := by
  unfold falcon_receive
  walk

@[agree] theorem data_arrival {header} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_falcon_data S g n parent p header children) (host_falcon_data S k n parent p header children) := by
  unfold host_falcon_data
  walk

@[agree] theorem expiry (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (falcon_expire g n parent children) (falcon_expire k n parent children) := by
  unfold falcon_expire
  walk

@[agree] theorem timeout (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_falcon_timeout g n parent children) (host_falcon_timeout k n parent children) := by
  unfold host_falcon_timeout
  walk

end LocalProof.Rows
