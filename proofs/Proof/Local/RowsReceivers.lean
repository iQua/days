import Proof.Local.RowsRecord

/-! # Host receivers seen by the scalar and filtered runs -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (optionsOf states)

variable {F : Rows} {t : image.TcpReceivers} {R : Owed} {g k : State} {n : Node}

open image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState in
/-- A loan of the ordinary TCP rows keeps the whole live-reply table. -/
@[agree] theorem receivers (held : Holding F (optionsOf t)) :
    Follow (Calls fun x y => ∃ rows back, x = (rows, back) ∧ y = (rows, fun a => lessReceivers F (back a)) ∧
      ∀ a, Holding F (optionsOf (back a))) (deref_mut t) (deref_mut (lessReceivers F t)) := by
  rintro x run -
  cases t <;> simp only [deref_mut] at run <;> cases Completion.same run <;>
    exact ⟨_, rfl, _, _, rfl, rfl, fun _ => held⟩

inductive ReadHost (F : Rows) : Option image.HostState → Option image.HostState → Prop
  | empty : ReadHost F none none
  | found {s : image.HostState} : Holding F (optionsOf s.tcp_receivers) →
      ReadHost F (some s) (some { s with tcp_receivers := lessReceivers F s.tcp_receivers })

@[agree] theorem state {hs ks} {i : Usize} {f : Nat → Rows} (H : FilterHosts f hs ks) :
    Follow (Calls (ReadHost (f i.val))) (scalar.HostStore.state hs i) (scalar.HostStore.state ks i) := by
  rintro x run -
  rw [read_host] at run
  cases Completion.same run
  refine ⟨_, read_host _ _, ?_⟩
  rw [H.rows, List.getElem?_mapIdx]
  cases h : (states hs)[i.val]? with
  | none => exact .empty
  | some s => exact .found (H.has _ _ h)

@[agree] theorem host_state (O : Owing R g k) :
    Follow (Tries fun s t => t = { s with tcp_receivers := lessReceivers (R.host (home n).val) s.tcp_receivers } ∧
      Holding (R.host (home n).val) (optionsOf s.tcp_receivers))
      (scalar.TransitionState.host_state g n) (scalar.TransitionState.host_state k n) := by
  unfold scalar.TransitionState.host_state
  walk

inductive ReadSack (F : Rows) : Option image.SackHost → Option image.SackHost → Prop
  | empty : ReadSack F none none
  | found {h : image.SackHost} : ReadSack F (some h) (some { h with live := lessRows F h.live })

@[agree] theorem table : Follow (Calls (ReadSack F)) (image.TcpReceivers.sack t) (image.TcpReceivers.sack (lessReceivers F t)) := by
  rintro x run -
  cases t <;> simp only [image.TcpReceivers.sack] at run <;> cases Completion.same run <;>
    exact ⟨_, rfl, by constructor⟩

open scalar.sack.TransitionState

@[agree] theorem endpoint {flow sender} (O : Owing R g k) :
    Follow (Tries Eq) (sack_endpoint g n flow sender) (sack_endpoint k n flow sender) := by
  unfold sack_endpoint
  walk

@[agree] theorem sack_enabled (O : Owing R g k) :
    Follow (Tries Eq) (sack_host g n) (sack_host k n) := by
  unfold sack_host
  walk

end LocalProof.Rows
