import Proof.Dispatch.SwitchPaused
import Proof.Dispatch.SwitchRepaid
import Proof.Dispatch.PortFacts

/-! # Adaptive switches can receive PFC frames but have no credit counters -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}

def Uncontrolled (x : Rust) : Prop :=
  ∀ s ∈ x.switch_states.val, ∀ q ∈ s.queues.val, creditOf q.pfc = none

theorem Uncontrolled.of_image {net : image.SimulationImage}
    (checked : Routing.Uncontrolled net) (on : Routing.adaptive net = true) (still : HostArm.Still net x) :
    Uncontrolled x := fun _ mem _ port => unmonitored checked on still mem port

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem Uncontrolled.credit (off : Uncontrolled x) (whole : x.local_node = none)
    {header : image.CreditReturnHeader}
    (run : scalar.switch.TransitionState.switch_credit_return_arrival x node a header blank = ok (.Ok (), y, out)) :
    False := by
  unfold scalar.switch.TransitionState.switch_credit_return_arrival at run
  split at run
  · cases same run
  obtain ⟨r, home, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at home
  obtain rfl := same home
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨s, putState⟩, readState, run⟩ := bound run
  obtain ⟨atState, _⟩ := taken readState
  obtain ⟨slot, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨⟨q, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atQueue, _⟩ := taken readQueue
  obtain ⟨⟨o, back⟩, lend, run⟩ := bound run
  have no := off s (List.mem_of_getElem? atState) q (List.mem_of_getElem? atQueue)
  have none' := (credit_borrowed lend).1.trans no
  subst o
  cases same run

/-- At a successful adaptive arrival, precisely the PFC branch bypasses
    queue selection. An unused credit descriptor cannot take either arm. -/
theorem Uncontrolled.arrival {trim : Bool} {e : StoreSpec.Entry image.PacketDescriptor}
    (off : Uncontrolled x) (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (present : packets x a.payload.val = some e)
    (run : scalar.switch.TransitionState.switch_remote_arrival false true trim x node a blank = ok (.Ok (), y, out)) :
    (∃ h, e.descriptor.kind = .Pfc h ∧
      scalar.switch.TransitionState.switch_pfc_remote_arrival x node a h blank = ok (.Ok (), y, out)) ∨
    ((∀ h, e.descriptor.kind ≠ .Pfc h) ∧ (∀ h, e.descriptor.kind ≠ .CreditReturn h) ∧
      scalar.switch.TransitionState.queued_arrival false true trim x node a e.descriptor blank = ok (.Ok (), y, out)) := by
  unfold scalar.switch.TransitionState.switch_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err _ => simp at run
  | Ok d =>
  obtain ⟨e', stored, rfl⟩ := HostArm.packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored.symm.trans present)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases is : e'.descriptor.kind with
  | Pfc header => rw [is] at run; exact .inl ⟨header, rfl, run⟩
  | CreditReturn header => rw [is] at run; exact False.elim (off.credit whole run)
  | _ =>
    rw [is] at run
    exact .inr ⟨(fun _ no => by cases no), (fun _ no => by cases no), run⟩

end DispatchProof.SwitchReady
