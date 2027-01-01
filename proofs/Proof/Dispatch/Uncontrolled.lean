import Proof.Dispatch.SwitchPaused
import Proof.Dispatch.SwitchRepaid
import Proof.Dispatch.PortFacts

/-! # Successful control frames need a corresponding monitor

Even if the initial packet table contains an unused control frame,
the handler cannot successfully deliver it at an unmonitored switch. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}

def Uncontrolled (x : Rust) : Prop :=
  ∀ s ∈ x.switch_states.val, ∀ q ∈ s.queues.val, pfcOf q.pfc = none ∧ creditOf q.pfc = none

theorem Uncontrolled.of_image {net : image.SimulationImage}
    (checked : Routing.Uncontrolled net) (on : Routing.adaptive net = true) (still : HostArm.Still net x) :
    Uncontrolled x := fun _ mem _ port => unmonitored checked on still mem port

private theorem no_sets {slot i : Usize} {port} (off : Uncontrolled x)
    (run : portOps.read x slot i = ok port) : port.sets = none := by
  change scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read x slot i = _ at run
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read at run
  obtain ⟨s, read, run⟩ := bound run
  obtain ⟨q, found, run⟩ := bound run
  have pfc := (off s (List.mem_of_getElem? (looked read)) q (List.mem_of_getElem? (looked found))).1
  rw [pfc_state_is, pfc, bind_ok] at run
  cases k : q.scheduler <;> simp only [k] at run <;> obtain ⟨⟨_, _⟩, _, run⟩ := bound run <;> cases same run <;> rfl

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem Uncontrolled.pause (off : Uncontrolled x) {header : image.PfcHeader}
    (run : scalar.switch.TransitionState.switch_pfc_remote_arrival x node a header blank = ok (.Ok (), y, out)) :
    False := by
  unfold scalar.switch.TransitionState.switch_pfc_remote_arrival at run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok p =>
  obtain ⟨slot, s⟩ := p
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  unfold scalar.pfc.reception.switch at run
  obtain ⟨⟨r, out1⟩, decide', run⟩ := bound run
  cases r with
  | Err e => simp [uncurry] at run
  | Ok p =>
  unfold scalar.pfc.reception.prepare at decide'
  obtain ⟨r, _, decide'⟩ := bound decide'
  cases r with
  | Err e => simp at decide'
  | Ok m =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decide'
  obtain ⟨port, read, decide'⟩ := bound decide'
  rw [no_sets off read] at decide'
  simp [lift, scalar.pfc.reception.controlled, core.option.Option.ok_or] at decide'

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
  have no := (off s (List.mem_of_getElem? atState) q (List.mem_of_getElem? atQueue)).2
  have none' := (credit_borrowed lend).1.trans no
  subst o
  cases same run

end DispatchProof.SwitchReady
