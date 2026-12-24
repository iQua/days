import Proof.Accept.Rows
import Proof.Pfc.ValidatedMonitor

/-! # What the validator says about the PFC monitors of a port

`pfc::monitor` checks the thresholds of each monitor. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open DispatchProof.Completion (pfcOf)

variable {im : Image}

open PfcControl PfcControl.Validated in
/-- **`pfc::monitor` accepted each monitor of each port**, with the packets that wait at the port. -/
def Metered (im : Image) : Prop :=
  ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p, pfcOf q.pfc = some p → ∀ m ∈ p.ingresses.val,
    ∃ (D F : Type) (put : Declare D) (get : Validated.Resident F) (_ : Declarations put) (ctx : F) (waiters : Waiters) (left right : Slice event.PayloadId)
      (controlled reverse : image.LinkDescriptor) (delay : U64) (reachable : Admission.Counters) (owner : event.NodeId) (d d' : D),
      controlled.id = m.controlled_link ∧ reverse.delay_ns 64#u64 = ok (.Ok delay) ∧
      (∀ x ∈ left.val ++ right.val, waiters.resolves get ctx x) ∧
      validate.pfc.monitor get put (owner, m) controlled delay reachable (left, right) ctx d = ok (.Ok (), d')

/-- **The thresholds of each port are in order**, and so are its sets of controllers, which are `BTreeSet`s. -/
theorem Metered.sound (run : Metered im) (sets : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p, pfcOf q.pfc = some p →
    ∀ c ∈ p.paused_by_controller.val, SwitchArm.Ascending c) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p,
    pfcOf q.pfc = some p → SwitchArm.PauseSound p := by
  refine fun s ms q mq p is => ⟨fun m mm i small => ?_, sets s ms q mq p is⟩
  obtain ⟨D, F, put, get, decl, ctx, waiters, left, right, controlled, reverse, delay, reachable, owner, d, d', id, time, lookup, run⟩ :=
    run s ms q mq p is m mm
  exact ((PfcControl.Validated.checked_monitor decl waiters left right reverse delay reachable id time lookup run).2 i small).1

end DispatchProof.Accept
