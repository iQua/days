import Proof.Dispatch.PortInstall
import Proof.Dispatch.SwitchReady

/-! # Publishing a control frame before a switch service

The local policy gives a candidate frame. A sibling port can still
hold the same link and priority paused after this service. Only
publication reads the sibling queues. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open ControlFrame (frameOf pfcFrame pfcPacket)
open AdaptiveProof.Publication (publishPlan requests single_queue)

def serviceFrame (qs : List image.SwitchQueueState) (frame : Option (Recorded × image.PacketDescriptor)) :
    Option (Recorded × image.PacketDescriptor) :=
  frame.bind fun f =>
    match f.2.kind with
    | .Pfc h =>
      if 1 < qs.length ∧ h.pause.toNat < qs.countP (PfcControl.asks h.controlled_link h.priority.val)
      then none else some f
    | _ => some f

theorem serviceFrame_plan (qs : List image.SwitchQueueState) (net : image.SimulationImage)
    (plan : Option scalar.PfcFramePlan) (a : Raw) (seq : U64) :
    serviceFrame qs (frameOf net plan a seq) = frameOf net (publishPlan qs plan) a seq := by
  cases plan with
  | none => rfl
  | some f =>
    simp only [publishPlan, Option.bind_some, requests]
    by_cases h : 1 < qs.length ∧ f.header.pause.toNat <
        qs.countP (PfcControl.asks f.header.controlled_link f.header.priority.val) <;>
      cases sent : pfcFrame net f a seq <;>
      simp [serviceFrame, frameOf, sent, pfcPacket, h]

namespace Policy

def shared (policy : Policy) (r : Kept) (j : Nat) (k : Kept) (seen : List Seen) (i : Nat)
    (a : Raw) (seq : U64) : Option (Recorded × image.PacketDescriptor) :=
  serviceFrame (r.install j (policy.start k seen i a)).queues (policy.sends k seen i a seq)

/-- Service at the focused queue, with the complete switch for publication. -/
def atRow (policy : Policy) (r : Row Kept) (j : Nat) : Policy :=
  { policy with sends := match r.layout with
    | none => policy.sends
    | some _ => policy.shared r.rest j }

theorem atRow_one {r : Row Kept} (one : r.layout = none) (policy : Policy) (j : Nat) :
    policy.atRow r j = policy := by simp only [atRow, one]

theorem atRow_sent {r : Row Kept} {j i : Nat} {policy : Policy} {k : Kept} {seen : List Seen}
    {a : Raw} {seq : U64} {frame : Recorded × image.PacketDescriptor}
    (sent : (policy.atRow r j).sends k seen i a seq = some frame) :
    policy.sends k seen i a seq = some frame := by
  by_cases one : r.layout = none
  · rw [atRow_one one] at sent
    exact sent
  · simp only [atRow, Row.layout_some one, shared, serviceFrame] at sent
    obtain ⟨f, local', chosen⟩ := Option.bind_eq_some_iff.mp sent
    split at chosen
    · split at chosen <;> cases chosen
      exact local'
    · cases chosen; exact local'

theorem atRow_plan {r : Row Kept} {j i : Nat} {policy : Policy} {k after : Kept} {seen : List Seen}
    {a : Raw} {seq : U64} {net : image.SimulationImage} {plan : Option scalar.PfcFramePlan}
    (sent : policy.sends k seen i a seq = frameOf net plan a seq)
    (installed : after = putPort r j (policy.start k seen i a))
    (size : r.layout = none → after.queues.length ≤ 1) :
    (policy.atRow r j).sends k seen i a seq = frameOf net (publishPlan after.queues plan) a seq := by
  by_cases one : r.layout = none
  · rw [atRow_one one, single_queue (size one), sent]
  simp only [atRow, Row.layout_some one, shared, sent, serviceFrame_plan, installed, putPort]

end Policy
end DispatchProof.SwitchReady
