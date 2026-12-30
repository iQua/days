import Proof.Accept.Evaluate
import Proof.Accept.PortRows
import Proof.Accept.CutDelays
import Proof.Accept.AttemptRows
import Proof.Accept.Images.Trim

/-! # The checks of trimming accept a compiled image

The image is that of `configs/roce/trim.toml`: three selective RoCE pairs and ten ports that trim. The theorems run the extracted
checks on it, so [TrimRows](../TrimRows.lean), [PortRows](../PortRows.lean) and [CutDelays](../CutDelays.lean) are about an image that
exists. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Trim

attribute [local congr] lazy
set_option maxHeartbeats 4000000

def config : trim.TrimConfig := ⟨64#u64, 4096#u64, 4096#u64⟩

/-- `trim_config` reads the first port. -/
theorem trims : image.SimulationImage.trim_config compiled = ok (some config) := by
  unfold compiled; compute [config, core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch]

theorem all_alike : ∀ s ∈ compiled.switch_states.val, ∀ q ∈ s.queues.val, validate.trim.alike q (some config) = ok true := by
  each []
  all_goals compute [config]

theorem admits : validate.trim.allow compiled config = ok (.Ok ()) := by
  compute [config, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, core.num.U64.MAX]

/-- So no port has a weighted fair queue, PFC or credits, and each sender is of RoCE. -/
theorem admitted : Trims.Admitted compiled config := Trims.admitted admits

theorem no_marks : validate.departure compiled = ok (.Ok ()) := by compute

/-- The driver sets its flag for this image. -/
theorem raises_flag : scalar.port_options compiled = ok true := by
  unfold scalar.port_options; rw [trims]; simp [core.option.Option.is_some]

/-- The RoCE state of a sender of the image. -/
def roceOf (g : image.FlowGeneratorState) : Option image.RoceGenerator := match g.kind with | .Roce r => some r | _ => none

/-- **Each sender has an MTU that fits in 32 bits.** -/
theorem paces : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, ∀ r, roceOf g = some r → validate.qp.pacing r = ok (.Ok ()) := by
  each []
  all_goals
    intro r is
    simp only [roceOf, Option.some.injEq] at is
    subst is
    compute

/-! ## The high queues -/

/-- The reader of `validate::trim::check_port`. -/
def reader : core.ops.function.Fn Unit event.PayloadId (Option validate.trim.HighPacket) :=
  let read (id : event.PayloadId) := match compiled.initial_packets.val.find? (fun p => p.id = id) with
    | some p => validate.trim.waits p
    | none => ok none
  ⟨⟨⟨fun _ id => read id⟩, fun s id => do let a ← read id; ok (a, s)⟩, fun _ id => read id⟩

theorem high : ∀ s ∈ compiled.switch_states.val, ∀ q ∈ s.queues.val, ∀ port, image.SwitchQueueState.trim_state q = ok (some port) →
    validate.trim.high reader port () = ok (.Ok ()) := by
  each []
  all_goals
    intro port is
    simp only [image.SwitchQueueState.trim_state, ok.injEq, Option.some.injEq] at is
    subst is
    compute

/-! ## The delays of cut packets -/

/-- Keep each hop with its delay. -/
def record : core.ops.function.FnMut (List (ℕ × ℕ × ℕ)) (event.LinkId × event.NodeId × U64 × Bool) Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun l x => ok ((), l ++ [(x.1.val, x.2.1.val, x.2.2.1.val)])⟩

/-- No flow of this image is sprayed, so the loop does not ask for the hops of a plan. -/
def unasked : core.ops.function.Fn Unit (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId)) :=
  ⟨⟨⟨fun _ _ => ok (alloc.vec.Vec.new _)⟩, fun s _ => ok (alloc.vec.Vec.new _, s)⟩, fun _ _ => ok (alloc.vec.Vec.new _)⟩

/-- A header of 64 bytes takes 6 ns at 100 Gb/s, and 500 ns on the link. The links 5, 6, 11 and 13 follow the first switch. -/
theorem cut : validate.packets.shortened unasked record compiled.links.deref compiled.flows.deref compiled.host_states.deref compiled.spray.isSome 64#u64 () [] =
    ok [(5, 6, 506), (6, 1, 506), (11, 6, 506), (6, 1, 506), (13, 6, 506), (6, 1, 506)] := by
  compute [unasked, record]

end DispatchProof.Accept.Trim
