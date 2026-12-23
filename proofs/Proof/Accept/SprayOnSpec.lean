import Proof.Accept.Run
import Proof.Accept.Spray
import Proof.Dispatch.OnSpec.SprayFeedbackAccepted
import Proof.Dispatch.OnSpec.SprayModes

/-! # Spraying in the run of an accepted image

`accepted_spraying_on_spec` is `spraying_on_spec` for an image that the validator accepted (`Accepted`). In the mode `Feedback` it takes one more fact
of the image: no value is blocked at the start (`Unblocked`). The compiler makes only such images. The validator accepts others, as
`blocked_accepted` shows. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly OnSpec

variable {HeapT M A Y : Type} {HPCC : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- **Spraying in the run of an accepted image is on its specification, in each of the four modes.** The plan is the one of the image.
    `spraying_on_spec` explains the conclusion. -/
theorem accepted_spraying_on_spec (a : Accepted HPCC true false im last')
    (unblocked : ∀ plan, im.spray = some plan → plan.config.mode = .Feedback → Unblocked plan)
    (made : scalar.TransitionState.new im mode = ok (.Ok x))
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true false)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (run : let r := (Start.first HPCC true c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    let r := (Start.first HPCC true c d sides im x log).setting
    ∃ plan, im.spray = some plan ∧ ∀ i visit, log[i]? = some visit →
      (∃ z node handler frame, frames[i]? = some frame ∧ StartsAt d x log i z ∧ SprayCall d im plan z visit node handler frame) ∧
      ∀ p value, drawnFor visit.shown p = some value → ChoiceOf d im plan x log (i + 1) p value ∧
        ∀ (z : State) (t : MachineState Rows) (packet : image.PacketDescriptor) (e : StoreSpec.Entry image.PacketDescriptor),
          Synced r.image r.shape z t → z.spray = visit.shown.spray → packet.id = p → SwitchArm.packets z p.val = some e →
          Alike e.descriptor packet →
          (∀ way, HostArm.decodes true z packet = ok (some way) →
            ∃ g, entryOf plan packet.flow = some g ∧ HostArm.pathsOf r.values.chosen p = some way ∧ Routes im plan g value way) ∧
          (plan.config.mode = .Ecmp ∨ plan.config.mode = .Feedback → HostArm.sprays im packet = true →
            ∃ g way, entryOf plan packet.flow = some g ∧ HostArm.pathsOf r.values.chosen p = some way ∧ Routes im plan g value way) := by
  obtain ⟨plan, has⟩ := Option.isSome_iff_exists.mp (flags_of a.driven a.unmixed).2.1.symm
  exact ⟨plan, has, spraying_on_spec (r := (Start.first HPCC true c d sides im x log).setting) rfl ops (a.spraying.woven plan has) has (by simpa using ((plan_fits_iff _ _).mp (a.fits plan has)).2)
    (fun feedback => ⟨a.configured plan has, unblocked plan has feedback⟩) made run⟩

/-! ## Compiled images -/

/-- **The premises about the image hold for the compiled image `Spray`**, in the mode `Permute`. -/
theorem Spray.spraying_applies : (∃ last, Accepted false true false Spray.compiled last) ∧
    ∀ plan, Spray.compiled.spray = some plan → plan.config.mode = .Feedback → Unblocked plan :=
  ⟨Spray.image_accepted, fun plan is => by rw [Spray.planned] at is; cases is; exact nofun⟩

/-- **And for the compiled image `SprayFeedback`**, in the mode `Feedback`. -/
theorem SprayFeedback.spraying_applies : (∃ last, Accepted false true false SprayFeedback.compiled last) ∧
    ∀ plan, SprayFeedback.compiled.spray = some plan → plan.config.mode = .Feedback ∧ Unblocked plan := by
  refine ⟨SprayFeedback.image_accepted, ?_⟩
  intro plan is
  rw [SprayFeedback.planned] at is
  cases is
  refine ⟨rfl, fun f mem fb is => ?_⟩
  obtain rfl := List.mem_singleton.mp (show f ∈ [_] from mem)
  cases is
  rfl

/-- The checker of the queue of penalties starts with one mark for each value. -/
private theorem marks (h) : alloc.vec.from_elem_global core.clone.CloneBool false (UScalar.ofNat 4 h) = ok (Small.vec [false, false, false, false]) := by
  obtain ⟨v, run, all, _⟩ := Protocols.success (alloc.vec.from_elem_global_spec core.clone.CloneBool false (UScalar.ofNat 4 h) rfl)
  rw [run]
  exact congrArg ok (alloc.vec.Vec.ext _ _ (all.trans (by simp [Small.vec_val, List.replicate])))

/-- The penalties of a flow of four values where the value 0 is blocked until 100 ns. -/
def SprayFeedback.blocked : spray.SprayFeedbackState :=
  { cursor := 0#u64, blocked_until := Small.vec [100#u64, 0#u64, 0#u64, 0#u64]
    fifo_prev := Small.vec [4294967295#u32, 4294967295#u32, 4294967295#u32, 4294967295#u32]
    fifo_next := Small.vec [4294967295#u32, 4294967295#u32, 4294967295#u32, 4294967295#u32]
    fifo_head := 0#u32, fifo_tail := 0#u32, fifo_count := 1#u32 }

/-- **The validator accepts a flow with a blocked value**, so `Unblocked` does not follow from `Accepted`. This is the flow of the image
    `SprayFeedback` with the state `blocked`, and its check returns `true`. -/
theorem SprayFeedback.blocked_accepted : ∀ f ∈ SprayFeedback.plan.flows.val,
    validate.spray.validate_flow_spray_state SprayFeedback.plan.config SprayFeedback.plan.fabric { f with feedback := some blocked } false false
      (some 0#u64) = ok true ∧ blocked.fifo_count ≠ 0#u32 := by
  intro f mem
  obtain rfl := List.mem_singleton.mp (show f ∈ [_] from mem)
  refine ⟨?_, by decide⟩
  unfold SprayFeedback.plan blocked
  compute [marks]

end DispatchProof.Accept
