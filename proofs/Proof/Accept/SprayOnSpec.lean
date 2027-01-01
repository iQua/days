import Proof.Accept.Run
import Proof.Accept.Spray
import Proof.Dispatch.OnSpec.SprayFeedbackAccepted
import Proof.Dispatch.OnSpec.SprayModes

/-! # Spraying in the run of an accepted image

`accepted_spraying_on_spec` is `spraying_on_spec` for an image that the validator accepted (`Accepted`). The run starts
with the events of the image (`init`), as in `accepted_on_spec`. `blocked_accepted` shows that the image can have blocked values at the start. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly OnSpec

variable {HeapT M A Y : Type} {HPCC SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- **Spraying in the run of an accepted image is on its specification, in each mode.** The plan is the one of the image. With PLB the run
    has Swift (`SWIFT`), and in the mode `Static` only the flows with PLB are sprayed.
    `spraying_on_spec` explains the conclusion. -/
theorem accepted_spraying_on_spec (a : Accepted HPCC true SWIFT TRIM im last')
    (made : scalar.TransitionState.new im mode = ok (.Ok x))
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC true TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC true TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after) :
    let r := (Start.first HPCC true TRIM c d sides im x log).setting
    ∃ plan, im.spray = some plan ∧ ∀ i visit, log[i]? = some visit →
      (∃ z node handler frame, frames[i]? = some frame ∧ StartsAt d x log i z ∧ SprayCall SWIFT d im plan z visit node handler frame) ∧
      ∀ p value, drawnFor visit.shown p = some value → ChoiceOf d im plan x log (i + 1) p value ∧
        ∀ (z : State) (t : MachineState Rows) (packet : image.PacketDescriptor) (e : StoreSpec.Entry image.PacketDescriptor),
          Synced r.image r.shape z t → z.spray = visit.shown.spray → packet.id = p → SwitchArm.packets z p.val = some e →
          Alike e.descriptor packet →
          (∀ way, HostArm.decodes true z packet = ok (some way) →
            ∃ g, entryOf plan packet.flow = some g ∧ (plan.config.mode ≠ .Adaptive → HostArm.pathsOf r.values.chosen p = some way) ∧ Routes im plan g value (HostArm.forward packet.kind) way) ∧
          (plan.config.mode = .Ecmp ∨ plan.config.mode = .Feedback ∨ plan.config.mode = .Static → HostArm.sprays im packet = true →
            ∃ g way, entryOf plan packet.flow = some g ∧ HostArm.pathsOf r.values.chosen p = some way ∧ Routes im plan g value (HostArm.forward packet.kind) way) := by
  obtain ⟨plan, has⟩ := Option.isSome_iff_exists.mp (flags_of a.driven a.unmixed).spray.symm
  refine ⟨plan, has, spraying_on_spec (r := (Start.first HPCC true TRIM c d sides im x log).setting) rfl ops a.optioned.choosing.hosts
    (a.spraying.woven plan has) has (by simpa using ((plan_fits_iff _ _).mp (a.fits has)).2)
    (fun _ => (plan_checked (a.planned plan has).1).2.2.1)
    (fun active => ⟨(a.adaptive _ has active).1, Bool.eq_false_iff.mpr fun on => by
      cases ((flags_of a.driven a.unmixed).alone on).1⟩) (fun b mem => ?_) made run⟩
  rw [init.1, canonicalizeEvents] at mem
  have mem : b ∈ (Start.first HPCC true TRIM c d sides im x log).setting.image.initialEvents := by simpa using (mem_insertEvents_iff ..).mp mem
  obtain ⟨e, inE, rfl⟩ := List.mem_map.mp mem
  exact ⟨e, inE, rfl⟩

/-! ## Compiled images -/

/-- **The premise about the image holds for the compiled images `Spray` and `SprayFeedback`**, in the modes `Permute` and `Feedback`. -/
theorem spraying_applies : (∃ last, Accepted false true false false Spray.compiled last) ∧ Spray.plan.config.mode = .Permute ∧
    (∃ last, Accepted false true false false SprayFeedback.compiled last) ∧ SprayFeedback.plan.config.mode = .Feedback :=
  ⟨Spray.image_accepted, rfl, SprayFeedback.image_accepted, rfl⟩

/-- The checker of the queue of penalties starts with one mark for each value. -/
private theorem marks (h) : alloc.vec.from_elem_global core.clone.CloneBool false (UScalar.ofNat 4 h) = ok (Small.vec [false, false, false, false]) := by
  obtain ⟨v, run, all, _⟩ := Protocols.success (alloc.vec.from_elem_global_spec core.clone.CloneBool false (UScalar.ofNat 4 h) rfl)
  rw [run]
  exact congrArg ok (alloc.vec.Vec.ext _ _ (all.trans (by simp [Small.vec_val, List.replicate])))

/-- The penalties of a flow of four values where the value 0 is blocked until `t`. -/
def SprayFeedback.blocked (t : U64) : spray.SprayFeedbackState :=
  { cursor := 0#u64, blocked_until := Small.vec [t, 0#u64, 0#u64, 0#u64] (by simp)
    fifo_prev := Small.vec [4294967295#u32, 4294967295#u32, 4294967295#u32, 4294967295#u32]
    fifo_next := Small.vec [4294967295#u32, 4294967295#u32, 4294967295#u32, 4294967295#u32]
    fifo_head := 0#u32, fifo_tail := 0#u32, fifo_count := 1#u32 }

/-- **The validator accepts a flow with a blocked value, but not for longer than the hold time.** This is the flow of the image `SprayFeedback`, whose
    hold time is 5000 ns, with one blocked value and the first event at 0. -/
theorem SprayFeedback.blocked_accepted : ∀ f ∈ SprayFeedback.plan.flows.val,
    validate.spray.validate_flow_spray_state SprayFeedback.plan.config SprayFeedback.plan.fabric { f with feedback := some (blocked 5000#u64) } false false
      (some 0#u64) = ok true ∧
    validate.spray.validate_flow_spray_state SprayFeedback.plan.config SprayFeedback.plan.fabric { f with feedback := some (blocked 5001#u64) } false false
      (some 0#u64) = ok false := by
  intro f mem
  obtain rfl := List.mem_singleton.mp (show f ∈ [_] from mem)
  constructor
  all_goals
    unfold SprayFeedback.plan blocked
    compute [marks]

end DispatchProof.Accept
