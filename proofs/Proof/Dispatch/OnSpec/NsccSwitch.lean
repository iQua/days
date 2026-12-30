import Proof.Dispatch.OnSpec.NsccBook
import Proof.Dispatch.OnSpec.HistorySwitch

/-! # A switch preserves the named NSCC copy -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}

variable {id slot : Nat} {mark : Bool} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}

/-- The high FIFO can only shorten RoCE data. The PSN, time and repair
    flag in the new header still identify the copy. -/
theorem switching (p : Pair) (H : Nscc.Sent) : History.Switching (Travels p H) where
  plain good := good
  cut {d} net link size good := by
    unfold SwitchArrive.reshaped
    split
    · rename_i n hdr cut kind
      exact good.cut kind rfl rfl rfl
    · exact good
  control away := fun _ => irrelevant fun watched => away watched.carrying
  sent good := good.transmitted

theorem at_switch (step : Crossing run m (History.switchFrame id slot a mark input res) u)
    (old : (history run p).At m h) (listed : Listed run.image run.values.identity)
    (call : bodies run arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    (history run p).Advances u h (History.switchFrame id slot a mark input res) h :=
  History.switch step old Change.still (switching p _) listed call

end DispatchProof.OnSpec.Nscc
