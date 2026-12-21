import Proof.Dispatch.Arms
import Proof.Dispatch.AdapterWitness
import Proof.Dispatch.Admission

/-! # The per-arm assembly on the projected FIFO port

The port of `Port.lean` is a binding of one body, not of nine arms of
`dispatch_selected`. Running that body on every arm gives one `Arm` per
handler, and `Arms.binding` reassembles D1c's `Binding` of the union, so
the assembly is satisfiable on a real driver. -/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof FelProof.Live

theorem port_arm (hot : Bool) (h : model.TransitionHandler) :
    Arm (TimerBuffer.idle (driver hot) view (port_take hot)) network Fired api.marks h :=
  ⟨(binding hot).protocol, HandlesAt.of_handles (port_handles hot) h⟩

theorem port_arms (hot : Bool) :
    Binding api (driver hot) network (Dispatched fun _ => Fired) view :=
  Arms.binding _ (port_arm hot) rfl rfl static_image

end DispatchProof.Tcp
