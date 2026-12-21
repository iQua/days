import Proof.Dispatch.Initial
import Proof.Dispatch.AdapterWitness
import Proof.Dispatch.Admission

/-! # The per-arm assembly on the projected FIFO port

The port of `Port.lean` is a binding of one body, not of nine arms of
`dispatch_selected`. Running that body on every arm gives one `Arm` per
handler, and `Arms.binding` reassembles D1c's `Binding` of the union, so
the assembly is satisfiable on a real driver.

The port's view keeps its cursor outside the role state, so it is not
`Decoded`. D1d's `Loose` family, whose private state is the cursor,
gives a one-host image that is `Decoded` and `OriginsStored`, and its
re-arm body `Advances`. -/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof FelProof.Live

theorem port_arm (hot : Bool) (h : model.TransitionHandler) :
    Arm (TimerBuffer.idle (driver hot) view (port_take hot)) network Fired api.marks h :=
  ⟨(binding hot).protocol, HandlesAt.of_handles (port_handles hot) h⟩

theorem port_arms (hot : Bool) :
    Binding api (driver hot) network (Dispatched fun _ => Fired) view :=
  Arms.binding _ (port_arm hot) rfl rfl static_image

end DispatchProof.Tcp

namespace DispatchProof.Loose

open Aeneas Aeneas.Std DaysExecutor

/-- One host whose stored private state is its cursor 7. -/
def stored : SimulationImage Blank :=
  { stopTimeNs := 100, nodes := [node]
    stateArena := fun | .host => [input 7] | .switch => []
    links := [], channels := [], initialEvents := []
    packetIdentity := fun id => ⟨id, 0, 0, .data⟩
    initialPacketStore := fun _ => [], initialNextOriginSeq := fun _ => 7
    payloadBytes := fun _ => 0 }

/-- The image's own arena with the cursor read from it. -/
def decoded : View Blank Unit where
  arena _ := stored.stateArena
  cursor _ _ := 7
  valid _ _ := True

theorem decoded_at : Decoded stored decoded own () where
  stored n mem := by
    simp only [stored, List.mem_singleton] at mem
    subst mem
    exact ⟨input 7, rfl, rfl⟩
  ghost _ _ := rfl

theorem origins : OriginsStored stored own := by
  intro n mem
  simp only [stored, List.mem_singleton] at mem
  subst mem
  exact ⟨input 7, rfl, rfl⟩

theorem decoded_initial : decoded.cursor () = stored.initialNextOriginSeq :=
  decoded_at.initial rfl origins

/-- The re-arm stores its cursor plus its one record. -/
theorem advances : Advances arm own := by
  intro h n a mark state seq rows req r call
  obtain ⟨_, rfl, _, rfl, _, same⟩ := call
  cases eq_of_heq same
  rfl

end DispatchProof.Loose
