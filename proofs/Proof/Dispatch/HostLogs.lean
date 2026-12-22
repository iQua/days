import Proof.Dispatch.HostJoin
import Proof.Dispatch.TcpLedger

/-! # The table of sent segments, after a call that queues packets -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std RustTime DaysExecutor
open Model Completion SwitchArm

/-- **The table took at most the packets `ps`, and each of them is stored and waits in the queue.** So each
    packet of the table still belongs to one flow. -/
theorem Seats.logs {sentBits : SentBits} {x y : Rust} {place : Nat} {R N : Row Kept} {j : Join} {echoes : Bool} {seq : U64} {sends : Nat}
    {image : SimulationImage (family (Role Kept))} {before : MachineState (family (Role Kept))} {ps : List RustTime.image.PacketDescriptor}
    (E : Seats sentBits x y place R N j echoes seq sends)
    (unissued : ∀ p ∈ j.fresh ++ j.later, ¬Below image (counters payloads) before p)
    (adds : TcpLedger.Adds x.tcp_sent_segments y.tcp_sent_segments ps)
    (stored : ∀ p ∈ ps, (∃ r, packets y p.id.val = some r ∧ r.descriptor.flow = p.flow) ∧ p.id.val ∈ j.queue)
    (once : SentOnce x) (issued : ∀ p, SentHas x p → Below image (counters payloads) before p) :
    SentOnce y ∧ ∀ p, SentHas y p → SentHas x p ∨ p ∈ j.queue := by
  refine once.step issued adds (fun p e' at' => ?_) stored
  by_cases new : p ∈ j.fresh ++ j.later
  · exact .inr (unissued p new)
  · obtain ⟨e, was, alike, _⟩ := E.kept p new e' at'
    exact .inl ⟨e, was, alike.flow.symm⟩

end DispatchProof.HostArm
