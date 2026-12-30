import Proof.Dispatch.OnSpec.History
import Proof.Dispatch.OnSpec.StageWaits

/-! # From a service to its remote child

The receiving LP uses the content of the packet at the end of this call.
The transmitting LP decodes the same store entry, without the CE bit. The
only other possible difference is the remembered data header of a cut. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {s t : MachineState Rows} {f : Frame Rows}
  {e : DaysExecutor.Event} {p : image.PacketDescriptor}

theorem Crossing.carried (step : Crossing r s f t) (child : e ∈ f.result.children)
    (remote : e.kind = .remoteArrival) (carried : Carries r e p) :
    ∃ y entry, Synced r.image r.shape y t ∧ packets y e.payload = some entry ∧ entry.descriptor = p := by
  obtain ⟨y, sync⟩ := step.result
  have during : r.During y t := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨c, now, there, _⟩ := during.comes _ (step.child child) (.inl remote)
  obtain ⟨_, eq⟩ := carried
  obtain rfl := Option.some.inj (there.symm.trans eq)
  obtain ⟨entry, stored, is⟩ := Option.bind_eq_some_iff.mp (show (packets y e.payload).bind _ = some _ from now)
  split at is
  · cases is
  · cases is; exact ⟨_, entry, sync, stored, rfl⟩

theorem Crossing.identity (step : Crossing r s f t) (listed : Listed r.image r.values.identity)
    (child : e ∈ f.result.children) (remote : e.kind = .remoteArrival) (carried : Carries r e p) :
    (r.image.packetIdentity e.payload).flow = p.flow.val ∧
      (Carrying (r.image.packetIdentity e.payload).kind ↔ Carrying (kindOf p.kind)) := by
  obtain ⟨_, _, sync, stored, rfl⟩ := step.carried child remote carried
  exact identity_of listed sync.valid.2.2.2.2.2.2.2.2.2 stored

/-- The stamp and the words of the selected packet, at the point its link
    takes them. This works for a host turn as well as for either queue. -/
theorem Crossing.served (step : Crossing r s f t) (child : e ∈ f.result.children)
    (remote : e.kind = .remoteArrival) (carried : Carries r e p)
    (busy : f.result.nextState.committedService = [e.payload])
    {time : Option Nat} {d : image.PacketDescriptor}
    (packet : f.result.nextState.privateState.serving = [some (time, d)]) :
    ∃ y, d = unmarked (transmitted y e.payload p) := by
  obtain ⟨y, entry, sync, stored, rfl⟩ := step.carried child remote carried
  have at' := sync.arena _ step.member
  change (((hostStorage r.values.sent).rows y f.node.kind).map (decode ((hostStorage r.values.sent).table y)))[f.node.stateSlot]? = _ at at'
  obtain ⟨row, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  rw [step.here] at eq
  rw [← eq] at busy packet
  change row.busy.toList = _ at busy
  change row.busy.toList.map _ = _ at packet
  rw [busy] at packet
  change [(packets y e.payload).map (active y e.payload)] = _ at packet
  rw [stored] at packet
  exact ⟨y, congrArg Prod.snd (Option.some.inj (List.cons.inj packet).1).symm⟩

end DispatchProof.OnSpec
