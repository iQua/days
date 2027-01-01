import Proof.Dispatch.SackTable
import Proof.Dispatch.SavedWrites

/-! # The optional SACK handover at host service -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits} {x y : Rust} {node : image.NodeDescriptor}

/-- Both service paths use the same packet store write. -/
theorem begun_saved {id : event.NodeId} {p : event.PayloadId} {packet : image.PacketDescriptor}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.start_transmission x id p = ok (.Ok packet, y)) :
    saved y.packets = saved x.packets := by
  unfold scalar.TransitionState.start_transmission at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  exact start_saved inv step

/-- The packet kind chooses the source table. The row tag selects the destination. -/
def Kept.replyAt (k : Kept) (kind : image.PacketKind) (p : Nat) : Option image.SackReply :=
  if SackTable.bitmap kind then k.bitmaps p else k.options p

namespace SackTable

abbrev Outbound := Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)
abbrev Return := Result (core.result.Result Unit scalar.ExecutionError × Rust × Children × Outbound)

/-- The service tail probes the packet kind only with port options enabled.
Both paths then send telemetry, emit the pair and stamp the cursor. -/
abbrev hand (PORTS : Bool) (x : Rust) (node : image.NodeDescriptor)
    (target : core.result.Result event.NodeId scalar.ExecutionError) (packet : image.PacketDescriptor)
    (before : Children) (pending : Outbound) (finish : Rust → Return) : Return := do
  if PORTS then
    let b ← scalar.sack.carries_option packet.kind
    if b then
      let (r, z) ← scalar.sack.TransitionState.forward_sack x node target packet
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => finish z
      | .Break residual =>
        let failure ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (failure, z, before, pending)
    else finish x
  else finish x

def Pass (x z : Rust) (node : image.NodeDescriptor)
    (target : core.result.Result event.NodeId scalar.ExecutionError) (packet : image.PacketDescriptor) : Prop :=
  if carries packet.kind then
    scalar.sack.TransitionState.forward_sack x node target packet = ok (.Ok (), z)
  else z = x

theorem hand_ok {PORTS : Bool} {target : core.result.Result event.NodeId scalar.ExecutionError} {packet : image.PacketDescriptor}
    {before out : Children} {pending rest : Outbound} {finish : Rust → Return}
    (run : hand PORTS x node target packet before pending finish = ok (.Ok (), y, out, rest)) :
    ∃ z, (if PORTS then Pass x z node target packet else z = x) ∧ finish z = ok (.Ok (), y, out, rest) := by
  cases PORTS with
  | false => exact ⟨x, rfl, run⟩
  | true =>
  simp only [hand, ite_true, carries_eq, bind_ok] at run ⊢
  split at run
  · rename_i yes
    obtain ⟨⟨r, z⟩, forward, run⟩ := bound run
    cases r with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
      exact ⟨z, by simpa only [Pass, yes, ite_true] using forward,
        by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run⟩
  · rename_i no
    exact ⟨x, by simp [Pass, no], run⟩

/-- After a host pops the ACK, the reply table can change without
changing its row. The old lookup is exactly the one in the host state. -/
theorem host (bit : Bool) {p : event.PayloadId} {s : image.HostState} (kind : node.kind = .Host)
    (here : (states x.hosts)[node.state_slot.val]? = some s)
    (gone : p.val ∉ s.queue.contents.map (·.val)) :
    Absent sentBits x (descriptor node) p.val ∧
      (held x (descriptor node) p.val).read bit =
        if bit then replyIn (bitmapsOf s.swift_receivers) p.val else replyIn (optionsOf s.tcp_receivers) p.val := by
  obtain ⟨id, k, slot⟩ := node
  dsimp only at kind here
  subst k
  refine ⟨?_, by simp only [held, descriptor, role, here, Option.bind_some, SideRecords.read]⟩
  intro r atRow
  change (hosts sentBits x)[slot.val]? = some r at atRow
  rw [hosts, List.getElem?_mapIdx, here] at atRow
  cases atRow
  exact gone

end SackTable
end DispatchProof.HostArm
