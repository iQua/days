import Proof.Dispatch.OnSpec.AdaptiveTrail
import Proof.Dispatch.OnSpec.AdaptiveSteps

/-! # The first rank of a reply

The host starts a fresh reverse path even if the incoming packet
has no entry in the table. The number allocated by the receiver
is above every earlier allocation for that node. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {v : Visit H M Rust} {x : Rust} {n : image.NodeDescriptor}
    {s : MachineState Rows} {p : event.PayloadId} {swift : Bool} {frame : Frame Rows}
    {h : model.TransitionHandler} {reply : image.PacketDescriptor} {value : U32}

/-- Every number available for a reply has no live or archived choice. -/
theorem Network.unused (net : Network r plan) (sync : Synced r.image r.shape x s)
    (hit : scalar.dispatch_target r.d.nodes v.parent = ok (.Ok (n, h)))
    (host : n.kind = .Host) (number : NextNumber x n p) : ∀ k, ¬Held x p k := by
  have seen : descriptor n ∈ r.image.nodes := by
    rw [← net.machine.nodes]
    exact List.mem_map_of_mem (dispatch_target hit).1
  have member : n ∈ r.net.nodes.val := by
    rw [← net.switching.nodes] at seen
    obtain ⟨_, here, eq⟩ := List.mem_map.mp seen
    exact descriptor_injective eq ▸ here
  have stage : r.During x s := during_of_sync sync
  have still : HostArm.Still r.net x := stage.still
  have length : x.image.nodes.val.length = r.image.nodes.length := by
    rw [still.image, ← net.switching.nodes, List.length_map]
  have small : n.id.val < r.image.nodes.length := by
    rw [← net.switching.nodes, List.length_map]
    exact (List.getElem?_eq_some_iff.mp (net.prepared.placing.at' member)).1
  obtain ⟨state, back, count, read, convert, number⟩ := number
  have id := DispatchProof.made number
  rw [Arrival.node_count convert rfl, length] at id
  have low : ¬ Below r.image r.facts.counter s p.val := by
    refine HostArm.new_id seen (by simp [descriptor, host, role]) sync
      (HostArm.state_lent sync.valid.2.2.1.whole read).1 ?_ ?_
    · rw [id, idOf_mod small]; rfl
    · rw [id, idOf_div small]
  rintro _ (held | ⟨rt, has, row, mem, id, _⟩)
  · exact low (stage.noted p.val ⟨p, rfl, by rw [choiceNow_drawn held]; nofun⟩).1
  · refine low (stage.spent p.val ⟨p, rfl, rt, has, ?_⟩).1
    intro empty
    have absent := List.find?_eq_none.mp (Option.map_eq_none_iff.mp empty) row (List.mem_reverse.mpr mem)
    simp [id] at absent

theorem Network.copy (net : Network r plan) (imageAt : x.image = r.net)
    (permit : Permits x n p reply value) : NextNumber x n reply.id ∧ value = 0#u32 := by
  obtain ⟨packet, copy | label⟩ := permit
  · have eq := copy.had
    rw [replyLabel, imageAt, net.on, ite_eq_left rfl] at eq
    exact ⟨copy.number, (Option.some.inj eq).symm⟩
  obtain ⟨flow, mem, tagged⟩ := label.needs_plb imageAt net.checked.present
  exact (tagged (AdaptiveArm.plain net.checked mem)).elim

/-- Includes the case where the data had no rank at this host. -/
theorem Network.answers (net : Network r plan)
    (ops : r.d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false true swift r.TRIM)
    (call : SprayCall swift r.d r.net plan x v n h frame) (host : h = .HostRemoteArrival)
    {packet : image.PacketDescriptor} (stored : x.packet v.parent.payload = ok (.Ok packet))
    (replies : Replies swift x n v.parent packet) :
    Replied r.net plan v.parent.key.time_ns (Permits x n v.parent.payload) n packet 0#u32 x v.shown := by
  subst h
  obtain ⟨_, ran⟩ := call.ran
  rw [ops] at ran
  have echo := reply_zero (x := x) (plan := plan) packet.id (call.table.net ▸ net.checked.present) net.checked.policy
  exact (dispatch_copies (asks := Permits x n v.parent.payload) trivial ((target_kind call.target).2 rfl)
    stored replies echo ran).replied call.table net.woven net.checked.present
    fun _ answers number => ⟨packet, .inl ⟨stored, replies.data, call.table.echo.mp echo, answers, number⟩⟩

end DispatchProof.OnSpec.Adaptive
