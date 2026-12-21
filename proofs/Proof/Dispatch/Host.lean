import Proof.Dispatch.State
import Proof.Queue.Role
import Proof.Time.Certificate

/-! # Host FIFO dispatch and the service emission suffix

This covers successful, unpaused host ports without credit, the branch
at host_tx_complete that calls pfc.host.complete with no control state.
Departure recording and transmission release intervene between reservation
and issue. The second half treats the actual selected service pair, with
a supplied descriptor and routing lookup and optional control prefix.
-/

namespace DispatchProof.Host

open Aeneas Aeneas.Std Result RustTime RustTime.scalar EventProof
open PfcControl.Reception

def wake (a : event.Event) (seq : U64) : Recorded :=
  ⟨⟨⟨a.key.time_ns, 2#u16, a.target, seq⟩, a.target, .TxReady, a.payload⟩, none, false⟩

/-- A phase-one completion issuing a phase-two wake preserves the
    completed payload. Selection belongs to the later ready handler. -/
theorem issue (a : event.Event) (seq : U64) (before : Children) (reserve : Bool)
    (phase : a.key.phase.val = 1) (room : seq.val < U64.max)
    (space : before.val.length < Usize.max) :
    ∃ last out, pfc.host.Completion.issue reserve a (.Ok ()) seq before = ok (.Ok (), last, out) ∧
      Batch a seq before (if reserve then [wake a seq] else []) last out := by
  cases reserve with
  | false => exact ⟨seq, before, by simp [pfc.host.Completion.issue,
      core.result.Result.Insts.CoreOpsTry.branch], .nil ..⟩
  | true =>
    have later : key a.key < key (wake a seq).event.key := by
      refine Or.inr ⟨rfl, Or.inl ?_⟩
      change a.key.phase.val < 2
      omega
    obtain ⟨last, out, wrote⟩ := (can_write a (wake a seq).event seq before).mpr
      ⟨room, space, rfl, rfl, rfl, later⟩
    have send := PfcControl.Switch.emit_eq a (wake a seq).event seq before
    rw [wrote.1] at send
    refine ⟨last, out, ?_, .cons wrote (.nil ..)⟩
    dsimp only [wake] at send
    simp [pfc.host.Completion.issue, core.result.Result.Insts.CoreOpsTry.branch, send]

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {values : Q → List event.PayloadId}
         (ctrl : pfc.reception.Controllers C) (read : PacketRead P) (flows : FlowRead F)

/-- Connect the concrete selection, queue state, departure count and the
    exact child vector to QueueSpec and M3 on the successful branch. -/
theorem complete (q : Q) (a : event.Event) (pending : Bool) (departed seq : U64)
    (before : Children) (packets : P) (image : F) (xs : List QueueSpec.Packet)
    (head : ops.head q = ok (values q).head?)
    (same : (values q).map UScalar.val = xs.map QueueSpec.Packet.payload)
    (kind : a.kind = .TxComplete) (phase : a.key.phase.val = 1)
    (fits : departed.val + 1 ≤ U64.max)
    (room : seq.val < U64.max) (space : before.val.length < Usize.max) :
    let port : QueueSpec.Port :=
      ⟨xs, some ⟨a.payload.val, 0, false, false⟩, pending, 0, departed.val⟩
    model.resolve_transition .Host a.kind = ok (some .HostTxComplete) ∧
    ∃ next reserve ready count last out,
      port.complete (fun _ => true) a.payload.val = some (next, reserve) ∧
      pfc.host.complete ops ctrl read flows a q (some a.payload) pending departed none packets image =
        ok (.Ok reserve, none, ready, count) ∧
      ready = next.ready ∧ count.val = next.departed ∧
      pfc.host.Completion.issue reserve a (.Ok ()) seq before = ok (.Ok (), last, out) ∧
      Batch a seq before (if reserve then [wake a seq] else []) last out := by
  obtain ⟨status, busy, ready, count, call, step⟩ :=
    QueueRole.complete_plain (ctrl := ctrl) (read := read) (flows := flows)
      q a (some a.payload) pending departed packets image head
  obtain ⟨next, reserve, agrees, rfl, rfl, readyEq, countEq⟩ :=
    QueueRole.completed_agrees (drops := 0#u64) same fits step
  obtain ⟨last, out, issueCall, batch⟩ := issue a seq before reserve phase room space
  exact ⟨by rw [kind]; rfl, next, reserve, ready, count, last, out, agrees, call, readyEq,
    countEq, issueCall, batch⟩

end DispatchProof.Host

namespace DispatchProof

open DaysExecutor EventProof ServiceProof TimeProof
open Aeneas.Std (U64)
open Aeneas.Std.Result

/-- A selected host or switch service, including a possible prior
    control emission, supplies both ordered outputs and the channel
    obligation for the complete list. -/
theorem service_batch {S : StateFamily} {s : Service} {before init out : Children}
    {d a next last cursor minimum : U64} {channel : RustTime.image.RemoteChannel}
    (sent : Sent s before d a next last out) (frame : Option Recorded)
    (prior : Batch s.parent cursor init frame.toList s.seq before)
    (create : RustTime.image.RemoteChannel.for_packet_link_to s.link s.target minimum =
      ok (.Ok channel))
    (image : SimulationImage S) (mark : Bool) (declared : link s.link ∈ image.links)
    (source : s.link.source = s.parent.target) (bytes : image.payloadBytes s.payload.val = s.bytes.val)
    (lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service)
    (present : serviceChannel channel ∈ image.channels) (size : minimum.val ≤ s.bytes.val)
    (node : NodeDescriptor) (owner : node.id = s.parent.target.val)
    (result : TransitionResult S node.kind)
    (children : result.children = (frame.toList ++ s.pair d a next).map Recorded.wire)
    (control : ∀ r ∈ frame, r.wire.target ≠ node.id →
      ∃ k ∈ image.channels, ChannelCarries image node.id r.wire k ∧
        ChannelAdvance image (wire s.parent mark) r.wire k) :
    Batch s.parent cursor init (frame.toList ++ s.pair d a next) last out ∧
    d.val = s.start.val + serializationTimeNs s.bytes.val s.link.rate_bps.val ∧
    a.val = d.val + s.link.propagation_ns.val ∧
    RemoteChildrenCertified image node (wire s.parent mark) result :=
  ⟨batch_append prior sent.2.2, (sent_result sent).1, (sent_result sent).2.1,
    remote_children sent create image mark declared source bytes lane present size node owner
      result frame children control⟩

end DispatchProof
