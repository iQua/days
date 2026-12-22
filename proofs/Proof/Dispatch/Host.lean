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

/-- A phase-one completion may emit one phase-two wake, for any payload. -/
theorem woken (a : event.Event) (token seq : U64) (before : Children) (reserve : Bool)
    (phase : a.key.phase.val = 1) (room : reserve = true → seq.val < U64.max)
    (space : before.val.length < Usize.max) :
    ∃ last out, Batch a seq before
      (if reserve then [wake { a with payload := token } seq] else []) last out := by
  cases reserve with
  | false => exact ⟨seq, before, .nil ..⟩
  | true =>
    have later : key a.key < key (wake { a with payload := token } seq).event.key := by
      refine Or.inr ⟨rfl, Or.inl ?_⟩
      change a.key.phase.val < 2
      omega
    obtain ⟨last, out, wrote⟩ := (can_write a (wake { a with payload := token } seq).event seq before).mpr
      ⟨room rfl, space, rfl, rfl, rfl, later⟩
    exact ⟨last, out, .cons wrote (.nil ..)⟩

/-- A phase-one completion issuing a phase-two wake preserves the
    completed payload. Selection belongs to the later ready handler. -/
theorem issue (a : event.Event) (seq : U64) (before : Children) (reserve : Bool)
    (phase : a.key.phase.val = 1) (room : reserve = true → seq.val < U64.max)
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
      ⟨room rfl, space, rfl, rfl, rfl, later⟩
    have send := PfcControl.Switch.emit_eq a (wake a seq).event seq before
    rw [wrote.1] at send
    refine ⟨last, out, ?_, .cons wrote (.nil ..)⟩
    dsimp only [wake] at send
    simp [pfc.host.Completion.issue, core.result.Result.Insts.CoreOpsTry.branch, send]

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {values : Q → List event.PayloadId}
         (ctrl : pfc.reception.Controllers C) (read : PacketRead P) (classes : PfcControl.Switch.KindRead F)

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
      pfc.host.complete ops ctrl read classes a q (some a.payload) pending departed none packets image =
        ok (.Ok reserve, none, ready, count) ∧
      ready = next.ready ∧ count.val = next.departed ∧
      pfc.host.Completion.issue reserve a (.Ok ()) seq before = ok (.Ok (), last, out) ∧
      Batch a seq before (if reserve then [wake a seq] else []) last out := by
  obtain ⟨status, busy, ready, count, call, step⟩ :=
    QueueRole.complete_plain (ctrl := ctrl) (read := read) (classes := classes)
      q a (some a.payload) pending departed packets image head
  obtain ⟨next, reserve, agrees, rfl, rfl, readyEq, countEq⟩ :=
    QueueRole.completed_agrees (drops := 0#u64) same fits step
  obtain ⟨last, out, issueCall, batch⟩ := issue a seq before reserve phase (fun _ => room) space
  exact ⟨by rw [kind]; rfl, next, reserve, ready, count, last, out, agrees, call, readyEq,
    countEq, issueCall, batch⟩

end DispatchProof.Host

namespace DispatchProof

open DaysExecutor EventProof ServiceProof TimeProof
open Aeneas.Std (U64)
open Aeneas.Std.Result

/-- A checked M3 pair runs through the actual host/switch suffix, with
    precisely its intermediate buffer and its final sequence cursor. -/
theorem service_suffix {s : Service} {before out : Children} {d a next last : U64}
    (sent : Sent s before d a next last out) :
    RustTime.scalar.pfc.egress.Suffix.emit (.Service s.payload d a (.Ok s.target))
      s.parent s.seq before = ok (.Ok (), last, out) := by
  cases sent.2.2 with
  | @cons _ cursor _ _ buf _ _ _ first tail =>
    cases tail with
    | cons second finish =>
      cases finish
      have done := PfcControl.Switch.emit_eq s.parent (s.done d).event s.seq before
      have arrival := PfcControl.Switch.emit_eq s.parent (s.arrival a next).event cursor buf
      rw [first.1] at done
      rw [second.1] at arrival
      dsimp only [Service.done] at done
      dsimp only [Service.arrival] at arrival
      simp [RustTime.scalar.pfc.egress.Suffix.emit, done, arrival,
        Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]

/-- The time certificate omits local CE. The executor view exposes the
    same snapshot on both the completion and the delivery. The raw event
    vector in Rust has no mark field. -/
def servicePair (s : Service) (d a next : U64) : List Recorded :=
  [{ s.done d with marked := s.marked }, s.arrival a next]

theorem pair_batch {s : Service} {before out : Children} {d a next last : U64}
    (sent : Sent s before d a next last out) :
    Batch s.parent s.seq before (servicePair s d a next) last out := by
  cases sent.2.2 with
  | cons first tail => exact .cons first tail

theorem service_marks {S : StateFamily} {k : NodeKind} (input : RoleState S k)
    (s : Service) (d a next : U64)
    (snapshot : input.marked.contains s.payload.val = s.marked) :
    ∀ e ∈ (servicePair s d a next).map Recorded.wire, e.ecnMarked = emittedMark input e := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact snapshot.symm
  · obtain rfl := List.mem_singleton.mp mem
    exact snapshot.symm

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
    (children : result.children = (frame.toList ++ servicePair s d a next).map Recorded.wire)
    (control : ∀ r ∈ frame, r.wire.target ≠ node.id →
      ∃ k ∈ image.channels, ChannelCarries image node.id r.wire k ∧
        ChannelAdvance image (wire s.parent mark) r.wire k) :
    RustTime.scalar.pfc.egress.Suffix.emit (.Service s.payload d a (.Ok s.target))
      s.parent s.seq before = ok (.Ok (), last, out) ∧
    Batch s.parent cursor init (frame.toList ++ servicePair s d a next) last out ∧
    d.val = s.start.val + serializationTimeNs s.bytes.val s.link.rate_bps.val ∧
    a.val = d.val + s.link.propagation_ns.val ∧
    RemoteChildrenCertified image node (wire s.parent mark) result := by
  refine ⟨service_suffix sent, batch_append prior (pair_batch sent), (sent_result sent).1,
    (sent_result sent).2.1, ?_⟩
  -- The only difference from M3 is local, so its remote proof still applies.
  let raw := { result with children := (frame.toList ++ s.pair d a next).map Recorded.wire }
  have routed := remote_children sent create image mark declared source bytes lane present size
    node owner raw frame rfl control
  intro e mem other
  apply routed e _ other
  rw [children, List.map_append] at mem
  change e ∈ (frame.toList ++ s.pair d a next).map Recorded.wire
  rw [List.map_append]
  rcases List.mem_append.mp mem with hit | here
  · exact List.mem_append.mpr (.inl hit)
  rcases List.mem_cons.mp here with rfl | arrival
  · exact (other owner.symm).elim
  · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ arrival))

end DispatchProof
