import Proof.Stage.Progress
import Proof.Roce.Arrival
import Proof.Roce.Admission
import Proof.Roce.Join
import Proof.Tcp.Holding

/-! The interfaces to H3 and H4c. The transport supplies the cause. S1
updates the waiting gate or hands one released generator to the transport. -/
namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.image

/-- A packet at the wrong PSN still produces a row while the gate waits.
There the increment from H3 is zero. -/
theorem roce_progress (d : StageDependencies) (flow host : U64)
    {s t : RoceReceiverState} {p : PacketDescriptor} {h : RoceDataHeader}
    {now : U64} {a : qp.Arrival} (arrived : RoceProof.Arrived s p h now a t)
    (waiting : d.inbound_bytes_received.val < d.inbound_predecessor_bytes.val)
    (fits : d.inbound_bytes_received.val +
      RoceProof.progress (RoceProof.receiverState s) (RoceProof.incoming p h) ≤
      d.inbound_predecessor_bytes.val) :
    ∃ n, stage.receive d flow p.flow (.Segment h.psn p.size_bytes a.advance) host =
        ok (.Ok (some (remoteCause d flow p.flow h.psn p.size_bytes a.advance)),
          { d with inbound_bytes_received := n }) ∧
      n.val = d.inbound_bytes_received.val +
        RoceProof.progress (RoceProof.receiverState s) (RoceProof.incoming p h) := by
  have update := receive_refines d flow p.flow h.psn p.size_bytes a.advance host waiting.le
  have wait : StageSpec.waiting (required d) (current d) (.delivered a.advance.val) = true :=
    decide_eq_true waiting
  have room : (StageSpec.advance (current d) (.delivered a.advance.val)).received ≤
      (required d).received := by
    change d.inbound_bytes_received.val + a.advance.val ≤ d.inbound_predecessor_bytes.val
    rw [arrived.delta]; exact fits
  simp only [wait, ite_true, ite_eq_left room] at update
  obtain ⟨n, run, value⟩ := update
  exact ⟨n, run, by rw [← arrived.delta]; exact congrArg StageSpec.Counts.received value⟩

/-- **The reply that completes a transfer** names its last byte, and the gate counts one completion for it. Each parent does this
at most once, because the number of acknowledged bytes only grows. -/
theorem roce_completion {node : event.NodeId} {e : event.Event} {rows : Bool} {timers : qp.Timers}
    {row : Option dcqcn.DcqcnTransitionRecord} {k : dcqcn.DcqcnAdvance} (d : StageDependencies) (flow parent : U64)
    (signal : CompletionSignal) {g g' : FlowGeneratorState} {r r' : RoceGenerator} {h : RoceAckHeader} {nack : Bool} {stop : U64}
    (step : RoceProof.Replies node e parent h nack rows stop g r timers row g' r' k)
    (upper : h.acknowledgment.val ≤ r.pacer.total_bytes.val)
    (crossing : r.snd_una < r'.pacer.total_bytes ∧ r'.snd_una ≥ r'.pacer.total_bytes)
    (waiting : d.local_completed.val < (count d.local).val) :
    h.acknowledgment.val = r.pacer.total_bytes.val ∧
      ∃ n, stage.complete d flow parent signal =
        ok (some (localCause d flow parent signal), { d with local_completed := n }) ∧
        n.val = d.local_completed.val + 1 := by
  have update := complete_refines d flow parent signal waiting.le
  have wait : StageSpec.waiting (required d) (current d) .completed = true :=
    decide_eq_true waiting
  rw [ite_eq_left wait] at update
  obtain ⟨n, run, value⟩ := update
  refine ⟨?_, n, run, congrArg StageSpec.Counts.finished value⟩
  have una := congrArg LeanGuard.Days.Roce.SenderState.sndUna step.state
  rw [RoceProof.reply_una] at una
  have una : r'.snd_una.val = max r.snd_una.val h.acknowledgment.val := una
  have total : r'.pacer.total_bytes.val = r.pacer.total_bytes.val :=
    congrArg LeanGuard.Days.Roce.SenderConfig.totalBytes step.moved.same_config
  obtain ⟨before, after⟩ := crossing
  have before : r.snd_una.val < r'.pacer.total_bytes.val := before
  have after : r'.pacer.total_bytes.val ≤ r'.snd_una.val := after
  omega

open RoceProof LeanGuard.Days.Roce in
/-- **The release of a stage starts its sender.** The validator has accepted the sender while its stage waited (`entry`). It has sent
nothing, and its first tick is at the release. From then on it stands like every other sender. -/
theorem roce_release (s : CollectiveStage) {g g' : FlowGeneratorState} {r : RoceGenerator} {i : Inventory RoceReceiverState}
    {host now : U64} {pairs pairs' : Option roce_selective.HostSelectiveRoceState} {child : Option ChildEmission} (entry : Admitted g r i) (ready : Ready r) (gated : i.gated = true)
    (gate : stage_index.releasable (some s) = ok true) (kind : g.kind = .Roce r)
    (run : stage.start_roce g pairs host now = ok (child, g', pairs')) :
    s.activated = false ∧ StageSpec.ready (required s.dependencies) (current s.dependencies) ∧
    stage.opening g.kind (some s) = ok (some .Roce) ∧
    child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ ∧
    ∃ r', g'.kind = .Roce r' ∧ Stands g' r' ∧ senderState g' r' = initialSender now.val ∧
      senderConfig r' = senderConfig r ∧ rate r' = rate r := by
  rw [releasable_refines, ok.injEq] at gate
  simp only [Option.any_some, StageSpec.member, Bool.and_eq_true, Bool.not_eq_true'] at gate
  obtain ⟨r', shape, stands, view, config, same, sent⟩ := release_refines kind entry.state ready (entry.fresh gated) run
  exact ⟨gate.1, gate.2, by rw [kind]; rfl, sent, r', shape, stands, view, config, same⟩

open TcpProof TcpProof.Host in
/-- The blocked TCP branch consumes the existing H4c reservation. The
installation count and initial window come from H4c's start move. -/
theorem tcp_release (s : CollectiveStage) (g : FlowGeneratorState) (tcp : TcpGenerator)
    (now : Nat) (gate : stage_index.releasable (some s) = ok true)
    (blocked : g.next_emission.status = .Blocked) (kind : g.kind = .Tcp tcp)
    (held : Holding g tcp true) (valid : Valid tcp) (timed : Timed tcp) :
    s.activated = false ∧ StageSpec.ready (required s.dependencies) (current s.dependencies) ∧
    stage.opening g.kind (some s) = ok (some .Tcp) ∧
    Holding g tcp false ∧ tcp.next_sequence = 0#u64 ∧ reservedSize tcp g.next_emission = none ∧
    Runtime.Move now .start (Runtime.point tcp true) (Runtime.finish now tcp true false)
      (chosen true tcp).length (Runtime.wants tcp true false).toNat := by
  rw [releasable_refines, ok.injEq] at gate
  simp only [Option.any_some, StageSpec.member, Bool.and_eq_true, Bool.not_eq_true'] at gate
  have off : Admit.scheduled g.next_emission.status = false := by rw [blocked]; rfl
  obtain ⟨zero, slot, move⟩ := held.start valid timed off now
  exact ⟨gate.1, gate.2, by rw [kind]; rfl, (held.release off).1, zero, slot, move⟩

end StageProof
