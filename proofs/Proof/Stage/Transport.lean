import Proof.Stage.Progress
import Proof.Roce.Arrival
import Proof.Roce.HostFeedback
import Proof.Roce.Released
import Proof.Roce.Status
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

/-- On the final frontier crossing the S1 local gate counts exactly one
completion. Every predecessor can cross at most once on a monotone frontier. -/
theorem roce_completion (d : StageDependencies) (flow parent : U64) (signal : CompletionSignal)
    {g j : FlowGeneratorState} {r a : RoceGenerator} {h : RoceAckHeader}
    {nack : Bool} {now stop : U64} {ctrl : dcqcn.DcqcnController} {t : Option U64}
    (step : RoceProof.Reacted g r h nack now stop ctrl j a t)
    (upper : h.acknowledgment.val ≤ r.pacer.total_bytes.val)
    (crossing : r.snd_una < a.pacer.total_bytes ∧ a.snd_una ≥ a.pacer.total_bytes)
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
  exact ⟨((RoceProof.stage_crossing step upper).mp crossing).2, n, run,
    congrArg StageSpec.Counts.finished value⟩

open RoceProof PfcControl.Grid LeanGuard.Days.Roce in
/-- The release writes the new anchor, armed flag, tick and token. At that
boundary H3's unused reservation becomes a clock on the release grid, even
if the initial credit is too low to mark the sender scheduled. -/
theorem roce_release (s : CollectiveStage) (g : FlowGeneratorState) (r : RoceGenerator)
    (i : Inventory) (first now : U64) (entry : Admitted g r i)
    (gated : i.gated = true) (start : i.first = some first) (time : first.val ≤ now.val)
    (gate : stage_index.releasable (some s) = ok true) (kind : g.kind = .Roce r)
    (valid : validSenderConfig (senderConfig r)) :
    let a := { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true }
    let j := { g with
      kind := .Roce a
      next_emission := ⟨machineArmed a, now, a.pacing_timer_payload⟩ }
    s.activated = false ∧ StageSpec.ready (required s.dependencies) (current s.dependencies) ∧
    stage.opening g.kind (some s) = ok (some .Roce) ∧
    initialState g r = unused ∧
    opportunityCount g r i.gated i.stop i.first =
      RoceSpec.slots first.val i.stop.val (senderConfig r).pacingIntervalNs ∧
    roce.armed_status a = ok j.next_emission.status ∧
    PfcControl.Grid.status j.next_emission.status =
      armedStatus (senderConfig r) a.controller.current_rate_bps.val (senderState j a) ∧
    initialState j a = released now.val ∧
    Band (senderConfig r) (initialState j a) first.val first.val first.val first.val := by
  intro a j
  rw [releasable_refines, ok.injEq] at gate
  simp only [Option.any_some, StageSpec.member, Bool.and_eq_true, Bool.not_eq_true'] at gate
  obtain ⟨clock, slots⟩ := entry.gated_clock gated start
  obtain ⟨_, high, _, cursor, una, _, _, _, clear, _⟩ := entry.pristine gated
  have releasedAt : initialState j a = released now.val := by
    simp [initialState, clocksOf, pendingTick, windowFloor, released, senderState,
      pacerFor, a, j, clear, cursor, una, high]
  refine ⟨gate.1, gate.2, by rw [kind]; rfl, clock, slots, armed_status_all a,
    (armed_agrees_iff j a).mpr (armedDomain_valid a valid), releasedAt, ?_⟩
  rw [releasedAt]
  exact release_band _ _ _ time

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
