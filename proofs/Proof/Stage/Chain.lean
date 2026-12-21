import Proof.Stage.Progress

/-! From the timer request at release to the next host update. The event
argument supplies the delivered payload and time. Scheduling that event,
and binding it to its generator and stage, are dispatch obligations. -/
namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.image

variable {host flow now stop width cursor after : U64} {x : stage.Start}
  {packet : PacketDescriptor} {child : ChildEmission} {event : RustTime.event.Event}

/-- A requested timer discharges the expiry guard and fixes the origin.
The caller need not assume that the deadline or the token was computed
correctly, nor that the timer beat the stop. -/
theorem requested_timer {t : stage.Timer}
    (call : t.start host flow now stop width cursor = ok (.Ok x, after))
    (request : x.request = some (packet, child))
    (payload : event.payload = child.payload) (time : event.key.time_ns = child.time_ns) :
    Fires x.next event ∧ event.key.time_ns.val = now.val + (timer t).waitNs ∧
    event.key.time_ns.val ≤ stop.val ∧
    event.payload.val = StageSpec.token host.val width.val cursor.val ∧
    packet = ⟨event.payload, flow, bytes t, false, tag t⟩ ∧ after.val = cursor.val + 1 := by
  obtain ⟨ret, run, rel⟩ := start_refines t host flow now stop width cursor
  rw [call, ok.injEq] at run
  subst ret
  simp only [StageSpec.start] at rel
  split at rel
  · simp [StartRel] at rel
  split at rel
  · simp [StartRel] at rel
  have fires := fires_iff t host flow cursor x after _ event rel
  obtain ⟨y, eq, seq, _, _, _, issued⟩ := rel
  change core.result.Result.Ok x = core.result.Result.Ok y at eq
  cases eq
  rw [request] at issued
  simp only [StageSpec.release] at issued seq fires
  split at issued
  · rename_i live
    simp only [ite_eq_left live, List.cons.injEq, StageSpec.Request.timer.injEq] at issued seq fires
    have due := issued.1.1.2.2.trans (congrArg UScalar.val time.symm)
    have id := issued.1.1.2.1.trans (congrArg UScalar.val payload.symm)
    exact ⟨fires.mpr ⟨trivial, id, due⟩, due.symm, due ▸ live, id.symm,
      by rw [payload]; exact issued.2.2.2, seq⟩
  · simp at issued

/-- The local completion of a compute timer carries the actual release time. -/
theorem compute_chain (s : CollectiveStage) (c : ComputeStage) (kind : s.role = .Compute c)
    (call : (stage.Timer.Compute c.duration_ns).start host flow now stop width cursor =
      ok (.Ok x, after)) (request : x.request = some (packet, child))
    (payload : event.payload = child.payload) (time : event.key.time_ns = child.time_ns) :
    ∃ signal, stage.compute host flow event (some s) x.next = ok (.Ok signal, finished x.next) ∧
      SignalRel signal (StageSpec.expire (.compute c.duration_ns.val) now.val 0 event.payload.val) :=
  let armed := requested_timer call request payload time
  compute_refines x.next host flow event s c kind armed.1 now.val armed.2.1

/-- The notification's local signal and remote request share the release
origin. The same packet goes to the target, where the whole chunk counts. -/
theorem notify_chain (g : FlowGeneratorState) (c : ConstantGenerator) (target : U64)
    (kind : g.kind = .Constant c) (installed : g.next_emission = x.next)
    (call : (stage.Timer.Notify c).start host flow now stop width cursor = ok (.Ok x, after))
    (request : x.request = some (packet, child))
    (payload : event.payload = child.payload) (time : event.key.time_ns = child.time_ns)
    (fits : now.val + (timer (.Notify c)).duration ≤ U64.max) :
    let r := StageSpec.expire (timer (.Notify c)) now.val target.val event.payload.val
    ∃ signal lane msg progress,
      stage.notify host flow event g = ok (.Ok (signal, lane), sent g c) ∧
      SignalRel signal r ∧ stage.delivery event target lane = ok (.Ok msg) ∧
      msg.kind = .RemoteArrival ∧ msg.payload = packet.id ∧
      r.requests = [.delivery msg.target.val msg.payload.val msg.time_ns.val] ∧
      stage.arrival packet.size_bytes = ok progress ∧
      inbound progress = StageSpec.arrival r.bytes := by
  obtain ⟨fire, due, _, _, descriptor, _⟩ := requested_timer call request payload time
  rw [← installed] at fire
  obtain ⟨sig, lane, msg, run, observed, _, _, send, remote, delivery⟩ :=
    notify_request g c host flow target event kind fire now.val due fits
  obtain ⟨p, delivered, _, counted⟩ := arrival_refines c.packet_size_bytes
  subst packet
  refine ⟨sig, lane, msg, p, run, observed, send, remote, ?_, delivery, delivered, counted⟩
  change [StageSpec.Request.delivery target.val event.payload.val _] =
    [.delivery msg.target.val msg.payload.val msg.time_ns.val] at delivery
  simp only [List.cons.injEq, StageSpec.Request.delivery.injEq] at delivery
  change msg.payload = event.payload
  rw [UScalar.eq_equiv]
  exact delivery.1.2.1.symm

/-- The destination uses the full chunk as its frontier increment, even
after a cut with other incoming parents already partially received. -/
theorem arrival_gate (s : CollectiveStage) (successor parent chunk host : U64)
    (waiting : s.dependencies.inbound_bytes_received.val <
      s.dependencies.inbound_predecessor_bytes.val)
    (fits : s.dependencies.inbound_bytes_received.val + chunk.val ≤
      s.dependencies.inbound_predecessor_bytes.val) :
    let d := s.dependencies
    ∃ progress n,
      stage.arrival chunk = ok progress ∧
      stage.receive d successor parent progress host =
        ok (.Ok (some (remoteCause d successor parent 0#u64 chunk chunk)),
          { d with inbound_bytes_received := n }) ∧
      stage_index.releasable (some { s with dependencies :=
        { d with inbound_bytes_received := n } }) =
        ok (StageSpec.member s.activated (required d)
          (StageSpec.advance (current d) (StageSpec.arrival chunk.val))) := by
  intro d
  obtain ⟨progress, arrival, rfl, _⟩ := arrival_refines chunk
  have update := receive_refines d successor parent 0#u64 chunk chunk host waiting.le
  have wait : StageSpec.waiting (required d) (current d) (.delivered chunk.val) = true :=
    decide_eq_true waiting
  have room : (StageSpec.advance (current d) (.delivered chunk.val)).received ≤
      (required d).received := fits
  simp only [wait, ite_true, ite_eq_left room] at update
  obtain ⟨n, run, post⟩ := update
  refine ⟨_, n, arrival, run, ?_⟩
  rw [releasable_refines, StageSpec.arrival, ← post]
  rfl

/-- A local completion changes just the local count. In particular, it
cannot release a stage still waiting on an inbound frontier. -/
theorem completion_gate (s : CollectiveStage) (successor parent : U64)
    (signal : CompletionSignal)
    (waiting : s.dependencies.local_completed.val < (count s.dependencies.local).val) :
    let d := s.dependencies
    ∃ n, stage.complete d successor parent signal =
        ok (some (localCause d successor parent signal), { d with local_completed := n }) ∧
      stage_index.releasable (some { s with dependencies := { d with local_completed := n } }) =
        ok (StageSpec.member s.activated (required d)
          (StageSpec.advance (current d) .completed)) := by
  intro d
  have update := complete_refines d successor parent signal waiting.le
  have wait : StageSpec.waiting (required d) (current d) .completed = true :=
    decide_eq_true waiting
  rw [ite_eq_left wait] at update
  obtain ⟨n, run, post⟩ := update
  refine ⟨n, run, ?_⟩
  rw [releasable_refines, ← post]
  rfl

end StageProof
