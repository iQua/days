import Proof.WfqIdle.Record

namespace WfqIdleProof
open Aeneas.Std Result RustWfq RustWfq.model RustWfq.image
open WfqProof LeanGuard.Days LeanGuard.Days.MechanismEventLog LeanGuard.Days.Semantics

theorem check_requires_step (monitors : Std.HashMap (Nat × Nat) Bool) (replay : WfqLog.Replay)
    (r : WfqLog.Row) (q : WfqLog.QueueReplay)
    (lookup : replay.queues[(r.nodeId, r.queueId)]? = some q)
    (rate : q.rateBps = r.rateBps) (weights : q.weights = r.weights)
    (monitor : q.pfcMonitor = r.pfcMonitor) (clock : r.before = q.state)
    (checked : ∃ final, WfqLog.checkRow monitors replay r = .ok final) :
    ∃ next, WfqLog.step replay.pauses q r = .ok next := by
  obtain ⟨final, checked⟩ := checked
  cases step : WfqLog.step replay.pauses q r with
  | ok next => exact ⟨next, rfl⟩
  | error msg =>
    cases shape : WfqLog.checkShape r <;>
      simp [WfqLog.checkRow, shape, Std.HashMap.getD_eq_getD_getElem?, lookup, rate, weights,
        monitor, clock, step, LeanGuard.Shared.require, Bind.bind, Except.bind, Pure.pure, Except.pure]
        at checked

theorem configured_weight (s : WfqSchedulerState) (p : PacketDescriptor) (cfg : Configured s) :
    0 < weight s p := by
  obtain ⟨k, _, bound, eq⟩ := class_exists s p cfg.nonempty
  simp only [weight, weights, ← eq, read_word s.weights k bound]
  exact cfg.positive _ (List.getElem_mem _)

theorem admission_configured (s out : WfqSchedulerState) (p : PacketDescriptor)
    (time rate : U64) (line : Nat) (cfg : Configured s)
    (ws : out.weights = s.weights) (monotone : s.last_updated_ns.val ≤ time.val)
    (semantics : Wfq.enqueue line rate.val (weights s) (clockState s)
      (classId s p) p.size_bytes.val time.val =
      .ok (clockState out, startTime s p time rate, finishTime s p time rate)) :
    Configured out := by
  obtain ⟨actual, value, _, _, finishes, counts⟩ :=
    reference_enqueue s p time rate line monotone (configured_weight s p cfg)
  rw [semantics] at value
  have eq : clockState out = actual := by simpa using value
  subst actual
  refine ⟨by rw [ws]; exact cfg.nonempty, by rw [ws]; exact cfg.positive, ?_, ?_⟩
  · have same := congrArg List.length finishes
    rw [List.length_set] at same
    change out.finish_times.val.length = _ at same
    rw [same, ws]
    unfold priorTimes
    split
    · simp [weights]
    · exact cfg.finish
  · have same := congrArg List.length counts
    simp only [clockState, List.length_map, List.length_set] at same
    rw [same, ws, cfg.active]

theorem enqueue_shape (s out : WfqSchedulerState) (p : PacketDescriptor)
    (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (q : WfqLog.QueueReplay) (priority : U8) (line : Nat) (start finish : Rat)
    (cfg : Configured s) (valid : Configured out) (ws : out.weights = s.weights)
    (phase : key.phase.val = 0) (link : 0 < rate.val) :
    let r := enqueueRecord key node slot rate out p start finish
    WfqLog.checkShape (enqueueRow r (clockState s) q.pfcMonitor priority line) = .ok () := by
  simp [WfqLog.checkShape, enqueueRow, enqueueRecord, completionRow, observed, eventKey, WfqLog.phase,
    snapshotClock, snapshot, clockState, LeanGuard.Shared.require, phase, link, cfg.finish, cfg.active,
    valid.finish, valid.active, ws, cfg.nonempty, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [ite_eq_left cfg.positive]

end WfqIdleProof
