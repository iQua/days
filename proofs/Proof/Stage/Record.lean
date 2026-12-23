import Proof.Stage.Progress
import Proof.Nvlink.Fold

/-! Full observations, including the notification duration computed by the
compiler. No word addition is justified by the observation mode itself. -/
namespace StageProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.scalar
open RustTime.mechanism_trace

def columns (r : CollectiveProgressRecord) : StageSpec.Columns :=
  let kind := match r.stage_kind with
    | .Tcp => LeanGuard.Days.Collective.StageKind.tcp
    | .Roce => .roce
    | .Compute => .compute
    | .Notify => .notify
  ⟨kind, r.packet_size_bytes.val, r.interval_ns.val, r.duration_ns.val⟩

def Identity (role : StageRole) (r : CollectiveProgressRecord) : Prop :=
  let observed := (r.collective_id, r.group_size, r.rank, r.algorithm, r.phase, r.step,
    r.declared_total_bytes, r.chunk_offset_bytes, r.chunk_bytes)
  match role with
  | .Compute c => observed = (c.compute_id, c.group_size, c.rank, none, none,
      0#u32, 0#u64, 0#u64, 0#u64)
  | .Collective i => observed = (i.collective_id, i.group_size, i.rank, some i.algorithm,
      some i.phase, i.step, i.declared_total_bytes, i.chunk_offset_bytes, i.chunk_bytes)

/-- The key and ordinal, complete cause, both snapshots of the two counters,
and the sender state. The cause holds the earlier values across activation. -/
def Observed (ctx : CollectiveProgressContext) (cause : PendingCollectiveProgress)
    (g : FlowGeneratorState) (d : StageDependencies) (r : CollectiveProgressRecord) : Prop :=
  (r.key, r.ordinal, r.node, r.stop_time_ns, r.activated, r.flow) =
    (ctx.key, ctx.ordinal, ctx.node, ctx.stop_time_ns, ctx.activated, g.flow) ∧
  (r.cause, r.cause_flow, r.arrival_bytes, r.segment_sequence, r.segment_bytes, r.ack_number,
    r.cause_origin_ns, r.cause_delay_ns) =
    (cause.cause, cause.cause_flow, cause.arrival_bytes, cause.segment_sequence,
      cause.segment_bytes, cause.completion.ack_number, cause.completion.origin_ns,
      cause.completion.delay_ns) ∧
  (r.before_local_complete, r.before_local_completed, r.before_inbound_complete,
    r.before_inbound_bytes) = (decide (cause.before_local_completed = count d.local),
      cause.before_local_completed, cause.before_inbound_complete, cause.before_inbound_bytes) ∧
  (r.after_local_complete, r.after_local_completed, r.after_inbound_complete,
    r.after_inbound_bytes, r.inbound_predecessor_bytes) =
    (decide (d.local_completed = count d.local), d.local_completed,
      decide (d.inbound_bytes_received = d.inbound_predecessor_bytes),
      d.inbound_bytes_received, d.inbound_predecessor_bytes) ∧
  (r.after_packets_emitted, r.after_bytes_emitted, r.after_status, r.after_next_time_ns) =
    (g.packets_emitted, g.bytes_emitted, g.next_emission.status, g.next_emission.departure_time_ns)

def Recorded (ctx : CollectiveProgressContext) (cause : PendingCollectiveProgress)
    (g : FlowGeneratorState) (s : CollectiveStage) (expected : StageSpec.Columns) : Prop :=
  ∃ r, collective_progress_record ctx cause g s = ok (some r) ∧
    Observed ctx cause g s.dependencies r ∧ Identity s.role r ∧ columns r = expected

variable (ctx : CollectiveProgressContext) (cause : PendingCollectiveProgress)
  (g : FlowGeneratorState) (s : CollectiveStage)

theorem compute_record (gen : ConstantGenerator) (c : ComputeStage)
    (kind : g.kind = .Constant gen) (role : s.role = .Compute c) :
    Recorded ctx cause g s (StageSpec.columns 0 0 (.timer (.compute c.duration_ns.val))) := by
  unfold Recorded
  simp only [collective_progress_record, kind, role, count_refines,
    StageDependencies.local_complete, StageDependencies.inbound_complete, bind_ok]
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem tcp_record (tcp : TcpGenerator) (i : CollectiveStageIdentity)
    (kind : g.kind = .Tcp tcp) (role : s.role = .Collective i) :
    Recorded ctx cause g s (StageSpec.columns tcp.mss_bytes.val 0 .tcp) := by
  unfold Recorded
  simp only [collective_progress_record, kind, role, count_refines,
    StageDependencies.local_complete, StageDependencies.inbound_complete, bind_ok]
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem roce_record (qp : RoceGenerator) (i : CollectiveStageIdentity)
    (kind : g.kind = .Roce qp) (role : s.role = .Collective i) :
    Recorded ctx cause g s
      (StageSpec.columns qp.pacer.mtu_bytes.val qp.pacer.pacing_interval_ns.val .roce) := by
  unfold Recorded
  simp only [collective_progress_record, kind, role, count_refines,
    StageDependencies.local_complete, StageDependencies.inbound_complete, bind_ok]
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- An HPCC stage gives the record of a RoCE stage, with the MTU and the pacing interval of its own pacer. -/
theorem hpcc_record (qp : hpcc.HpccGenerator) (i : CollectiveStageIdentity)
    (kind : g.kind = .Hpcc qp) (role : s.role = .Collective i) :
    Recorded ctx cause g s
      (StageSpec.columns qp.pacer.mtu_bytes.val qp.pacer.pacing_interval_ns.val .roce) := by
  unfold Recorded
  simp only [collective_progress_record, kind, role, count_refines,
    StageDependencies.local_complete, StageDependencies.inbound_complete, bind_ok]
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem notify_record (c : ConstantGenerator) (i : CollectiveStageIdentity)
    (kind : g.kind = .Constant c) (role : s.role = .Collective i)
    (fit : c.interval_ns.val + c.first_departure_ns.val ≤ U64.max) :
    Recorded ctx cause g s (StageSpec.columns 0 0 (.timer (timer (.Notify c)))) := by
  obtain ⟨duration, sum, hv⟩ := success (U64.add_spec fit)
  unfold Recorded
  simp only [collective_progress_record, kind, role, count_refines,
    StageDependencies.local_complete, StageDependencies.inbound_complete, bind_ok, sum]
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  simp only [columns, StageSpec.columns, timer, hv]

/-- The compiler's timer result supplies the missing range fact even before
admission. The final record is the original delay for every root and gated
notification, independent of its activation or pending progress. -/
theorem compiled_notify_record (c : ConstantGenerator) (i : CollectiveStageIdentity)
    (kind : g.kind = .Constant c) (role : s.role = .Collective i)
    (duration offset stop : U64) (root : Bool) (initial : RustRail.scenario.compile.notify.Start)
    (lane : c.first_departure_ns.val < duration.val)
    (run : RustRail.scenario.compile.notify.timer duration c.first_departure_ns offset root stop =
      ok (some (c.interval_ns, initial))) :
    Recorded ctx cause g s ⟨.notify, c.packet_size_bytes.val, c.interval_ns.val, duration.val⟩ := by
  obtain ⟨o, call, _, lead⟩ :=
    NvlinkProof.timer_refines duration c.first_departure_ns offset root stop lane
  have same := call.symm.trans run
  rw [ok.injEq] at same
  have h := (lead (c.interval_ns, initial) same).1
  change c.interval_ns.val = duration.val - c.first_departure_ns.val at h
  have total : c.interval_ns.val + c.first_departure_ns.val = duration.val := by omega
  have record := notify_record ctx cause g s c i kind role (total.le.trans (bounded duration))
  simpa only [StageSpec.columns, timer, total] using record

end StageProof
