import Proof.Wfq.Enqueue

/-! Full records carry the clock after each transition. The recorded start
is reconstructed from the exact tag, never from the service order. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace LeanGuard.Days.Semantics alloc.vec

variable {A T : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}
  {s : State T} {t : T} {p : PacketDescriptor}

private theorem clone (xs : Vec U64) : CloneVec.clone core.clone.CloneU64 xs = ok xs := by
  obtain ⟨ys, eq, rfl'⟩ := Protocols.success (Slice.clone_spec (s := xs.slice)
    (clone := core.clone.CloneU64.clone) (fun _ _ => rfl))
  rw [← rfl'] at eq
  rw [CloneVec.clone, eq]
  exact bind_ok xs.slice (fun s => ok (⟨s⟩ : Vec U64))

def replay (v : WfqReplayState Q) : Wfq.State :=
  ⟨rat v.virtual_time, v.last_updated_ns.val, v.finish_times.val.map rat,
    v.active_packets.val.map UScalar.val⟩

theorem snapshot_refines (ex : Exact a) (table : wfq.Tags T Q) (s : State T) :
    ∃ v, wfq.snapshot a table s = ok v ∧ replay v = clock s := by
  obtain ⟨fs, copy, same⟩ := ex.copy_slice s.finish_times.deref
  rw [deref_val] at same
  simp only [wfq.snapshot, ex.copy, copy, clone, bind_ok, ok.injEq, exists_eq_left',
    replay, clock, same]

def scheduled (p : SchedulerPacket) : Packet := ⟨p.payload.val, p.flow.val, p.size_bytes.val⟩

def listed (r : WfqQueuedPacket Q) : WfqSpec.Listed :=
  ⟨scheduled r.packet, r.pfc_priority.val, rat r.finish⟩

theorem tag_refines (ex : Exact a) (map : Table table get) (id : PayloadId)
    (node : NodeId) (bound : Bound get t id.val) :
    ∃ f, wfq.tag a table t id node = ok (.Ok f) ∧ Good f ∧ tags get t id.val = some (rat f) := by
  obtain ⟨f, lookup, good⟩ := bound
  refine ⟨f, ?_, good, by simp [tags, lookup]⟩
  simp [wfq.tag, map.read, lookup, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, ex.copy]

theorem listed_refines (ex : Exact a) (map : Table table get) (p : PacketDescriptor)
    (priority : U8) (node : NodeId) (bound : Bound get t p.id.val) :
    ∃ r, wfq.listed a table t p priority node = ok (.Ok r) ∧
      listed r = ⟨packet p, priority.val, (tags get t p.id.val).getD 0⟩ := by
  obtain ⟨f, run, _, tag⟩ := tag_refines ex map p.id node bound
  simp only [wfq.listed, scheduler_packet, bind_ok, run, core.result.Result.Insts.CoreOpsTry.branch,
    ok.injEq, core.result.Result.Ok.injEq, exists_eq_left', tag, Option.getD_some]
  rfl

/-- The common header and after-state. Only the action determines which
optional fields, lists and PFC priority must occur on the wire. -/
def header (r : WfqTransitionRecord Q) (action : WfqSpec.Action) : WfqSpec.Observation :=
  ⟨r.key.time_ns.val, r.key.phase.val, r.key.origin_node.val, r.key.origin_seq.val,
    r.node.val, r.queue_id.val, r.rate_bps.val, r.weights.val.map UScalar.val,
    scheduled r.packet, action, replay r.after⟩

def observation (key : EventKey) (node : NodeId) (slot : Usize) (rate : U64)
    (s : State T) (p : PacketDescriptor) (action : WfqSpec.Action) : WfqSpec.Observation :=
  ⟨key.time_ns.val, key.phase.val, key.origin_node.val, key.origin_seq.val,
    node.val, slot.val, rate.val, weights s, packet p, action, clock s⟩

def Recorded (r : WfqTransitionRecord Q) (o : WfqSpec.Observation) : Prop :=
  header r o.action = o ∧
  match o.action with
  | .enqueue priority start finish =>
    r.kind = .Enqueue ∧ r.pfc_priority.val = priority ∧
    r.virtual_start.map rat = some start ∧ r.finish.map rat = some finish ∧
    r.queued_packets.val = [] ∧ r.paused_priorities.val = []
  | .select finish packets paused =>
    r.kind = .Select ∧ r.pfc_priority.val = 0 ∧ r.virtual_start = none ∧
    r.finish.map rat = some finish ∧ r.queued_packets.val.map listed = packets ∧
    r.paused_priorities.val.map UScalar.val = paused
  | .complete =>
    r.kind = .Complete ∧ r.pfc_priority.val = 0 ∧ r.virtual_start = none ∧
    r.finish = none ∧ r.queued_packets.val = [] ∧ r.paused_priorities.val = []

/-- The lower bound required for unsigned subtraction follows from the
actual insertion, including the first arrival after an idle period. -/
theorem record_enqueue_refines (ex : Exact a) (map : Table table get) (valid : Valid s)
    {prior : State T} {start finish : Rat} (inserted : Tagged get prior s p start finish)
    (key : EventKey) (node : NodeId) (q : Usize) (rate : U64) (priority : U8) :
    ∃ r, wfq.record a table .Enqueue key node q rate s p priority (Vec.new _) (Vec.new _) =
      ok (.Ok r) ∧ Recorded r (observation key node q rate s p (.enqueue priority.val start finish)) := by
  obtain ⟨i, w, n, slot⟩ := valid.slot p
  obtain ⟨f, run, gf, tag⟩ := tag_refines ex map p.id node inserted.kept
  have fv := Option.some.inj (tag.symm.trans inserted.tag)
  obtain ⟨cost, make, good, value⟩ := ex.fraction p.size_bytes 8#u64 w slot.positive
  have same : service prior p = service s p := by simp only [service, weights, classId, inserted.same]
  have demand : rat cost = service s p := by rw [service, slot.get]; exact value
  have eq : rat f = start + rat cost := by rw [fv, inserted.service_eq, same, demand]
  obtain ⟨v, sub, _, vv⟩ := ex.sub gf good (by rw [eq]; exact le_add_of_nonneg_left inserted.nonnegative)
  rw [eq, add_sub_cancel_right] at vv
  obtain ⟨after, snap, state⟩ := snapshot_refines ex table s
  simp only [wfq.record, run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, slot.lookup,
    core.option.Option.ok_or, index slot.weight, make]
  rw [sub]
  simp only [lift, clone, scheduler_packet, snap, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Recorded, header, observation, cast_size, state, weights, scheduled, packet,
    Option.map_some, vv, fv]
  repeat' constructor

theorem record_select_refines (ex : Exact a) (map : Table table get)
    (bound : Bound get s.packet_finish_times p.id.val) (key : EventKey)
    (node : NodeId) (q : Usize) (rate : U64) (rows : Vec (WfqQueuedPacket Q)) (paused : Vec U8) :
    ∃ r, wfq.record a table .Select key node q rate s p 0#u8 rows paused = ok (.Ok r) ∧
      Recorded r (observation key node q rate s p
        (.select ((tags get s.packet_finish_times p.id.val).getD 0)
          (rows.val.map listed) (paused.val.map UScalar.val))) := by
  obtain ⟨f, run, _, tag⟩ := tag_refines ex map p.id node bound
  obtain ⟨after, snap, state⟩ := snapshot_refines ex table s
  simp only [wfq.record, run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    lift, clone, scheduler_packet, snap]
  refine ⟨_, rfl, ?_⟩
  simp only [Recorded, header, observation, cast_size, state, weights, scheduled, packet,
    Option.map_some, tag, Option.getD_some]
  repeat' constructor

theorem record_complete_refines (ex : Exact a) (table : wfq.Tags T Q) (s : State T)
    (p : PacketDescriptor) (key : EventKey) (node : NodeId) (q : Usize) (rate : U64) :
    ∃ r, wfq.record a table .Complete key node q rate s p 0#u8 (Vec.new _) (Vec.new _) =
      ok (.Ok r) ∧ Recorded r (observation key node q rate s p .complete) := by
  obtain ⟨after, snap, state⟩ := snapshot_refines ex table s
  simp only [wfq.record, lift, clone, scheduler_packet, snap, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Recorded, header, observation, cast_size, state, weights, scheduled, packet]
  repeat' constructor

end WfqProof
