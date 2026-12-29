import Proof.Dispatch.SwitchPlace
import Proof.Dispatch.SwitchDrop
import Proof.Dispatch.SwitchTelemetry
import Proof.Dispatch.SwitchBare
import Proof.Dispatch.SwitchLanding
import Proof.Dispatch.SourceStore

/-! # An arrival at a switch port without link control

`arrival` is the protocol of the arrival: the decision of `QueueSpec` (tail drop or the ECN
ramp), the place of the discipline, and the ready event of an idle port. `bare_touched` proves
that the shipped call does this at all five disciplines. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf)
open scoped HostArm

/-! ## The protocol -/

/-- **The place of a new packet**, and the queue with what its discipline adds. The rank of
    WFQ uses the tag that the shipped stamp gives; an empty queue shows the same tag. -/
def joined (net : image.SimulationImage) (q : image.SwitchQueueState) (waiting : List Seen)
    (packet : image.PacketDescriptor) (now : U64) (node : event.NodeId) : Option (Nat × image.SwitchQueueState) :=
  match q.scheduler with
  | .StaticPriority table => some (SpSpec.rank (levelOf table) (descriptors waiting) packet, q)
  | .WeightedFairQueue wfq =>
    match ControlFrame.result (stamp wfq ⟨[], 0⟩ packet now (rateOf net q.egress_link) node) with
    | some (.Ok _, out, _) =>
      some (tagRank wfq out ((descriptors waiting).map fun d => d.id.val) packet.id.val,
        { q with scheduler := .WeightedFairQueue out })
    | _ => none
  | _ => some (waiting.length, q)

/-- The specification's decision on the arriving packet. -/
def decides (kept : Kept) (q : image.SwitchQueueState) (bytes : U64) (waiting : Nat) (packet : image.PacketDescriptor)
    (a : Raw) : Option QueueSpec.Action :=
  (QueueRole.policyOf q.drop_mark q.queue_capacity_packets).decide waiting bytes.val (QueueRole.packetOf packet)
    (QueueSpec.variate kept.net.seed.val a.target.val 0 a.payload.val)

/-- **What an arrival does at a port without link control.** `content` is the packet with its
    source time, `idle` says that nothing is in service. -/
def arrival (kept : Kept) (wake idle : Bool) (waiting : List Seen) (content : Option Content) (a : Raw)
    (seq : U64) : Option (Landing Kept) :=
  match kept.queues, kept.bytes, content with
  | [q], some v, some (time, packet) =>
    match v.val[0]?, U64.checked_add kept.arrived 1#u64 with
    | some bytes, some arrived =>
      match decides kept q bytes waiting.length packet a with
      | none => none
      | some act =>
        if QueueSpec.kept act = true then
          match joined kept.net q waiting packet a.key.time_ns a.target, U64.checked_add bytes packet.size_bytes with
          | some (place, q'), some charged =>
            let wakes := q.egress_link.isSome && idle && !wake
            some { rest := { kept with queues := [q'], arrived := arrived, bytes := some (v.set 0#usize charged) }
                   wake := wake || wakes, place := some place
                   seen := some (time, { packet with ecn_marked := false })
                   mark := decide (act = .mark)
                   rows := if wakes then [Host.wake a seq] else [] }
          | _, _ => none
        else (U64.checked_add kept.dropped 1#u64).map fun dropped =>
          { rest := { kept with arrived := arrived, dropped := dropped }, wake := wake, place := none, seen := none
            mark := false, rows := [] }
    | _, _ => none
  | _, _, _ => none

/-- Facts about a port that no arm changes: the validator accepted the ECN policy, and in a
    run without HPCC no port has telemetry. -/
def Steady (HPCC : Bool) (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → QueueRole.Admitted q.drop_mark ∧ Telemetric HPCC q.pfc

/-! ## The place -/

theorem seenIn_length (x : Rust) (queue : List Nat) : (seenIn x queue).length = queue.length := by simp [seenIn]

theorem descriptors_length {x : Rust} {queue : List Nat} (named : Named x queue) :
    (descriptors (seenIn x queue)).length = queue.length := by
  have := congrArg List.length (descriptors_seen named); simpa using this

/-- The place of the shipped step is inside the queue. -/
theorem place_fits {x : Rust} {node : image.NodeDescriptor} {q : image.SwitchQueueState} {kept : Kept}
    {packet : image.PacketDescriptor} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (one : kept.queues = [erase q]) (named : Named x (q.queue.contents.map (·.val)))
    (order : InOrder kept (seenIn x (q.queue.contents.map (·.val)))) (f : image.FlowDescriptor)
    (place : scalar.queue.Place) (rate : U64)
    (run : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate))) :
    QueueRole.Place.fits place q.queue.contents.length := by
  have order := order _ one
  cases kind : q.scheduler with
  | StaticPriority table =>
    simp only [erase, kind] at order
    obtain ⟨i, rfl, value⟩ := sp_place f store kind named order run
    have := SpSpec.rank_le (levelOf table) (descriptors (seenIn x (q.queue.contents.map (·.val)))) packet
    rw [descriptors_length named, List.length_map] at this
    change i.val ≤ _
    omega
  | WeightedFairQueue wfq =>
    unfold scalar.switch.TransitionState.arrival_place at run
    simp only [kind] at run
    split at run
    · cases same run
    · obtain ⟨r, _, run⟩ := bound run
      replace run := passed run
      rcases run with ⟨l, rfl, run⟩ | ⟨_, rfl, run⟩
      · cases same run; trivial
      · failed run
  | Fifo | DeficitRoundRobin _ | WeightedRoundRobin _ =>
    unfold scalar.switch.TransitionState.arrival_place at run
    simp only [kind] at run
    cases same run; trivial

/-- **The place of the shipped step is the one of `joined`**, at all five disciplines. -/
theorem place_joins {x : Rust} {node : image.NodeDescriptor} {q mid q' : image.SwitchQueueState} {kept : Kept}
    {packet : image.PacketDescriptor} {now rate : U64} {place : scalar.queue.Place}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (one : kept.queues = [erase q]) (named : Named x (q.queue.contents.map (·.val)))
    (order : InOrder kept (seenIn x (q.queue.contents.map (·.val)))) (f : image.FlowDescriptor)
    (valid : ∀ wfq, q.scheduler = .WeightedFairQueue wfq → WfqProof.Valid wfq ∧
      ∀ id ∈ q.queue.contents, WfqProof.Bound Library.tag wfq.packet_finish_times id.val)
    (short : q.queue.contents.length ≤ Usize.max)
    (run : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate)))
    (waiting : ∃ queue pending, mid = { q with queue := queue, tx_ready_pending := pending })
    (contents : mid.queue.contents = QueueRole.placed place q.queue.contents packet.id)
    (ranks : scalar.switch.rank mid packet now rate node.id = ok (.Ok (), q')) :
    ∃ i, joined x.image (erase q) (seenIn x (q.queue.contents.map (·.val))) packet now node.id = some (i, erase q') ∧
      i ≤ q.queue.contents.length ∧ q'.queue.contents = q.queue.contents.insertIdx i packet.id ∧
      (∃ scheduler queue, q' = { mid with scheduler := scheduler, queue := queue }) ∧
      ((∀ wfq, q'.scheduler ≠ .WeightedFairQueue wfq) ∨ ∃ wfq out, q.scheduler = .WeightedFairQueue wfq ∧
        q'.scheduler = .WeightedFairQueue out ∧ Stamped wfq out packet now) ∧
      ∀ (kept' : Kept) (r : image.SwitchQueueState) (stamp : Option Nat) (d : image.PacketDescriptor),
        kept'.queues = [r] → r.scheduler = q'.scheduler → d.id = packet.id → d.flow = packet.flow →
        InOrder kept' ((seenIn x (q.queue.contents.map (·.val))).insertIdx i (some (stamp, d))) := by
  have sorted := order
  have whole := Whole.of named
  have order := order _ one
  obtain ⟨queue, pending, rfl⟩ := waiting
  cases kind : q.scheduler with
  | StaticPriority table =>
    simp only [erase, kind] at order
    obtain ⟨i, rfl, value⟩ := sp_place f store kind named order run
    have le := SpSpec.rank_le (levelOf table) (descriptors (seenIn x (q.queue.contents.map (·.val)))) packet
    rw [descriptors_length named, List.length_map] at le
    simp only [scalar.switch.rank, kind] at ranks
    cases same ranks
    refine ⟨_, by simp only [joined, erase, kind], le, ?_, ⟨_, _, rfl⟩, .inl (by simp [kind]), ?_⟩
    · rw [contents, ← value]; rfl
    · intro kept' r stamp d one' same id flow
      have ranks := sorted.join_priority whole one kind one' same stamp d
      rwa [show SpSpec.rank (levelOf table) (descriptors (seenIn x (q.queue.contents.map (·.val)))) d =
        SpSpec.rank (levelOf table) (descriptors (seenIn x (q.queue.contents.map (·.val)))) packet by
          simp only [SpSpec.rank, levelOf, flow]; rfl] at ranks
  | WeightedFairQueue wfq =>
    simp only [erase, kind] at order
    obtain ⟨fine, all⟩ := valid wfq kind
    unfold scalar.switch.TransitionState.arrival_place at run
    simp only [kind] at run
    split at run
    · cases same run
    rename_i link egress
    obtain ⟨r, look, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨l, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    cases same run
    have speed := linked look
    simp only [scalar.switch.rank, kind] at ranks
    obtain ⟨⟨r, out, left⟩, stamps, ranks⟩ := bound ranks
    replace ranks := passed ranks
    rcases ranks with ⟨_, rfl, ranks⟩ | ⟨_, rfl, ranks⟩
    swap
    · failed ranks
    cases same ranks
    have contents : queue.contents = q.queue.contents := contents
    have ids := descriptors_seen named
    rw [ids] at order
    obtain ⟨S, joins⟩ := stamp_joins fine (contents ▸ short) (contents ▸ all) (contents ▸ order) stamps
    obtain ⟨_, _, _, q0, empty⟩ := stamped fine stamps
    refine ⟨tagRank wfq out (q.queue.contents.map (·.val)) packet.id.val, ?_, ?_, ?_, ⟨_, _, rfl⟩,
      .inr ⟨wfq, out, rfl, rfl, S⟩, ?_⟩
    · simp only [joined, erase, kind, egress, speed]
      rw [show stamp wfq ⟨[], 0⟩ packet now l.rate_bps node.id = _ from empty]
      simp only [ControlFrame.result_ok, ids]
    · unfold tagRank WfqSpec.rank
      exact List.findIdx_le_length.trans (by simp)
    · change left.contents = _
      rw [joins, contents]
    · intro kept' r stamp d one' same id _
      obtain ⟨fresh, _⟩ := stamped fine stamps
      obtain ⟨finish, tag⟩ : ∃ finish, WfqProof.tags Library.tag out.packet_finish_times packet.id.val = some finish := by
        obtain ⟨v, tag, _⟩ := S.bound
        exact ⟨_, by unfold WfqProof.tags; rw [tag]; rfl⟩
      have ranks := sorted.join_tag whole one kind one' same stamp d finish (by
          rw [ids, id]
          intro mem
          obtain ⟨k, inside, eq⟩ := List.mem_map.mp mem
          obtain ⟨_, has, _⟩ := all k inside
          rw [eq, fresh] at has; cases has) (by
          funext k
          unfold WfqSpec.put
          rw [id]
          by_cases at' : k = packet.id.val
          · rw [ite_eq_left at', at', tag]
          · rw [ite_eq_right at']; unfold WfqProof.tags; rw [S.other k at'])
      unfold tagRank
      rw [ids] at ranks
      rw [tag]
      exact ranks
  | Fifo | DeficitRoundRobin _ | WeightedRoundRobin _ =>
    unfold scalar.switch.TransitionState.arrival_place at run
    simp only [kind] at run
    cases same run
    simp only [scalar.switch.rank, kind] at ranks
    cases same ranks
    refine ⟨q.queue.contents.length, by simp only [joined, erase, kind, seenIn_length, List.length_map], le_rfl, ?_,
      ⟨_, _, rfl⟩, .inl (by simp [kind]), ?_⟩
    · rw [contents]
      simp [QueueRole.placed]
    · intro kept' r stamp d one' same _ _ r' eq
      obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
      rw [same]; simp only [kind]

/-! ## The steps after the decision -/

/-- A record of no threshold crossing changes nothing. -/
theorem unrecorded_row {x y : Rust} {full : Bool}
    (run : scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink x none =
      ok (full, y)) : y = x := by
  unfold scalar.pfc.egress.record at run
  obtain ⟨mode, _, run⟩ := bound run
  cases mode <;> cases same run <;> rfl

/-- The publication without a control frame. -/
theorem published_wake {x y : Rust} {slot : Usize} {parent : event.Event} {next : Option event.PayloadId}
    {before out : alloc.vec.Vec event.Event} {s : image.SwitchState}
    (read : x.switch_states.val[slot.val]? = some s)
    (run : scalar.switch.TransitionState.publish_switch_children x slot parent none (.Wake next) before =
      ok (.Ok (), y, out)) :
    ∃ last states, scalar.pfc.egress.Suffix.emit (.Wake next) parent s.next_origin_seq before = ok (.Ok (), last, out) ∧
      y = { x with switch_states := states } ∧
      states.val = x.switch_states.val.set slot.val { s with next_origin_seq := last } := by
  unfold scalar.switch.TransitionState.publish_switch_children at run
  obtain ⟨r0, len, run⟩ := bound run
  obtain ⟨count, unwrap, run⟩ := bound run
  obtain ⟨⟨s0, put⟩, readState, run⟩ := bound run
  obtain ⟨atState, write⟩ := taken readState
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain ⟨⟨r, last, c, sent⟩, publish, run⟩ := bound run
  cases same run
  unfold scalar.pfc.egress.publish at publish
  obtain ⟨⟨r', last', sent'⟩, emit, publish⟩ := bound publish
  cases same publish
  exact ⟨last, _, emit, rfl, write _⟩

/-- The ready event of an arrival, as a record. -/
theorem wake_batch {a : event.Event} {next : Option event.PayloadId} {seq last : U64}
    {before out : alloc.vec.Vec event.Event} (phase : a.key.phase.val = 0) (few : before.val.length ≤ 1)
    (own : ∀ p, next = some p → p = a.payload)
    (run : scalar.pfc.egress.Suffix.emit (.Wake next) a seq before = ok (.Ok (), last, out)) :
    Batch a seq before (if next.isSome then [Host.wake a seq] else []) last out ∧
      last.val = seq.val + (if next.isSome then 1 else 0) := by
  obtain ⟨room, count, sent⟩ := emitted run
  refine ⟨?_, count⟩
  cases next with
  | none =>
    simp only [scalar.pfc.egress.Suffix.emit] at run
    cases same run
    exact .nil ..
  | some p =>
    obtain rfl := own p rfl
    have later : key a.key < key (Host.wake a seq).event.key := by
      refine Or.inr ⟨rfl, Or.inl ?_⟩
      change a.key.phase.val < 2
      omega
    obtain ⟨last', out', wrote⟩ := (can_write a (Host.wake a seq).event seq before).mpr
      ⟨room rfl, by scalar_tac, rfl, rfl, rfl, later⟩
    have send := PfcControl.Switch.emit_eq a (Host.wake a seq).event seq before
    rw [wrote.1] at send
    simp only [scalar.pfc.egress.Suffix.emit] at run
    dsimp only [Host.wake] at send
    rw [send] at run
    cases same run
    exact .cons wrote (.nil ..)

theorem credit_none (HPCC : Bool) {control : Option image.SwitchLinkControl} (free : creditOf control = none) :
    image.SwitchLinkControl.credit_in HPCC control = ok none := by
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _) <;> simp [creditOf, image.SwitchLinkControl.credit_in] at free ⊢

/-- A sum that fits is made. -/
theorem added {a b c : U64} (value : c.val = a.val + b.val) : U64.checked_add a b = some c := by
  have spec := U64.checked_add_bv_spec a b
  cases op : U64.checked_add a b with
  | none => rw [op] at spec; scalar_tac
  | some d => rw [op] at spec; exact congrArg some (UScalar.eq_of_val_eq (by rw [value]; exact spec.2.1))

theorem marking_false (table : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (p : Nat) :
    marking table p false = table := by
  funext q; unfold marking; split <;> simp

theorem drop_other {D : Type} {m t : StoreSpec.Map (StoreSpec.Entry D)} {p q : Nat} (step : StoreSpec.drop m p false = .ok t)
    (other : q ≠ p) : t q = m q := by
  unfold StoreSpec.drop at step
  split at step
  · cases step
  · cases step
    unfold StoreSpec.settle
    split <;> simp [StoreSpec.Map.erase, StoreSpec.Map.put, other]

/-- The switch marks only data. -/
theorem marks_data {kept : Kept} {q : image.SwitchQueueState} {bytes : U64} {n : Nat} {packet : image.PacketDescriptor}
    {a : Raw} (h : decides kept q bytes n packet a = some .mark) : kindOf packet.kind = .data := by
  unfold decides at h
  cases policy : q.drop_mark with
  | TailDrop =>
    simp only [policy, QueueRole.policyOf, QueueSpec.Policy.decide, QueueSpec.tailDrop] at h
    repeat' split at h
    all_goals simp at h
  | EcnRamp p =>
    simp only [policy, QueueRole.policyOf, QueueSpec.Policy.decide, QueueSpec.Ramp.decide, QueueRole.packetOf] at h
    rcases ite_eq_iff.mp (Option.some.inj h) with ⟨_, no⟩ | ⟨_, h⟩
    · cases no
    rcases ite_eq_iff.mp h with ⟨capable, _⟩ | ⟨_, no⟩
    · rcases (QueueProof.capable_iff packet.kind).mp capable.1 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
    · cases no

theorem named_left {x : Rust} {queue busy : List Nat} (named : Named x (queue ++ busy)) : Named x queue := by
  unfold Named seenIn at named ⊢
  rw [List.map_append, List.map_append, List.map_append] at named
  exact (List.append_inj named (by simp)).1

theorem seenIn_append (x : Rust) (queue busy : List Nat) : seenIn x (queue ++ busy) = seenIn x queue ++ seenIn x busy := by
  simp [seenIn]

theorem wfqOf_one {kept : Kept} {q : image.SwitchQueueState} (one : kept.queues = [erase q]) {wfq : WfqProof.State Library.Finish} :
    wfqOf kept = some wfq ↔ q.scheduler = .WeightedFairQueue wfq := by
  simp only [wfqOf, one, erase]
  cases q.scheduler <;> simp

/-- `Bare` and `Steady` only look at the policies of the queue. -/
theorem bare_after {HPCC : Bool} {kept kept' : Kept} {q q' : image.SwitchQueueState} (one : kept.queues = [erase q])
    (one' : kept'.queues = [erase q']) (pfc : q'.pfc = q.pfc) (policy : q'.drop_mark = q.drop_mark)
    (order : kept'.order = kept.order) (good : Bare kept ∧ Steady HPCC kept) : Bare kept' ∧ Steady HPCC kept' := by
  obtain ⟨a, b, c⟩ := good.1 _ one
  obtain ⟨d, f⟩ := good.2 _ one
  constructor
  · intro r eq
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    exact ⟨by simpa only [erase, pfc] using a, by simpa only [erase, pfc] using b, order.trans c⟩
  · intro r eq
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    exact ⟨by simpa only [erase, policy] using d, by simpa only [erase, pfc] using f⟩

theorem maybe_ramped {full : Bool} {x y : Rust} {parent : event.Event} {a b : Usize} {bytes : U64}
    {packet : image.PacketDescriptor} {choice : Option scalar.QueueAdmissionAction}
    (run : (if full = true then scalar.switch.TransitionState.observe_ramp x parent a b bytes packet choice else ok x) =
      ok y) : Traced x y := by
  split at run
  · exact ramped run
  · cases same run; exact .refl _

/-! ## The effect -/

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : Facts → Prop}
  {good : Kept → Prop} {HPCC SPRAY : Bool}
  {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

/-- **An arrival at a port without link control does what `arrival` says**: at FIFO, strict
    priority, WFQ, DRR and WRR, with tail drop and with the ECN ramp. -/
theorem bare_touched (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    (F : Facing SPRAY good fix x a node.state_slot.val R e) (bare : Bare R.rest) (steady : Steady HPCC R.rest)
    (goes : (factsOf e.descriptor).travels)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY x node a e.descriptor before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (fun kept => Bare kept ∧ Steady HPCC kept) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (arrival R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  unfold scalar.switch.TransitionState.queued_arrival at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨slot, zero⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨slotted, first, s, q, read, lone⟩ := port_found real.whole real.single port
  obtain ⟨s0, readState, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readState))
  obtain ⟨q0, readQueue, run⟩ := bound run
  have at0 := looked readQueue
  rw [lone, first] at at0
  obtain rfl : q = q0 := Option.some.inj at0
  rw [← slotted] at F ⊢
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans F.old)
  have old := F.old
  have queueR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  have busyR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).busy =
      q.in_service.map (·.val) := by simp [row, lone]
  have wakeR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).wake =
      q.tx_ready_pending := by simp [row, lone]
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  obtain ⟨noPfc, noCredit, noOrder⟩ := bare _ queues
  obtain ⟨adm, _⟩ := steady _ queues
  replace noPfc : pfcOf q.pfc = none := by rw [← pfcOf_unrecorded]; exact noPfc
  replace noCredit : creditOf q.pfc = none := by rw [← creditOf_unrecorded]; exact noCredit
  have adm : QueueRole.Admitted q.drop_mark := adm
  have named : Named x (q.queue.contents.map (·.val)) := queueR ▸ named_left F.named
  have order' : InOrder (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest
      (seenIn x (q.queue.contents.map (·.val))) := queueR ▸ F.lines.order
  obtain ⟨_, look, run⟩ := bound run
  cases same ((credit_none HPCC noCredit).symm.trans look)
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨depth, _, run⟩ := bound run
  obtain ⟨⟨r, w⟩, decide', run⟩ := bound run
  replace run := passed run
  rcases run with ⟨o, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨s', mid, q', place, rate, b, b', count, v, v', T⟩ :=
    taken_at read lone first noPfc adm (place_fits real.store queues named order') decide'
  obtain ⟨_, _, run⟩ := bound run
  have clock := F.clock
  rw [Row.wire, seenIn_append, queueR, busyR] at clock
  have lengths := clock.valid
  -- The state so far, and the records.
  obtain ⟨states, bytes, rfl⟩ := T.frame
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
  obtain ⟨quiet, act, choice, admission⟩ : (o.update = (none, none)) ∧ ∃ act,
      decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
        (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a = some act ∧
      QueueRole.Arrived a q.tx_ready_pending s.dropped_packets b e.descriptor.size_bytes.val q.egress_link.isSome
        q.in_service q.queue.contents place (some act)
        (.Ok o, b', mid.tx_ready_pending, s'.dropped_packets, mid.queue.contents) := by
    have arrived := T.arrived
    have same' : decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
        (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a =
        QueueRole.decision q.drop_mark q.queue_capacity_packets count b e.descriptor x.image.seed a 0#u64 := by
      rw [seenIn_length, List.length_map, ← T.size]; rfl
    rw [same']
    cases d : QueueRole.decision q.drop_mark q.queue_capacity_packets count b e.descriptor x.image.seed a 0#u64 with
    | none => rw [d] at arrived; simp [QueueRole.Arrived] at arrived
    | some act =>
      rw [d] at arrived
      refine ⟨?_, act, rfl, arrived⟩
      simp only [QueueRole.Arrived] at arrived
      split at arrived
      · obtain ⟨_, _, eq⟩ := arrived; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq; rw [eq.1]
      · split at arrived
        · obtain ⟨_, _, eq⟩ := arrived; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq; rw [eq.1]
        · simp at arrived
  rw [quiet] at run
  try dsimp only at run
  obtain ⟨⟨full, z1⟩, row, run⟩ := bound run
  obtain rfl := unrecorded_row row
  obtain ⟨z2, ramp, run⟩ := bound run
  obtain ⟨⟨_, _, _, _, _, _, rfl⟩, still⟩ := maybe_ramped ramp
  obtain ⟨⟨r, z3⟩, record, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨ps, log2, inv, table⟩ := decided (by exact real.store) record
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log2
  have fits' : slot.val < x.switch_states.val.length := (List.getElem?_eq_some_iff.mp read).1
  have read' : states.val[slot.val]? = some s' := by rw [statesT]; exact List.getElem?_set_self fits'
  obtain ⟨queue1, arrived1, dropped1, shape⟩ := T.state
  have physical : s'.physical_switch = s.physical_switch := by rw [shape]
  have departed : s'.departed_packets = s.departed_packets := by rw [shape]
  have cursor : s'.next_origin_seq = s.next_origin_seq := by rw [shape]
  have fitsB : slot.val < x.switch_queue_bytes.val.length := (List.getElem?_eq_some_iff.mp T.bytes).1
  have bytesN : bytes.val[slot.val]? = some v' := by rw [bytesT]; exact List.getElem?_set_self fitsB
  have bytesO : ∀ i, i ≠ slot.val → bytes.val[i]? = x.switch_queue_bytes.val[i]? := fun i ne => by
    rw [bytesT]; exact List.getElem?_set_ne (Ne.symm ne)
  have byteR : (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.bytes =
      some v := T.bytes
  cases hold : QueueSpec.kept act with
  | true =>
    simp only [QueueRole.Arrived, hold, ite_true, Prod.mk.injEq, core.result.Result.Ok.injEq] at admission
    obtain ⟨charged, value, rfl, rfl, pends, drops, contents⟩ := admission
    simp only [ite_true] at run
    have ranks := T.ranks
    simp only [ite_true] at ranks
    obtain ⟨last, states2, emit, yEq, wrote⟩ := published_wake (by exact read') run
    obtain ⟨flow⟩ := T.flow
    obtain ⟨i, places, within, waits, ⟨scheduler, queue, shapeQ⟩, clocks, after⟩ := place_joins real.store queues named order' flow
      (fun wfq kind => by
        have which : wfqOf (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest =
            some wfq := by simp only [wfqOf, queues, erase, kind]
        refine ⟨clock.valid wfq which, fun id mem => ?_⟩
        have ids := descriptors_seen named
        obtain ⟨d, inside, eq⟩ : ∃ d ∈ descriptors (seenIn x (q.queue.contents.map (·.val))), d.id.val = id.val := by
          have : id.val ∈ (descriptors (seenIn x (q.queue.contents.map (·.val)))).map (fun d => d.id.val) := by
            rw [ids]; exact List.mem_map_of_mem mem
          exact List.mem_map.mp this
        rw [← eq]
        exact clock.tagged wfq which d (by
          simp only [descriptors, List.filterMap_append]; exact List.mem_append_left _ inside))
      T.short T.placed T.waiting (F.id ▸ contents) ranks
    obtain ⟨queue0, pending0, shapeM⟩ := T.waiting
    have busyQ : q'.in_service = q.in_service := by rw [shapeQ, shapeM]
    have pfcQ : q'.pfc = q.pfc := by rw [shapeQ, shapeM]
    have policyQ : q'.drop_mark = q.drop_mark := by rw [shapeQ, shapeM]
    have wakeQ : q'.tx_ready_pending = mid.tx_ready_pending := by rw [shapeQ]
    have statesY : y.switch_states.val = x.switch_states.val.set slot.val { s' with next_origin_seq := last } := by
      rw [yEq]; change states2.val = _; rw [wrote]; change states.val.set _ _ = _; rw [statesT, List.set_set]
    have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
    have M := moved_of (sentBits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
      (fun _ _ => by rw [yEq]) (by rw [T.queues]; rfl) real.single (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
      (by rw [yEq]) (.of (by rw [yEq]) (by rw [yEq])) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
    have heldY : ∀ m k, HostArm.held y m k = HostArm.held x m k := fun m k =>
      HostArm.held_switch read statesY (by rw [yEq]) fun _ _ => by simp only [T.queues, lone, List.head?_cons, Option.bind_some, pfcQ]
    have contentsN : q'.queue.contents.map (·.val) = (q.queue.contents.map (·.val)).insertIdx i a.payload.val := by
      rw [waits, List.map_insertIdx, F.id]
    have rowN := row_after (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (bytes' := bytes)
      (orders := x.switch_pfc_orders) (orders' := x.switch_pfc_orders) (net := x.image) (slot := slot.val)
      (t := { s' with next_origin_seq := last }) (control := q'.pfc) lone T.queues rfl busyQ physical departed
    have recordsN := records_join (i := i) (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
      (net := x.image) read lone F.record (by rw [List.length_map]; exact within) (congrArg recordsOf pfcQ)
    rw [← contentsN] at recordsN
    rw [recordsN] at rowN
    have ordersY : y.switch_pfc_orders = x.switch_pfc_orders := by rw [yEq]
    have netY : y.image = x.image := by rw [yEq]
    have new := M.new
    rw [bytesY, ordersY, netY, rowN] at new
    have tableY : packets y = marking (packets x) a.payload.val (decide (act = .mark)) := by rw [yEq]; exact table
    let w := q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending
    obtain ⟨batch, count'⟩ := wake_batch F.phase (by simp [empty]) (by intro p; split <;> simp +contextual [eq_comm]) emit
    have token : (if (q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending) = true then some a.payload
        else none).isSome = w := by simp only [w]; split <;> simp_all
    rw [token, cursor] at batch count'
    have one : ∀ rest : Kept, rest.queues = [erase q'] → rest.order =
        (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.order →
        Bare rest ∧ Steady HPCC rest := fun rest one same' => bare_after queues one pfcQ policyQ same' ⟨bare, steady⟩
    have vEq : v.set 0#usize b' = v' := alloc.vec.Vec.ext _ _ (by simp [T.byte'])
    let rest1 : Kept := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
      queues := [erase q'], arrived := s'.arrived_packets, bytes := some v'
      records := brought (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.records
        a.payload.val (fix.carried a.payload.val a.target.val) }
    refine ⟨_, {
        rest := rest1,
        wake := q.tx_ready_pending || w, place := some i,
        seen := some (e.sourceTime, { e.descriptor with ecn_marked := false }),
        mark := decide (act = .mark),
        rows := if w then [Host.wake a s.next_origin_seq] else [] }, s.next_origin_seq,
      { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
        whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => .inl (heldY n p)
        store := by rw [yEq]; exact inv
        start := rfl
        row := ?_, batch := ⟨last, batch⟩
        within := fun j eq => by cases eq; rw [queueR, List.length_map]; exact within
        marking := fun is => ⟨rfl, marks_data (choice.trans (congrArg some (of_decide_eq_true is)))⟩
        waits := fun _ => ⟨goes, rfl⟩
        joins := fun _ => by rw [tableY]; simp [marking, F.stored]
        ends := fun no => (by cases no)
        other := fun p ne _ => by rw [tableY]; simp [marking, ne]
        sends := fun c mem => .inl (by
          split at mem
          · obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl, rfl, rfl⟩
          · cases mem)
        alone := fun c mem d _ came => by
          split at mem
          · obtain rfl := List.mem_singleton.mp mem; rcases came with k | k <;> cases k
          · cases mem
        good := one _ rfl rfl
        clock := ?_
        behind := fun wfq which => ?_
        lines := ⟨fun r control eq which => by
          obtain rfl := List.singleton_inj.mp eq
          have free : pfcOf (unrecorded q'.pfc) = none := by rw [pfcOf_unrecorded, pfcQ]; exact noPfc
          exact absurd (free.symm.trans which) (by simp), by
            simp only [Landing.waiting, queueR]; exact after _ _ _ _ rfl rfl rfl rfl⟩
        noted := noted goes record still (by rw [yEq]; rfl) rfl rfl
        wires := by simp [HostArm.wiresOf, rest1, queues, erase, pfcQ, shapeQ, shapeM] }, ?_⟩
    · rw [pends] at wakeQ
      simp only [Landing.queue, queueR, contentsN, wakeQ, bytesN, drops, w, rest1]
      rw [count']
      congr 1
      simp only [w]; split <;> simp
    · have absent := F.absent
      rw [Row.wire, queueR, busyR] at absent
      have := clock_join (kept' := rest1) (i := i) (stamp := e.sourceTime)
        (d := { e.descriptor with ecn_marked := false }) (packet := e.descriptor) (now := a.key.time_ns) clock
        (seenIn_length _ _) (by rw [List.length_map]; exact within) (by rw [F.id]; exact absent) rfl rfl (by
          rcases clocks with no | ⟨wfq, out, k, k', S⟩
          · refine .inl ?_
            cases which : wfqOf _ with
            | none => rfl
            | some wfq => exact absurd ((wfqOf_one (kept := rest1) (q := q') rfl).mp which) (no wfq)
          · exact .inr ⟨wfq, out, (wfqOf_one queues).mpr k, (wfqOf_one (kept := rest1) (q := q') rfl).mpr k', S⟩)
      rw [F.id] at this
      simp only [Row.wire, Landing.waiting, queueR, busyR, contentsN]
      exact this
    · have k := (wfqOf_one (kept := rest1) (q := q') rfl).mp which
      rcases clocks with no | ⟨_, out, _, k', S⟩
      · exact absurd k (no wfq)
      · cases k.symm.trans k'; rw [S.time]
    · have charge : U64.checked_add b e.descriptor.size_bytes = some b' := added value
      rw [owner] at places
      have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
      simp only [arrival, queueR, busyR, wakeR, queues, byteR, T.byte,
        show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.arrived =
          s.arrived_packets from rfl, T.counted, choice, hold, ite_true,
        show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.net = x.image from rfl,
        places, charge, vEq, quietB]
      rfl
  | false =>
    simp only [QueueRole.Arrived, hold, Bool.false_eq_true, ite_false] at admission
    split at admission
    swap
    · simp at admission
    obtain ⟨counted, value, eq⟩ := admission
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, pends, drops, contents⟩ := eq
    simp only [Bool.false_eq_true, ite_false] at run
    have ranks := T.ranks
    simp only [Bool.false_eq_true, ite_false] at ranks
    subst ranks
    obtain ⟨⟨r, z4⟩, drop, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨control, states3, queues3, ps', sp, rfl, wrote3, one3, same3, others3, inv', step, keeps⟩ :=
      drop_emptied (by exact inv) (by exact read') T.queues first drop
    replace wrote3 : states3.val = states.val.set slot.val { s' with queues := queues3 } := wrote3
    have read3 : states3.val[slot.val]? = some { s' with queues := queues3 } := by
      rw [wrote3]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp read').1
    obtain ⟨last, states2, emit, yEq, wrote⟩ := published_wake (by exact read3) run
    replace emit : scalar.pfc.egress.Suffix.emit (.Wake none) a s'.next_origin_seq before = ok (.Ok (), last, out) := emit
    obtain ⟨queue0, pending0, shapeM⟩ := T.waiting
    have busyQ : q'.in_service = q.in_service := by rw [shapeM]
    have pfcQ : q'.pfc = q.pfc := by rw [shapeM]
    have policyQ : q'.drop_mark = q.drop_mark := by rw [shapeM]
    have schedQ : q'.scheduler = q.scheduler := by rw [shapeM]
    have statesY : y.switch_states.val =
        x.switch_states.val.set slot.val { s' with queues := queues3, next_origin_seq := last } := by
      rw [yEq]; change states2.val = _; rw [wrote]; change states3.val.set _ _ = _
      rw [wrote3, List.set_set, statesT, List.set_set]
    have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
    have unmarked : StoreProof.specOf StoreProof.storeView ps = packets x := table.trans (marking_false _ _)
    have M := moved_of (sentBits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
      (fun _ _ => by rw [yEq]) (by change queues3.val.length = 1; rw [one3]; rfl) real.single (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
      (by rw [yEq]) (drop_paths keeps rfl rfl (by rw [yEq]) (by rw [yEq]) (by rw [yEq]) unmarked) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
    rw [pfcQ] at others3
    have heldY := held_drop (node := ⟨a.target.val, .switch, slot.val⟩) rfl rfl read lone statesY (by rw [yEq]) one3 others3
    have rowN := row_after (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (bytes' := bytes)
      (orders := x.switch_pfc_orders) (orders' := x.switch_pfc_orders) (net := x.image) (slot := slot.val)
      (t := { s' with queues := queues3, next_origin_seq := last }) (control := control) lone one3 same3 busyQ physical departed
    have recordsN := records_drop (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
      (net := x.image) (slot := slot.val) lone
      (by rw [F.id, ← queueR]; exact fun mem => F.absent (List.mem_append_left _ mem)) others3
    rw [contents, recordsN] at rowN
    have ordersY : y.switch_pfc_orders = x.switch_pfc_orders := by rw [yEq]
    have netY : y.image = x.image := by rw [yEq]
    have new := M.new
    rw [bytesY, ordersY, netY, rowN] at new
    have table' : packets y = StoreProof.specOf StoreProof.storeView ps' := by rw [yEq]
    have step' : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y) := by
      rw [table', ← F.id, ← marking_false (packets x) a.payload.val]
      rw [← F.id] at table
      rw [← F.id]
      exact (congrArg (StoreSpec.drop · e.descriptor.id.val false) table.symm).trans step
    obtain ⟨batch, count'⟩ := wake_batch F.phase (by simp [empty]) (by simp) emit
    rw [cursor] at batch count'
    have vEq : v' = v := alloc.vec.Vec.ext _ _ (by
      rw [T.byte']
      obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp T.byte
      rw [← eq, List.set_getElem_self])
    have one := bare_after (kept' := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
      queues := [erase q'], arrived := s'.arrived_packets, dropped := s'.dropped_packets }) queues rfl pfcQ policyQ rfl ⟨bare, steady⟩
    have erased : erase q' = erase q := by rw [shapeM]; rfl
    refine ⟨_, {
        rest := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
          queues := [erase q'], arrived := s'.arrived_packets, dropped := s'.dropped_packets },
        wake := q.tx_ready_pending, place := none, seen := none, mark := false, rows := [] }, s.next_origin_seq,
      { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
        whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => F.id ▸ heldY n p
        store := by rw [yEq]; exact inv'
        start := rfl
        row := ?_, batch := ⟨last, batch⟩
        within := fun j eq => (by cases eq)
        marking := fun is => (by cases is)
        waits := fun is => (by cases is)
        joins := fun is => (by cases is)
        ends := fun _ => ⟨_, step', rfl⟩
        other := fun p ne _ => drop_other step' ne
        sends := fun c mem => (by cases mem)
        alone := fun c mem => (by cases mem)
        good := one
        clock := ?_
        behind := fun wfq which => F.behind wfq ((wfqOf_one queues).mpr (schedQ ▸ (wfqOf_one (q := q') rfl).mp which))
        lines := ⟨fun r control eq which => (by
          obtain ⟨free, _⟩ := one.1 _ eq
          rw [free] at which; cases which), F.lines.order.leave (.refl _) (.of (by simp [queues, erase, schedQ]) _)⟩
        noted := noted goes record still (by rw [yEq]; rfl) rfl rfl
        wires := by simp [HostArm.wiresOf, queues, erase, pfcQ, shapeM] }, ?_⟩
    · simp only [Landing.queue, queueR, pends, bytesN, vEq, List.length_nil, Nat.add_zero]
      rw [count']
      rw [byteR]
      rfl
    · simp only [Row.wire, Landing.waiting, queueR, busyR, contents]
      have which : ∀ wfq, wfqOf { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
          queues := [erase q'], arrived := s'.arrived_packets, dropped := s'.dropped_packets } = some wfq →
          wfqOf (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest = some wfq :=
        fun wfq is => (wfqOf_one queues).mpr (schedQ ▸ (wfqOf_one (q := q') rfl).mp is)
      exact ⟨clock.named, fun w is => clock.valid w (which w is), fun w is => clock.tagged w (which w is),
        fun w is => clock.counted w (which w is)⟩
    · have count1 : U64.checked_add s.dropped_packets 1#u64 = some s'.dropped_packets := by
        rw [drops]; exact added value
      simp only [arrival, queueR, busyR, wakeR, queues, byteR, T.byte,
        show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.arrived =
          s.arrived_packets from rfl, T.counted, choice, hold, Bool.false_eq_true, ite_false,
        show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.dropped =
          s.dropped_packets from rfl, count1, Option.map_some, erased, Landing.bring]

end DispatchProof.SwitchArrive
