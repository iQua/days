import Proof.Dispatch.SwitchPlace
import Proof.Dispatch.SwitchDrop
import Proof.Dispatch.SwitchSteps
import Proof.Dispatch.Wired
import Proof.Dispatch.SwitchTelemetry
import Proof.Dispatch.SwitchBare
import Proof.Dispatch.SwitchLanding
import Proof.Dispatch.SourceStore

/-! # The protocol of an arrival at a switch port without link control

`arrival` is the decision of the port (`gate`): tail drop, the ECN ramp or trimming, then the place of the discipline or of the
high FIFO, and the ready event of an idle port. [SwitchArrive.lean](SwitchArrive.lean) proves that the shipped call does
this at all five disciplines. -/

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
def decidesAt (port : Nat) (kept : Kept) (q : image.SwitchQueueState) (bytes : U64) (waiting : Nat) (packet : image.PacketDescriptor)
    (a : Raw) : Option QueueSpec.Action :=
  (QueueRole.policyOf q.drop_mark q.queue_capacity_packets).decide waiting bytes.val (QueueRole.onEntry q.drop_mark packet)
    (QueueSpec.variate kept.net.seed.val a.target.val port a.payload.val)

abbrev decides := decidesAt 0

/-- **The packet as it joins a port**: whole, or the header of `size` bytes that a cut leaves. -/
def reshaped (net : image.SimulationImage) (link : Option event.LinkId) (packet : image.PacketDescriptor) (cut : Option U64) :
    image.PacketDescriptor :=
  match cut, packet.kind with
  | some size, .RoceData h =>
    { packet with size_bytes := size, kind := .RoceTrimmed (QueueRecord.cutHeader h (lastHop net link packet)) }
  | _, _ => packet

/-- **What an arrival does at a port without link control.** `content` is the packet with its
    source time, `idle` says that nothing is in service. The high FIFO stands before the data queue. -/
def arrivalAt (port : Nat) (kept : Kept) (wake idle : Bool) (waiting : List Seen) (content : Option Content) (a : Raw)
    (seq : U64) : Option (Landing Kept) :=
  match kept.queues, kept.bytes, content with
  | [q], some v, some (time, packet) =>
    match v.val[0]?, U64.checked_add kept.arrived 1#u64 with
    | some bytes, some arrived =>
      let wakes := q.egress_link.isSome && idle && !wake
      let line := behind kept waiting
      match gate kept.net q (decidesAt port kept q bytes line.length packet a) packet with
      | none => none
      | some (.high port cut) =>
        some { rest := { kept with queues := [{ q with pfc := withPort q.pfc port }], arrived := arrived }
               wake := wake || wakes, place := some (SwitchArm.headers kept)
               seen := some (time, { reshaped kept.net q.egress_link packet cut with ecn_marked := false })
               mark := false, rows := if wakes then [Host.wake a seq] else [], shortened := cut }
      | some (.low act) =>
        if QueueSpec.kept act = true then
          match joined kept.net q line packet a.key.time_ns a.target, U64.checked_add bytes packet.size_bytes with
          | some (place, q'), some charged =>
            some { rest := { kept with queues := [q'], arrived := arrived, bytes := some (v.set 0#usize charged) }
                   wake := wake || wakes, place := some (SwitchArm.headers kept + place)
                   seen := some (time, { packet with ecn_marked := false })
                   mark := decide (act = .mark)
                   rows := if wakes then [Host.wake a seq] else [] }
          | _, _ => none
        else (U64.checked_add kept.dropped 1#u64).map fun dropped =>
          { rest := { kept with arrived := arrived, dropped := dropped }, wake := wake, place := none, seen := none
            mark := false, rows := [] }
    | _, _ => none
  | _, _, _ => none

abbrev arrival := arrivalAt 0

theorem arrivalAt_one : arrivalAt 0 = arrival := rfl

/-- Facts about a port that no arm changes: the validator accepted the ECN policy, in a
    run without HPCC no port has telemetry, and a port that trims does not run WFQ. -/
def Steady (HPCC : Bool) (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → QueueRole.Admitted q.drop_mark ∧ Telemetric HPCC q.pfc ∧
    (trimOf q.pfc ≠ none → ∀ wfq, q.scheduler ≠ .WeightedFairQueue wfq)

/-- **What the image says of the port of LP `id`**: whether it marks at departure, and to which size it cuts. -/
def Suited {R : NodeKind → Type} (image : SimulationImage (family R)) (TRIM : Bool) (id : Nat) (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → (TRIM = false → atDeparture q.drop_mark = none ∧ trimOf q.pfc = none) ∧
    image.markAtDeparture id = (atDeparture q.drop_mark).isSome ∧
    ∀ port, trimOf q.pfc = some port → ∃ t, image.trimming = some t ∧ t.sizeBytes = port.config.size_bytes.val

/-- `Tuned` says this of each port of the run. -/
theorem suited_of {R : NodeKind → Type} {H : Type} {image : SimulationImage (family R)} {net : RustTime.image.SimulationImage} {TRIM : Bool}
    {sentBits : SentBits} {hosts : Rust → List (Model.Row H)} {x : Rust} (tuned : Tuned image net TRIM) (still : HostArm.Still net x)
    {n : NodeDescriptor} (mem : n ∈ image.nodes) (switch : n.kind = .switch) {r : Model.Row Kept}
    (at' : ((storage sentBits hosts).rows x .switch)[n.stateSlot]? = some r) : Suited image TRIM n.id r.rest := by
  intro q one
  have wires := port_kept still at' one
  have mem' := List.mem_of_getElem? wires
  refine ⟨fun off => ?_, tuned.departs n mem switch _ wires, fun port which => ?_⟩
  · obtain ⟨a, b, _⟩ := tuned.plain off _ mem' _ (List.mem_singleton_self _)
    exact ⟨by simpa [tuningOf] using a, by simpa [tuningOf] using b⟩
  · exact tuned.cuts _ mem' _ (List.mem_singleton_self _) _ (by simp only [tuningOf, which, Option.map_some])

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
  simp only [bind_ok] at run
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
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [creditOf, image.SwitchLinkControl.credit_in] at free ⊢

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

/-- The switch marks only data, and only where its policy marks on arrival. -/
theorem marks_at {port : Nat} {kept : Kept} {q : image.SwitchQueueState} {bytes : U64} {n : Nat} {packet : image.PacketDescriptor}
    {a : Raw} (h : decidesAt port kept q bytes n packet a = some .mark) : kindOf packet.kind = .data ∧ (tuningOf q).arrives = true := by
  unfold decidesAt at h
  cases policy : q.drop_mark with
  | TailDrop =>
    simp only [policy, QueueRole.policyOf, QueueSpec.Policy.decide, QueueSpec.tailDrop] at h
    repeat' split at h
    all_goals simp at h
  | EcnRampAtDeparture p =>
    simp only [policy, QueueRole.policyOf, QueueSpec.Policy.decide, QueueSpec.Ramp.decide, QueueRole.onEntry, QueueRole.markPoint] at h
    repeat' split at h
    all_goals simp_all
  | EcnRamp p =>
    refine ⟨?_, by simp [tuningOf, policy]⟩
    simp only [policy, QueueRole.policyOf, QueueSpec.Policy.decide, QueueSpec.Ramp.decide, QueueRole.onEntry, QueueRole.markPoint,
      QueueRole.packetOf] at h
    rcases ite_eq_iff.mp (Option.some.inj h) with ⟨_, no⟩ | ⟨_, h⟩
    · cases no
    rcases ite_eq_iff.mp h with ⟨capable, _⟩ | ⟨_, no⟩
    · rcases (QueueProof.capable_iff packet.kind).mp capable.1 with k | ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] <;> rfl
    · cases no

theorem marks_data {kept : Kept} {q : image.SwitchQueueState} {bytes : U64} {n : Nat} {packet : image.PacketDescriptor}
    {a : Raw} (h : decides kept q bytes n packet a = some .mark) : kindOf packet.kind = .data ∧ atDeparture q.drop_mark = none := by
  obtain ⟨data, yes⟩ := marks_at h
  refine ⟨data, ?_⟩
  cases policy : q.drop_mark <;> simp [tuningOf, policy, atDeparture] at yes ⊢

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

/-! ## The high FIFO before the data queue -/

theorem headers_erase {kept : Kept} {q : image.SwitchQueueState} (one : kept.queues = [erase q]) : SwitchArm.headers kept = (high q.pfc).length := by
  simp only [SwitchArm.headers, one, high_erase]

/-- The discipline of the port sees the data queue. -/
theorem behind_seen {x : Rust} {kept : Kept} {q : image.SwitchQueueState} (one : kept.queues = [erase q]) :
    behind kept (seenIn x ((waitingPackets q).map (·.val))) = seenIn x (q.queue.contents.map (·.val)) := by
  rw [behind, headers_erase one, waitingPackets, List.map_append, seenIn_append]
  exact List.drop_left' (by simp [seenIn])

theorem trimOf_unrecorded (control : Option image.SwitchLinkControl) : trimOf (unrecorded control) = (trimOf control).map highView := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem result_some {α : Type} {r : Result α} {v : α} : ControlFrame.result r = some v ↔ r = ok v := by
  refine ⟨fun run => ?_, fun run => by rw [run, ControlFrame.result_ok]⟩
  cases r with
  | ret b => cases run; rfl
  | vis e k => cases run
  | div => cases run

/-- A gate that marks has the mark from the decision of the data queue. -/
theorem gate_mark {net : image.SimulationImage} {q : image.SwitchQueueState} {decision : Option QueueSpec.Action}
    {packet : image.PacketDescriptor} (found : gate net q decision packet = some (.low .mark)) : decision = some .mark := by
  unfold gate at found
  split at found
  · obtain ⟨act, eq, is⟩ := Option.map_eq_some_iff.mp found
    cases is; exact eq
  · obtain ⟨ask, asks, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨out, port'⟩, step, is⟩ := Option.map_eq_some_iff.mp found
    cases out <;> cases is
    exact (asked_low asks (result_some.mp step)).2 rfl

/-- **The gate of a port does not depend on where its high FIFO wraps.** -/
theorem gate_erase {net : image.SimulationImage} {q : image.SwitchQueueState} {decision : Option QueueSpec.Action}
    {packet : image.PacketDescriptor} {g : Gate} (found : gate net q decision packet = some g) :
    gate net (erase q) decision packet = some g := by
  unfold gate at found ⊢
  simp only [erase, trimOf_unrecorded]
  cases trims : trimOf q.pfc with
  | none => rw [trims] at found; exact found
  | some port =>
    simp only [trims, Option.map_some] at found ⊢
    obtain ⟨ask, asks, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨out, port'⟩, step, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨p, step', view⟩ := arrive_view (result_some.mp step)
    rw [asks, Option.bind_some, step', ControlFrame.result_ok, Option.map_some]
    congr 1
    cases out <;> simp only [gateOf, view]

/-- The control of a port whose high FIFO got a packet. -/
theorem unrecorded_withPort (control : Option image.SwitchLinkControl) (port : trim.TrimQueueState) :
    unrecorded (withPort control port) = withPort (unrecorded control) (highView port) := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem sides_withPort (control : Option image.SwitchLinkControl) (port : trim.TrimQueueState) :
    recordsOf (withPort control port) = recordsOf control ∧ optionsOf (withPort control port) = optionsOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> exact ⟨rfl, rfl⟩

theorem trimOf_withPort {control : Option image.SwitchLinkControl} {port : trim.TrimQueueState} (which : trimOf control = some port)
    (port' : trim.TrimQueueState) : trimOf (withPort control port') = some port' := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> cases which <;> rfl

theorem tuningOf_withPort {q q' : image.SwitchQueueState} {port : trim.TrimQueueState} (which : trimOf q.pfc = some port)
    {port' : trim.TrimQueueState} (config : port'.config = port.config) (mark : q'.drop_mark = q.drop_mark)
    (pfc : q'.pfc = withPort q.pfc port') : tuningOf q' = tuningOf q := by
  unfold tuningOf
  rw [mark, pfc, trimOf_withPort which, which]
  simp only [Option.map_some, config, Option.isSome_some]
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem creditOf_withPort (control : Option image.SwitchLinkControl) (port : trim.TrimQueueState) :
    creditOf (withPort control port) = creditOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem intOf_withPort (control : Option image.SwitchLinkControl) (port : trim.TrimQueueState) :
    intOf (withPort control port) = intOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem compatible_withPort {control : Option image.SwitchLinkControl} {port : trim.TrimQueueState} (which : trimOf control = some port)
    (port' : trim.TrimQueueState) (mix : Compatible control) : Compatible (withPort control port') := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> cases which <;> first | trivial | exact fun _ => mix (by simp)

/-! ## The packet table after a cut -/

/-- A flow with a selective sender has a selective record, so its feedback is not cumulative. -/
theorem selective_pair {net : image.SimulationImage} {packet : image.PacketDescriptor} (is : selective net packet = true) :
    ¬Edges.Cumulative net packet.flow := by
  intro plain
  unfold selective at is
  split at is
  swap
  · cases is
  obtain ⟨sender, found⟩ := Option.isSome_iff_exists.mp is
  obtain ⟨flow, at', found⟩ := Option.bind_eq_some_iff.mp found
  have found := Option.join_eq_some_iff.mp found
  have run := result_some.mp found
  obtain ⟨nd, _, run⟩ := bound run
  obtain ⟨host, state, run⟩ := bound run
  have named : flow.id = packet.flow := (Wiring.flow_known (by unfold HostArm.flowOf; exact at')).2
  rw [named] at run
  exact HostArm.record_found run (plain host (List.mem_of_getElem? (looked state)))

/-- **The packet table after a cut**: the entry has the shape of the header, and it saves the size for a transmission that
    still runs. -/
theorem cut_stored {net : image.SimulationImage} {link : Option event.LinkId} {packet : image.PacketDescriptor} {size : U64}
    {t u : PacketTable} {e : StoreSpec.Entry image.PacketDescriptor} (store : StoreProof.StoreInv StoreProof.payloadOf t)
    (stored : StoreProof.specOf StoreProof.storeView t packet.id.val = some e) (is : e.descriptor = packet)
    (cut : Cut net link packet t u (.Trimmed size)) :
    Shortened net packet (reshaped net link packet (some size)) size ∧ StoreProof.StoreInv StoreProof.payloadOf u ∧
      StoreProof.specOf StoreProof.storeView u = (StoreProof.specOf StoreProof.storeView t).put packet.id.val
        { e with descriptor := reshaped net link packet (some size) } ∧
      saved u packet.id.val = (if e.resident.transmitters = 0 then saved t packet.id.val else UScalar.cast .U32 packet.size_bytes) ∧
      ∀ p, p ≠ packet.id.val → saved u p = saved t p := by
  obtain ⟨h, r, back, kind, pair, look, rfl⟩ := cut
  obtain ⟨back', get, _, written⟩ := StoreProof.packet_store_ops.get_mut t packet.id store
  obtain ⟨entry, rfl⟩ := Prod.mk.inj (same (look.symm.trans get))
  have here : StoreProof.entryOf r = e := by
    simp only [StoreProof.specOf, ← entry, Option.map_some, Option.some.injEq] at stored
    exact stored
  subst here
  have is : r.descriptor = packet := is
  have shape : reshaped net link packet (some size) =
      { packet with size_bytes := size, kind := .RoceTrimmed (QueueRecord.cutHeader h (lastHop net link packet)) } := by
    simp only [reshaped, kind]
  obtain ⟨inv, view⟩ := written (TrimProof.cut r h (lastHop net link packet) size) (by simp only [TrimProof.cut, is]) (by rw [← entry]; simp)
  refine ⟨⟨⟨h, _, kind, shape⟩, selective_pair pair⟩, inv, ?_, ?_, fun p ne => ?_⟩
  · funext p
    simp only [StoreProof.specOf, view, StoreSpec.Map.put]
    split
    · rw [Option.map_some, shape]
      subst is
      rfl
    · rfl
  · have now : saved (back (some (TrimProof.cut r h (lastHop net link packet) size))) packet.id.val = (TrimProof.cut r h (lastHop net link packet) size).before_trim := by
      unfold saved; rw [view]; simp only [StoreSpec.Map.put, ite_true, Option.map_some, Option.getD_some]
    have was : saved t packet.id.val = r.before_trim := by simp only [saved, ← entry, Option.map_some, Option.getD_some]
    rw [now, was]
    simp only [TrimProof.cut, bne_iff_ne]
    by_cases none' : r.transmitters = 0#u64
    · rw [ite_eq_right (not_not.mpr none'), ite_eq_left (show (StoreProof.entryOf r).resident.transmitters = 0 from congrArg UScalar.val none')]
    · rw [ite_eq_left none', ite_eq_right (by
        intro zero
        exact none' (UScalar.eq_of_val_eq zero)), is]
  · simp only [saved, view, StoreSpec.Map.put, ne, ite_false]

/-- A decision that does not mark leaves the packets. -/
theorem unmarked_logged {x y : Rust} {node : event.NodeId} {a : event.Event} {packet : image.PacketDescriptor} {kept : Bool}
    (run : scalar.record.decided sink x node a packet kept false = ok (.Ok (), y)) : Logged x y := by
  unfold scalar.record.decided at run
  obtain ⟨_, _, run⟩ := bound run
  exact logged run

/-! ## The waiting packets around the high FIFO -/

/-- A packet that joins behind the high FIFO joins the data queue. -/
theorem drop_insert_low {T : Type} (v : T) (i : Nat) : ∀ (h : Nat) (xs : List T), h ≤ xs.length →
    (xs.insertIdx (h + i) v).drop h = (xs.drop h).insertIdx i v
  | 0, _, _ => by simp
  | h + 1, [], fits => absurd fits (by simp)
  | h + 1, x :: xs, fits => by
    rw [Nat.add_right_comm, List.insertIdx_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    exact drop_insert_low v i h xs (by simpa using fits)

/-- A packet that joins at the end of the high FIFO leaves the data queue. -/
theorem drop_insert_high {T : Type} (v : T) : ∀ (h : Nat) (xs : List T), h ≤ xs.length →
    (xs.insertIdx h v).drop (h + 1) = xs.drop h
  | 0, _, _ => by simp
  | h + 1, [], fits => absurd fits (by simp)
  | h + 1, x :: xs, fits => by
    rw [List.insertIdx_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    exact drop_insert_high v h xs (by simpa using fits)

theorem insert_end {T : Type} (v : T) (ys : List T) : ∀ xs : List T, (xs ++ ys).insertIdx xs.length v = xs ++ v :: ys
  | [] => rfl
  | x :: xs => by rw [List.length_cons, List.cons_append, List.insertIdx_succ_cons, insert_end v ys xs]; rfl

theorem insert_behind {T : Type} (v : T) (i : Nat) (ys : List T) : ∀ xs : List T, (xs ++ ys).insertIdx (xs.length + i) v = xs ++ ys.insertIdx i v
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, Nat.add_right_comm, List.cons_append, List.insertIdx_succ_cons, insert_behind v i ys xs]; rfl

/-- The specification decides on the count of the data queue. -/
theorem decides_shipped {x : Rust} {kept : Kept} {q : image.SwitchQueueState}
    (queues : kept.queues = [erase q]) (net : kept.net = x.image) {b count : U64}
    {packet : image.PacketDescriptor} {a : Raw} (index : Usize) (size : count.val = q.queue.contents.length) :
    decidesAt index.val kept (erase q) b
        (behind kept (seenIn x ((waitingPackets q).map (·.val)))).length packet a =
      QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed a (UScalar.cast .U64 index) := by
  rw [behind_seen queues, seenIn_length, List.length_map, ← size]
  unfold decidesAt QueueRole.decision
  rw [net, slot_back]
  rfl

/-- `Bare` and `Steady` only look at the policies of the queue. -/
theorem bare_after {HPCC : Bool} {kept kept' : Kept} {q q' : image.SwitchQueueState} (one : kept.queues = [erase q])
    (one' : kept'.queues = [erase q']) (pfc : pfcOf q'.pfc = pfcOf q.pfc) (credit : creditOf q'.pfc = creditOf q.pfc)
    (int : intOf q'.pfc = intOf q.pfc) (trims : trimOf q'.pfc ≠ none → trimOf q.pfc ≠ none) (policy : q'.drop_mark = q.drop_mark)
    (stamps : ∀ wfq, q'.scheduler = .WeightedFairQueue wfq → ∃ wfq, q.scheduler = .WeightedFairQueue wfq)
    (order : kept'.order = kept.order) (good : Bare kept ∧ Steady HPCC kept) : Bare kept' ∧ Steady HPCC kept' := by
  obtain ⟨a, b, c⟩ := good.1 _ one
  obtain ⟨d, f, g⟩ := good.2 _ one
  simp only [erase, pfcOf_unrecorded, creditOf_unrecorded] at a b
  constructor
  · intro r eq
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    simp only [erase, pfcOf_unrecorded, creditOf_unrecorded]
    exact ⟨pfc.trans a, credit.trans b, order.trans c⟩
  · intro r eq
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    refine ⟨by simpa only [erase, policy] using d, ?_, fun some' wfq kind => ?_⟩
    · have f := telemetric_unrecorded.mp f
      exact telemetric_unrecorded.mpr fun off => int.trans (f off)
    · obtain ⟨wfq', kind'⟩ := stamps wfq kind
      refine g ?_ wfq' kind'
      simp only [erase, trimOf_unrecorded, ne_eq, Option.map_eq_none_iff] at some' ⊢
      exact trims some'

theorem maybe_ramped {full : Bool} {x y : Rust} {parent : event.Event} {a b : Usize} {bytes : U64}
    {packet : image.PacketDescriptor} {choice : Option scalar.QueueAdmissionAction}
    (run : (if full = true then scalar.switch.TransitionState.observe_ramp x parent a b bytes packet choice else ok x) =
      ok y) : Traced x y := by
  split at run
  · exact ramped run
  · cases same run; exact .refl _

end DispatchProof.SwitchArrive
