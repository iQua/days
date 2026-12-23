import Proof.Dispatch.OnSpec.SwitchService

/-! # A packet arrives at a switch queue

TailDrop or ECN decides on the packet, and a packet that stays takes the place that the discipline gives it. The row is
for ports without link control. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly

/-- **The place of a new packet, and the queue with it.** Static priority puts it after the packets of its class and of
    the higher ones. WFQ stamps it and puts it after the packets with a finish tag that is not larger, which is the arrival
    of the WFQ specification. The other disciplines put it last. -/
def Placed (net : image.SimulationImage) (q after : image.SwitchQueueState) (waiting : List Seen)
    (packet : image.PacketDescriptor) (now : U64) (place : Nat) : Prop :=
  match q.scheduler with
  | .StaticPriority table => place = SpSpec.rank (levelOf table) (descriptors waiting) packet ∧ after = q
  | .WeightedFairQueue wfq => ∃ out start finish, after = { q with scheduler := .WeightedFairQueue out } ∧
      let ids := (descriptors waiting).map fun d => d.id.val
      WfqSpec.enqueue { WfqProof.port Library.tag wfq [] none with waiting := ids } (rateOf net q.egress_link).val now.val
          (WfqProof.packet packet) =
        .ok ({ WfqProof.port Library.tag out [] none with waiting := ids.insertIdx place packet.id.val }, start, finish)
  | _ => place = waiting.length ∧ after = q

/-- **What a switch queue does with a packet.** `decide` is the specification of TailDrop and ECN, with the variate of
    this packet at this LP. `bytes` is the byte counter of the queue. No other state of the port changes, except that the
    packet brings its telemetry record. -/
def SwitchTakes (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q time packet v bytes arrived act, kept.queues = [q] ∧ content a.payload.val a.target.val = some (time, packet) ∧
    kept.bytes = some v ∧ v.val[0]? = some bytes ∧ arrived.val = kept.arrived.val + 1 ∧
    (QueueRole.policyOf q.drop_mark q.queue_capacity_packets).decide waiting.length bytes.val (QueueRole.packetOf packet)
      (QueueSpec.variate kept.net.seed.val a.target.val 0 a.payload.val) = some act ∧
    if QueueSpec.kept act = true then ∃ place after charged record, Placed kept.net q after waiting packet a.key.time_ns place ∧
      charged.val = bytes.val + packet.size_bytes.val ∧
      res.nextState.serviceQueue = input.serviceQueue.insertIdx place a.payload.val ∧
      (a.payload.val ∈ res.nextState.marked ↔ mark = true ∨ act = .mark) ∧
      res.nextState.privateState.rest =
        { kept with queues := [after], arrived := arrived, bytes := some (v.set 0#usize charged)
                    records := brought kept.records a.payload.val record }
    else ∃ dropped, dropped.val = kept.dropped.val + 1 ∧ res.nextState.serviceQueue = input.serviceQueue ∧
      res.nextState.privateState.rest = { kept with arrived := arrived, dropped := dropped }

/-- The WFQ specification of an arrival, with any packets waiting. -/
theorem enqueue_waiting {before after : WfqSpec.Port} {rate now : Nat} {x : LeanGuard.Days.Semantics.Packet} {start finish : Rat}
    (run : WfqSpec.enqueue before rate now x = .ok (after, start, finish)) (ids : List Nat) :
    WfqSpec.enqueue { before with waiting := ids } rate now x =
      .ok ({ after with waiting := ids.insertIdx (WfqSpec.rank before.tags ids finish) x.id }, start, finish) := by
  simp only [WfqSpec.enqueue, Bind.bind, Except.bind, Pure.pure, Except.pure] at run ⊢
  split at run
  · cases run
  · rename_i r _
    obtain ⟨clock, s, f⟩ := r
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Except.ok.injEq, Prod.mk.injEq] using run
    rfl

/-- The place and the queue of the shipped code are those of the discipline. -/
theorem placed {kept : SwitchArm.Kept} {q after : image.SwitchQueueState} {waiting : List Seen} {packet : image.PacketDescriptor}
    {now : U64} {node : event.NodeId} {place : Nat} (one : kept.queues = [q])
    (valid : ∀ wfq, wfqOf kept = some wfq → WfqProof.Valid wfq)
    (joins : joined kept.net q waiting packet now node = some (place, after)) : Placed kept.net q after waiting packet now place := by
  unfold SwitchArrive.joined at joins
  unfold Placed
  cases kind : q.scheduler with
  | StaticPriority table =>
    simp only [kind, Option.some.injEq, Prod.mk.injEq] at joins ⊢
    exact ⟨joins.1.symm, joins.2.symm⟩
  | WeightedFairQueue wfq =>
    simp only [kind] at joins ⊢
    split at joins
    · rename_i done out q' run
      cases done
      simp only [Option.some.injEq, Prod.mk.injEq] at joins
      obtain ⟨rfl, rfl⟩ := joins
      have run : stamp wfq ⟨[], 0⟩ packet now (rateOf kept.net q.egress_link) node = ok (.Ok (), out, q') := by
        unfold ControlFrame.result at run
        cases ran : stamp wfq ⟨[], 0⟩ packet now (rateOf kept.net q.egress_link) node with
        | ret _ => rw [ran] at run; cases run; rfl
        | _ => rw [ran] at run; cases run
      have good := valid wfq (by simp only [wfqOf, one, kind])
      obtain ⟨fresh, onTime, room, _⟩ := stamped good run
      obtain ⟨out', q1, start, finish, ran, _, spec, tagged⟩ := WfqProof.enqueue_refines Rational.exact Library.table good now
        (rateOf kept.net q.egress_link) node none onTime room line (Library.deque ⟨[], 0⟩ (by simp)) (by simp)
        (by simp [WfqSpec.Ordered]) fresh
      cases same (run.symm.trans ran)
      refine ⟨out, start, finish, rfl, ?_⟩
      unfold tagRank
      rw [tagged.tag, Option.getD_some]
      exact enqueue_waiting spec _
    · cases joins
  | _ =>
    simp only [kind, Option.some.injEq, Prod.mk.injEq] at joins ⊢
    exact ⟨joins.1.symm, joins.2.symm⟩

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

theorem sum_of {x y z : U64} (add : U64.checked_add x y = some z) : z.val = x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  rw [add] at this
  exact this.2.1

section
variable {p : Private (Role HostArm.Kept .switch)} {queue : List Nat} {busy : Option Nat} {marks : List Nat}
  {l : Landing (Role HostArm.Kept .switch)} {q : image.SwitchQueueState}

/-- **A packet that is no pause frame at a PFC port and no credit return at a credited port joins the queue.** -/
theorem joining (one : p.rest.queues = [q])
    (frame : ∀ time packet, r.values.content a.payload.val a.target.val = some (time, packet) → ∀ header, packet.kind = .Pfc header →
      pfcOf q.pfc = none)
    (credit : ∀ time packet, r.values.content a.payload.val a.target.val = some (time, packet) → ∀ header, packet.kind = .CreditReturn header →
      creditOf q.pfc = none)
    (does : landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried .switch ⟨p, queue, busy.toList, marks⟩ a seq = some l) :
    ∃ l0, queueing (HostArm.pathsOf r.values.chosen) p.rest p.wake busy.toList.isEmpty p.waiting
      (r.values.content a.payload.val a.target.val) a seq = some l0 ∧
        l0.bring a.payload.val (r.values.carried a.payload.val a.target.val) = l := by
  change (match (r.values.content a.payload.val a.target.val).map fun c => c.2.kind with
    | some (RustTime.image.PacketKind.Pfc _) => pauses r.values.content .switch _ a seq
    | some (RustTime.image.PacketKind.CreditReturn _) => repays r.values.content .switch _ a seq
    | _ => (queueing _ p.rest p.wake busy.toList.isEmpty p.waiting (r.values.content a.payload.val a.target.val) a seq).map
          (·.bring a.payload.val (r.values.carried a.payload.val a.target.val))) = some l at does
  split at does
  · rename_i header kind
    obtain ⟨⟨time, packet⟩, came, kind⟩ := Option.map_eq_some_iff.mp kind
    have kind : packet.kind = _ := kind
    simp only [pauses, came, one, kind, frame _ _ came _ kind] at does
    cases does
  · rename_i header kind
    obtain ⟨⟨time, packet⟩, came, kind⟩ := Option.map_eq_some_iff.mp kind
    have kind : packet.kind = _ := kind
    simp only [repays, came, one, kind, repay, credit _ _ came _ kind, Option.bind_none, ite_self] at does
    cases does
  · exact Option.map_eq_some_iff.mp does

/-- The CE bit of the arriving packet after a step that queues it. -/
theorem marks_of {marked : Bool} {l : Landing (Role HostArm.Kept .switch)} {place : Nat} (absent : a.payload.val ∉ queue ++ busy.toList)
    (valid : LocalMarksValid r.image (⟨p, queue, busy.toList, marks⟩ : RoleState Rows .switch)) (joins : l.place = some place)
    (bit : l.mark = marked)
    (mem : ∀ {u}, u ∈ l.queue a queue ↔ (l.place.isSome = true ∧ u = a.payload.val) ∨ u ∈ queue) :
    a.payload.val ∈ (landed (R := Role HostArm.Kept) (n := ⟨id, .switch, slot⟩) r.image a mark seq.val p queue busy marks l).nextState.marked ↔
      mark = true ∨ marked = true := by
  have fresh : a.payload.val ∉ marks := fun mem => absent (valid.2 _ mem).1
  refine (Lands.Call.mem_marks (R := Role HostArm.Kept) (n := ⟨id, .switch, slot⟩)).trans
    ((or_congr (and_congr mem Landing.bit_iff) Iff.rfl).trans ?_)
  simp only [fresh, joins, bit, Option.isSome_some, and_false, or_false, false_or, true_and, true_or]

end

/-- **Each packet at a plain switch port is a step of the queue policy and of the discipline.** -/
theorem switch_takes (port : OnSpec.Port a.key.time_ns.val input) (plain : Plain r.HPCC input.privateState.rest)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwitchTakes r.values.content a mark input res := by
  obtain ⟨credit, pfc, telemetry⟩ := plain
  obtain ⟨⟨q0, one⟩, clock, _, _⟩ := port
  obtain ⟨p, q, busy, marks, l, call⟩ := call
  have absent := call.absent
  have valid := call.valid
  rw [call.result]
  obtain rfl := call.read
  have one : p.rest.queues = [q0] := one
  have repaid : creditOf q0.pfc = none := by simpa only [onCredit, one, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using credit
  have unpaused : pfcOf q0.pfc = none := by
    simpa only [SwitchReady.paused, one, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using pfc
  obtain ⟨l, arrive, rfl⟩ := joining one (fun _ _ _ _ _ => unpaused) (fun _ _ _ _ _ => repaid) call.does
  have plain (via) : queueing via p.rest = arrival p.rest := by
    unfold queueing; rw [show onCredit p.rest = false from credit, show SwitchReady.paused p.rest = false from pfc]; rfl
  rw [plain] at arrive
  unfold arrival at arrive
  rw [one] at arrive
  split at arrive
  rotate_left
  · cases arrive
  rename_i q1 v time packet eq bytes came
  obtain rfl := List.singleton_inj.mp eq
  split at arrive
  rotate_left
  · cases arrive
  rename_i held arrived first count
  split at arrive
  · cases arrive
  rename_i act decided
  refine ⟨q0, time, packet, v, held, arrived, act, one, came, bytes, first, sum_of count, decided, ?_⟩
  split at arrive
  · rename_i kept
    rw [ite_eq_left kept]
    split at arrive
    rotate_left
    · cases arrive
    rename_i place after charged joins charge
    obtain rfl := Option.some.inj arrive
    refine ⟨place, after, charged, r.values.carried a.payload.val a.target.val, placed one clock.valid joins, sum_of charge, rfl, ?_, rfl⟩
    refine (marks_of (marked := decide (act = .mark)) absent valid rfl rfl call.mem).trans ?_
    simp only [decide_eq_true_eq]
  · rename_i dropped
    rw [ite_eq_right dropped]
    obtain ⟨dropped, count, rfl⟩ := Option.map_eq_some_iff.mp arrive
    refine ⟨dropped, sum_of count, rfl, ?_⟩
    simp only [← one]
    rfl

end DispatchProof.OnSpec
