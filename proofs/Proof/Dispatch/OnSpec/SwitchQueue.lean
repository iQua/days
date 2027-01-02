import Proof.Dispatch.OnSpec.SwitchService

/-! # A packet arrives at a switch queue

A trimming port puts headers and feedback into the high FIFO. TailDrop or ECN decides on data only.
A selective packet that would drop may join the high FIFO as a header. The row covers ports without link control. -/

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

/-- A high packet keeps its incoming mark. Only data can be marked on entry and charged to the data counter. -/
def AtQueue (a : Raw) (mark : Bool) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch)
    (q : image.SwitchQueueState) (time : Option Nat) (packet : image.PacketDescriptor) (v : alloc.vec.Vec U64)
    (bytes arrived : U64) (out : Gate) : Prop :=
  let kept := input.privateState.rest
  let line := behind kept input.privateState.waiting
  let high := SwitchArm.headers kept
  match out with
  | .high port cut => ∃ record : SideRecords,
      res.nextState.serviceQueue = input.serviceQueue.insertIdx high a.payload.val ∧
      res.nextState.privateState.waiting = input.privateState.waiting.insertIdx high
        (some (time, { reshaped kept.net q.egress_link packet cut with ecn_marked := false })) ∧
      (a.payload.val ∈ res.nextState.marked ↔ mark = true) ∧
      res.nextState.privateState.rest =
        { kept with queues := [{ q with pfc := withPort q.pfc port }], arrived := arrived
                    records := brought kept.records a.payload.val record.1, options := brought kept.options a.payload.val record.2 }
  | .low act =>
    if QueueSpec.kept act = true then ∃ place after charged, ∃ record : SideRecords,
      Placed kept.net q after line packet a.key.time_ns place ∧
      charged.val = bytes.val + packet.size_bytes.val ∧
      res.nextState.serviceQueue = input.serviceQueue.insertIdx (high + place) a.payload.val ∧
      (a.payload.val ∈ res.nextState.marked ↔ mark = true ∨ act = .mark) ∧
      res.nextState.privateState.rest =
        { kept with queues := [after], arrived := arrived, bytes := some (v.set 0#usize charged)
                    records := brought kept.records a.payload.val record.1, options := brought kept.options a.payload.val record.2 }
    else ∃ dropped, dropped.val = kept.dropped.val + 1 ∧ res.nextState.serviceQueue = input.serviceQueue ∧
      res.nextState.privateState.rest = { kept with arrived := arrived, dropped := dropped }

/-- The event carries the mark separately from the descriptor. Only selective RoCE data can be cut. -/
def trimPacket (net : image.SimulationImage) (packet : image.PacketDescriptor) (mark : Bool) : TrimSpec.Packet :=
  ⟨packet.id.val, packet.size_bytes.val,
    if EcnProof.data packet.kind then .data (SwitchArrive.selective net packet)
    else match packet.kind with
      | .RoceTrimmed h => .trimmed h.last_hop
      | _ => .control, mark⟩

/-- A header and control bypass the data decision. The data policy reads the size and capability, independently
    of the incoming mark. -/
private theorem tells {j : Nat} {kept : SwitchArm.Kept} {q : image.SwitchQueueState} {bytes : U64} {n : Nat}
    {packet : image.PacketDescriptor} {a : Raw} {ask : trim.TrimArrival} {p : TrimSpec.Port} (mark : Bool)
    (asks : SwitchArrive.asked kept.net (decidesAt j kept q bytes n packet a) packet = some ask)
    (length : p.data.length = n) (depth : TrimSpec.bytesOf p.data = bytes.val) :
    TrimProof.Tells (QueueRole.policyOf q.drop_mark q.queue_capacity_packets)
      (QueueSpec.variate kept.net.seed.val a.target.val j a.payload.val) p (QueueRole.markPoint q.drop_mark)
      (trimPacket kept.net packet mark) ask := by
  unfold SwitchArrive.asked at asks
  split at asks
  · rename_i data
    obtain ⟨act, decision, rfl⟩ := Option.map_eq_some_iff.mp asks
    refine ⟨SwitchArrive.selective kept.net packet, act, by simp [trimPacket, data], ?_, rfl, fun h => by simp [h]⟩
    rw [length, depth]
    unfold decidesAt at decision
    cases rule : q.drop_mark <;>
      simpa [rule, QueueRole.onEntry, QueueRole.packetOf, QueueRole.markPoint, QueueRole.policyOf,
        QueueSpec.Policy.decide, trimPacket, TrimSpec.Packet.asData, data] using decision
  · rename_i control
    obtain rfl := Option.some.inj asks
    simp only [trimPacket, ite_eq_right control]
    cases packet.kind <;> first | exact ⟨_, rfl⟩ | rfl

/-- The same outcome determines the port update and the position in the two classes. For each matching port
    the high FIFO, its bytes and its trim count follow the specification while the count fits in a word. -/
def AdmissionAt (j : Nat) (kept : SwitchArm.Kept) (q : image.SwitchQueueState) (bytes : U64) (n : Nat)
    (packet : image.PacketDescriptor) (a : Raw) (mark : Bool) (out : Gate) : Prop :=
  let decision := decidesAt j kept q bytes n packet a
  SwitchArrive.gate kept.net q decision packet = some out ∧
  match trimOf q.pfc with
  | none => ∃ act, decision = some act ∧ out = .low act
  | some port => ∃ ask result next, SwitchArrive.asked kept.net decision packet = some ask ∧
      trim.arrive port packet.id packet.size_bytes ask = ok (result, next) ∧ out = gateOf next result ∧
      ∀ p : TrimSpec.Port, TrimProof.Holds port p → p.data.length = n → TrimSpec.bytesOf p.data = bytes.val →
        p.trimmed + 1 < 2 ^ 64 →
        let cfg := TrimProof.configOf port.config
        let last := lastHop kept.net q.egress_link packet
        let x := trimPacket kept.net packet mark
        let after := TrimProof.after cfg last p x result
        TrimSpec.arrive cfg (QueueRole.policyOf q.drop_mark q.queue_capacity_packets) last
            (QueueSpec.variate kept.net.seed.val a.target.val j a.payload.val) p x (QueueRole.markPoint q.drop_mark) =
          some after ∧ TrimProof.Holds next after.1 ∧ next.config = port.config ∧
          ∀ size, result = .Trimmed size → size.val = (TrimSpec.trim cfg last x).bytes

/-- The decision that the arriving packet sees is the decision of the two classes of the port. -/
theorem admission_at {j : Nat} {kept : SwitchArm.Kept} {q : image.SwitchQueueState} {bytes : U64} {n : Nat}
    {packet : image.PacketDescriptor} {a : Raw} {out : Gate} (mark : Bool)
    (decided : SwitchArrive.gate kept.net q (decidesAt j kept q bytes n packet a) packet = some out) :
    AdmissionAt j kept q bytes n packet a mark out := by
  refine ⟨decided, ?_⟩
  unfold SwitchArrive.gate at decided
  cases which : trimOf q.pfc with
  | none =>
    rw [which] at decided
    obtain ⟨act, decision, rfl⟩ := Option.map_eq_some_iff.mp decided
    exact ⟨act, decision, rfl⟩
  | some port =>
    rw [which] at decided
    obtain ⟨ask, asks, decided⟩ := Option.bind_eq_some_iff.mp decided
    obtain ⟨⟨result, next⟩, step, rfl⟩ := Option.map_eq_some_iff.mp decided
    have run := SwitchReady.result_some step
    refine ⟨ask, result, next, asks, run, rfl, fun p held length depth room => ?_⟩
    obtain ⟨_, _, ran, spec⟩ := TrimProof.arrive_refines _ _ (lastHop kept.net q.egress_link packet) _ _
      port p _ packet.id packet.size_bytes ask rfl held rfl rfl (tells mark asks length depth) room
    cases same (run.symm.trans ran)
    exact spec

abbrev Admission := AdmissionAt 0

theorem admission {kept : SwitchArm.Kept} {q : image.SwitchQueueState} {bytes : U64} {n : Nat}
    {packet : image.PacketDescriptor} {a : Raw} {out : Gate} (mark : Bool)
    (decided : SwitchArrive.gate kept.net q (decides kept q bytes n packet a) packet = some out) :
    Admission kept q bytes n packet a mark out := by
  exact admission_at mark decided

/-- The data decision reads only the data class, disabling CE on entry for a departure ramp.
    The trimming gate may instead keep a header or drop a packet at the high limit. -/
def SwitchTakesAt (j : Nat) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let line := behind kept input.privateState.waiting
  ∃ q time packet v bytes arrived out, kept.queues = [q] ∧ content a.payload.val a.target.val = some (time, packet) ∧
    kept.bytes = some v ∧ v.val[0]? = some bytes ∧ arrived.val = kept.arrived.val + 1 ∧
    AdmissionAt j kept q bytes line.length packet a mark out ∧
    AtQueue a mark input res q time packet v bytes arrived out

abbrev SwitchTakes := SwitchTakesAt 0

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
variable {p : Private (Role HostArm.Kept .switch)} {queue : List Nat} {busy : List Nat} {marks : List Nat}
  {l : Landing (Role HostArm.Kept .switch)} {q : image.SwitchQueueState}

/-- **A packet that is no pause frame at a PFC port and no credit return at a credited port joins the queue.** -/
theorem joining (one : p.rest.queues = [q])
    (frame : ∀ time packet, r.values.content a.payload.val a.target.val = some (time, packet) → ∀ header, packet.kind = .Pfc header →
      pfcOf q.pfc = none)
    (credit : ∀ time packet, r.values.content a.payload.val a.target.val = some (time, packet) → ∀ header, packet.kind = .CreditReturn header →
      creditOf q.pfc = none)
    (does : landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried .switch ⟨p, queue, busy, marks⟩ a seq = some l) :
    ∃ l0, queueing (HostArm.pathsOf r.values.chosen) p.rest p.wake busy.isEmpty p.waiting
      (r.values.content a.payload.val a.target.val) a seq = some l0 ∧
        l0.bring a.payload.val (r.values.carried a.payload.val a.target.val) = l := by
  change (match (r.values.content a.payload.val a.target.val).map fun c => c.2.kind with
    | some (RustTime.image.PacketKind.Pfc _) => pauses r.values.content .switch _ a seq
    | some (RustTime.image.PacketKind.CreditReturn _) => repays r.values.content .switch _ a seq
    | _ => (queueing _ p.rest p.wake busy.isEmpty p.waiting (r.values.content a.payload.val a.target.val) a seq).map
          (·.bring a.payload.val (r.values.carried a.payload.val a.target.val))) = some l at does
  split at does
  · rename_i header kind
    obtain ⟨⟨time, packet⟩, came, kind⟩ := Option.map_eq_some_iff.mp kind
    have kind : packet.kind = _ := kind
    simp only [pauses, pauseOn, came, one, kind, frame _ _ came _ kind] at does
    cases does
  · rename_i header kind
    obtain ⟨⟨time, packet⟩, came, kind⟩ := Option.map_eq_some_iff.mp kind
    have kind : packet.kind = _ := kind
    simp only [repays, came, one, kind, repay, credit _ _ came _ kind, Option.bind_none, ite_self] at does
    cases does
  · exact Option.map_eq_some_iff.mp does

/-- The CE bit of the arriving packet after a step that queues it. -/
theorem marks_of {marked : Bool} {l : Landing (Role HostArm.Kept .switch)} {place : Nat} (absent : a.payload.val ∉ queue ++ busy)
    (valid : LocalMarksValid r.image (⟨p, queue, busy, marks⟩ : RoleState Rows .switch)) (joins : l.place = some place)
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
  unfold arrival arrivalAt at arrive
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
  dsimp only at arrive
  split at arrive
  · cases arrive
  · rename_i port cut decided
    obtain rfl := Option.some.inj arrive
    refine ⟨q0, time, packet, v, held, arrived, .high port cut, one, came, bytes, first, sum_of count, admission mark decided,
      r.values.carried a.payload.val a.target.val, rfl, rfl, ?_, rfl⟩
    simpa only [Bool.false_eq_true, or_false] using marks_of (marked := false) absent valid rfl rfl call.mem
  rename_i act decided
  refine ⟨q0, time, packet, v, held, arrived, .low act, one, came, bytes, first, sum_of count, admission mark decided, ?_⟩
  simp only [AtQueue]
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

/-- An arrival preserves the pause monitor, even when a SACK port also trims. -/
theorem SwitchTakes.pfc {content} (step : SwitchTakes content a mark input res) :
    res.nextState.privateState.rest.net = input.privateState.rest.net ∧
    ∀ q', res.nextState.privateState.rest.queues = [q'] →
      ∃ q, input.privateState.rest.queues = [q] ∧ pfcOf q'.pfc = pfcOf q.pfc := by
  obtain ⟨q, _, _, _, _, _, out, one, _, _, _, _, _, result⟩ := step
  cases out with
  | high port cut =>
    obtain ⟨_, _, _, _, eq⟩ := result
    rw [eq]
    refine ⟨rfl, fun q' single => ⟨q, one, ?_⟩⟩
    obtain rfl := List.singleton_inj.mp single
    exact pfcOf_withPort ..
  | low act =>
    simp only [AtQueue] at result
    split at result
    · obtain ⟨_, after, _, _, how, _, _, _, eq⟩ := result
      rw [eq]
      refine ⟨rfl, fun q' single => ⟨q, one, ?_⟩⟩
      obtain rfl := List.singleton_inj.mp single
      unfold Placed at how
      split at how <;> first
        | rw [how.2]
        | (obtain ⟨_, _, _, rfl, _⟩ := how; rfl)
    · obtain ⟨_, _, _, eq⟩ := result
      rw [eq]
      exact ⟨rfl, fun q' single => ⟨q', single, rfl⟩⟩

end DispatchProof.OnSpec
