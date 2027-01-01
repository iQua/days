import Proof.Dispatch.SwitchLanding
import Proof.Dispatch.ArrivalRecord
import Proof.Dispatch.TrimStep
import Proof.Dispatch.SwitchLeave
import Proof.Queue.High
import Proof.Queue.Arrival
import Proof.Dispatch.SwitchOrder
import Proof.Sp.Rank

/-! # What an arrival at a switch does to the real state, without link control

`queued_arrival` (`executor/src/scalar/switch.rs`) finds the port, takes the queue's
decision, records it, and either publishes the ready event or ends the packet. `Admitted`
states what one successful call does at a port without PFC and credits. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady

/-! ## The records -/

/-- `y` is `x` after records: the observation fields, the arrival rows and the ECN rows. -/
def Logged (x y : Rust) : Prop :=
  ∃ arrivals aqm, Recorded { x with arrivals := arrivals, aqm_transitions := aqm } y

theorem Logged.of {x y : Rust} (h : Recorded x y) : Logged x y := ⟨x.arrivals, x.aqm_transitions, h⟩

theorem Logged.refl (x : Rust) : Logged x x := .of (.refl x)

theorem Logged.trans {x y z : Rust} (a : Logged x y) (b : Logged y z) : Logged x z := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := a
  obtain ⟨_, _, _, _, _, _, rfl⟩ := b
  exact ⟨_, _, _, _, _, _, rfl⟩

/-- A trace row of a queue or of a PFC threshold: the records of the packets stay. -/
def Traced (x y : Rust) : Prop := Logged x y ∧ ledger y = ledger x

theorem Traced.refl (x : Rust) : Traced x x := ⟨.refl x, rfl⟩

theorem Traced.trans {x y z : Rust} (a : Traced x y) (b : Traced y z) : Traced x z :=
  ⟨a.1.trans b.1, b.2.trans a.2⟩

/-- **The record of a decision** is what `Touched` asks for. The steps before and after it leave
    the records. -/
theorem noted {x x' y y' : Rust} {node : event.NodeId} {a : event.Event} {packet : image.PacketDescriptor}
    {kept mark : Bool} {l : Landing Kept} (goes : (factsOf packet).travels) (whole : l.shortened = none)
    (run : scalar.record.decided sink x' node a packet kept mark = ok (.Ok (), y')) (before : ledger x' = ledger x)
    (after : ledger y = ledger y') (joins : kept = l.place.isSome) (bit : mark = l.mark) :
    Completion.Wrote (l.notes a packet) x y := by
  have one := (decided_wrote run).frame before after
  have shape : l.notes a packet = [.arrived { packet with ecn_marked := packet.ecn_marked || l.mark } a.key l.ends] := by
    change (HostArm.kindOf packet.kind).deliveryLane = some .service at goes
    unfold Landing.notes
    cases k : HostArm.kindOf packet.kind <;> rw [k] at goes <;> first | (rw [whole]; done) | cases goes
  rw [shape, Landing.ends, ← joins, ← bit]
  cases mark
  · simpa [QueueRecord.dispOfKept] using one
  · simpa [QueueRecord.dispOfKept] using one

private theorem arrived {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {key : event.EventKey} {disposition : scalar.ArrivalDisposition}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.arrived sink x node packet key disposition = ok (status, y)) : Logged x y := by
  unfold scalar.record.arrived at run
  obtain ⟨z, push, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.arrived] at push
  obtain ⟨rows, _, push⟩ := bound push
  cases same push
  have first : Logged x { x with arrivals := rows } := ⟨rows, x.aqm_transitions, .refl _⟩
  cases disposition with
  | Admitted =>
    obtain ⟨⟨r, w⟩, log, run⟩ := bound run
    have log := (enqueued log).recorded
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Continue _ => cases same run; exact first.trans (.of log)
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact first.trans (.of log)
  | Dropped => cases same run; exact first
  | Delivered => cases same run; exact first
  | Feedback => cases same run; exact first
  | Trimmed => cases same run; exact first

theorem logged {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {key : event.EventKey} {disposition : scalar.ArrivalDisposition}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.arrival sink x node packet key disposition = ok (status, y)) : Logged x y := by
  obtain ⟨w, head, rfl | ⟨_, last⟩⟩ := arrival_recorded run
  · exact .of head
  · exact (Logged.of head).trans (arrived last)

/-- **Recording a decision** writes observations, and the CE bit of a marked packet. -/
theorem decided {x y : Rust} {node : event.NodeId} {parent : event.Event} {packet : image.PacketDescriptor}
    {kept mark : Bool} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.record.decided sink x node parent packet kept mark = ok (.Ok (), y)) :
    ∃ ps, Logged { x with packets := ps } y ∧ StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreProof.specOf StoreProof.storeView ps = marking (packets x) parent.payload.val mark ∧ saved ps = saved x.packets := by
  unfold scalar.record.decided at run
  cases mark with
  | false =>
    obtain ⟨disposition, _, run⟩ := bound run
    refine ⟨x.packets, logged run, store, ?_, rfl⟩
    funext q
    unfold marking
    split
    · simp only [Bool.or_false]; simp
    · rfl
  | true =>
    simp only [ite_true] at run
    obtain ⟨⟨r, z⟩, note, run⟩ := bound run
    unfold scalar.record.marked at note
    obtain ⟨⟨o, back⟩, look, note⟩ := bound note
    simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.resident] at look
    obtain ⟨⟨o', back'⟩, get, look⟩ := bound look
    cases same look
    obtain ⟨back, get', absent, written⟩ := StoreProof.packet_store_ops.get_mut x.packets parent.payload store
    cases same (get.symm.trans get')
    cases entry : StoreProof.storeView x.packets parent.payload.val with
    | none => simp only [entry] at note; cases same note; stopped run
    | some e =>
    simp only [entry] at note
    cases same note
    kept run
    obtain ⟨disposition, _, run⟩ := bound run
    have key : e.descriptor.id = parent.payload :=
      UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ store _ _ entry)
    obtain ⟨inv, view⟩ := written { e with descriptor := { e.descriptor with ecn_marked := true } } key
      (by simp [entry])
    refine ⟨_, logged run, inv, ?_, saved_put view (by simp [saved, entry])⟩
    funext q
    simp only [StoreProof.specOf, view, marking, StoreSpec.Map.put]
    split
    · rename_i eq
      subst eq
      simp [packets, StoreProof.specOf, entry, StoreProof.entryOf]
    · rfl

theorem ramped {x y : Rust} {parent : event.Event} {a b : Usize} {bytes : U64} {packet : image.PacketDescriptor}
    {choice : Option scalar.QueueAdmissionAction}
    (run : scalar.switch.TransitionState.observe_ramp x parent a b bytes packet choice = ok y) : Traced x y := by
  unfold scalar.switch.TransitionState.observe_ramp at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  have rowed : ∀ {policy action}, (do
      let i ← lift (UScalar.cast .U64 b)
      let atr ← scalar.queue.aqm_record parent i bytes packet policy action
      let v ← alloc.vec.Vec.push x.aqm_transitions atr
      ok { x with aqm_transitions := v }) = ok y → Traced x y := by
    intro policy action run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨rows, _, run⟩ := bound run
    cases same run
    exact ⟨⟨x.arrivals, rows, .refl _⟩, rfl⟩
  split at run
  · cases same run; exact .refl x
  · split at run
    · cases same run; exact .refl x
    · exact rowed run
    · obtain ⟨_, _, run⟩ := bound run
      split at run
      · exact rowed run
      · cases same run; exact .refl x

/-! ## The waiting line -/

abbrev lineOps := alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting

/-- The shipped count is the length, which is a word. -/
theorem counts {q : Library.Ids} {n : U64} (run : lineOps.count q = ok n) :
    q.contents.length ≤ Usize.max ∧ n.val = q.contents.length := by
  simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting.count] at run
  obtain ⟨c, len, run⟩ := bound run
  have size : c.val = q.contents.length := by
    have spec := UScalar.tryMk_eq .Usize q.contents.length
    unfold alloc.collections.vec_deque.VecDeque.len at len
    rw [len] at spec
    simpa using spec.1
  refine ⟨by scalar_tac, ?_⟩
  simp only [RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift, bind_ok] at run
  cases same run
  exact (SpProof.widen c).trans size

/-- The queue with a count for every length that is a 64-bit word. On a 64-bit machine it
    is the shipped one. The contract of `queue::arrive` asks for it. -/
abbrev wideOps : scalar.queue.Waiting Library.Ids := { lineOps with
  count := fun q => UScalar.tryMk .U64 q.contents.length }

/-- A word that fits is made. -/
private theorem made {n : Nat} (fits : n ≤ U64.max) : ∃ w : U64, UScalar.tryMk .U64 n = ok w ∧ w.val = n := by
  have spec := UScalar.tryMk_eq .U64 n
  split at spec
  · rename_i w eq
    refine ⟨w, ?_, spec.1⟩
    cases made : UScalar.tryMk .U64 n with
    | ret v => rw [made] at eq; cases eq; rfl
    | vis e k => rw [made] at eq; cases eq
    | div => rw [made] at eq; cases eq
  · exfalso; apply spec; simp only [UScalar.inBounds]; scalar_tac
  · exact spec.elim

theorem line : QueueRole.Line wideOps (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) where
  count q short := by
    exact made short
  append q id := ⟨_, rfl, rfl⟩
  put q i id fits := ⟨_, by
    simp only [wideOps, alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting.put,
      alloc.collections.vec_deque.VecDeque.insert, fits, ite_true]; rfl, rfl⟩

/-- **The shipped arrival at a queue without a monitor**, from its success. -/
theorem arrival_plain {q q' : Library.Ids} {e : event.Event} {id seed : U64} {packet : image.PacketDescriptor}
    {flow : image.FlowDescriptor} {pol : model.DropMarkPolicy} (adm : QueueRole.Admitted pol) {cap : U64}
    {K C : Type} {lanes : scalar.pfc.order.Lane K} {ctrl : scalar.pfc.reception.Controllers C}
    {b b' : scalar.pfc.egress.Buffer K} (unordered : b.order = none)
    {link : Option event.LinkId} {busy : Option event.PayloadId} {pending pending' : Bool} {drops drops' : U64}
    {place : scalar.queue.Place} (fits : QueueRole.Place.fits place q.contents.length) {out}
    (run : scalar.queue.arrive lanes ctrl lineOps e id packet flow none pol cap seed b ⟨none, link, busy⟩
      pending drops q place none = ok (out, b', pending', drops', q')) :
    ∃ count : U64, count.val = q.contents.length ∧ q.contents.length ≤ Usize.max ∧ b'.order = none ∧
      QueueRole.Arrived e pending drops b.bytes packet.size_bytes.val link.isSome busy q.contents place
        (QueueRole.decision pol cap count b.bytes packet seed e id)
        (out, b'.bytes, pending', drops', q'.contents) := by
  have swap : ∀ n, lineOps.count q = ok n → scalar.queue.arrive lanes ctrl lineOps e id packet flow none pol cap
      seed b ⟨none, link, busy⟩ pending drops q place none = scalar.queue.arrive lanes ctrl wideOps e id packet flow none pol
      cap seed b ⟨none, link, busy⟩ pending drops q place none := by
    intro n shipped
    obtain ⟨w, wide, value⟩ := line.count q (by have := (counts shipped).1; have := (counts shipped).2; scalar_tac)
    obtain rfl : w = n := UScalar.eq_of_val_eq (value.trans (counts shipped).2.symm)
    unfold scalar.queue.arrive
    rw [show wideOps.count q = ok w from wide, show lineOps.count q = ok w from shipped]
    rfl
  have run' := run
  unfold scalar.queue.arrive at run'
  obtain ⟨n, shipped, _⟩ := bound run'
  have size := counts shipped
  rw [swap n shipped] at run
  obtain ⟨count, eq, _, _, _, _, _, ran, free, arrived⟩ := QueueRole.arrive_plain (lanes := lanes) (ctrl := ctrl) line q e id
    packet flow pol adm cap seed b unordered link busy pending drops place fits (by have := size.1; have := size.2; scalar_tac)
  cases same (run.symm.trans ran)
  exact ⟨count, eq, size.1, free, arrived⟩

/-! ## The decision -/

theorem pfc_none (HPCC : Bool) {control : Option image.SwitchLinkControl} (bare : pfcOf control = none) :
    image.SwitchLinkControl.pfc_in HPCC control = ok none ∧
      ∃ back, image.SwitchLinkControl.pfc_in_mut HPCC control = ok (none, back) ∧ back none = control := by
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;> simp [pfcOf, image.SwitchLinkControl.pfc_in,
    image.SwitchLinkControl.pfc_in_mut, core.option.Option.as_deref] at bare ⊢

/-- **What a port does with an arriving packet**, before the discipline finds its place. -/
inductive Gate where
  /-- The data queue takes the packet, with or without a mark, or the port drops it. -/
  | low (act : QueueSpec.Action)
  /-- The packet joins the high FIFO of the port, and `cut` is its new size if the switch shortens it. -/
  | high (port : trim.TrimQueueState) (cut : Option U64)

def gateOf (port : trim.TrimQueueState) : trim.TrimOutcome → Gate
  | .Queued => .low .enqueue
  | .Marked => .low .mark
  | .Dropped => .low .drop
  | .High => .high (highView port) none
  | .Trimmed size => .high (highView port) (some size)

/-- The gate of queue `q`. A port that does not trim only has the decision of its data queue. -/
def gate (net : image.SimulationImage) (q : image.SwitchQueueState) (decision : Option QueueSpec.Action)
    (packet : image.PacketDescriptor) : Option Gate :=
  match trimOf q.pfc with
  | none => decision.map .low
  | some port => (asked net decision packet).bind fun ask =>
      (ControlFrame.result (trim.arrive port packet.id packet.size_bytes ask)).map fun r => gateOf r.2 r.1

/-- The wake request of a packet that joins. -/
def rouses (q : image.SwitchQueueState) : Bool := q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending

/-- **What `decide_arrival` does at every port without PFC.** -/
structure Chosen (x y : Rust) (node : image.NodeDescriptor) (packet : image.PacketDescriptor)
    (slot : Nat) (index : Usize) (s s' : image.SwitchState) (q q' : image.SwitchQueueState) (place : scalar.queue.Place)
    (rate b b' count : U64) (v v' : alloc.vec.Vec U64) : Prop where
  flow : Nonempty image.FlowDescriptor
  placed : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate))
  bytes : x.switch_queue_bytes.val[slot]? = some v
  byte : v.val[index.val]? = some b
  bytes' : y.switch_queue_bytes.val = x.switch_queue_bytes.val.set slot v'
  byte' : v'.val = v.val.set index.val b'
  states : y.switch_states.val = x.switch_states.val.set slot s'
  frame : ∃ states bytes ps, y = { x with switch_states := states, switch_queue_bytes := bytes, packets := ps }
  queues : s'.queues.val = s.queues.val.set index.val q'
  counted : U64.checked_add s.arrived_packets 1#u64 = some s'.arrived_packets
  state : ∃ queues arrived dropped, s' =
    { s with queues := queues, arrived_packets := arrived, dropped_packets := dropped }
  size : count.val = q.queue.contents.length
  short : q.queue.contents.length ≤ Usize.max

/-- **The data queue takes the packet or the port drops it.** Queue `q` of the LP in state `s`
    becomes `q'`, by way of `mid`, before WFQ stamps the packet. -/
structure Taken (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (packet : image.PacketDescriptor)
    (slot : Nat) (index : Usize) (s s' : image.SwitchState) (q mid q' : image.SwitchQueueState) (act : QueueSpec.Action)
    (o : scalar.pfc.egress.Admission) (place : scalar.queue.Place) (rate b b' count : U64) (v v' : alloc.vec.Vec U64) : Prop
    extends Chosen x y node packet slot index s s' q q' place rate b b' count v v' where
  gates : gate x.image q (QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index)) packet =
    some (.low act)
  waiting : ∃ queue pending, mid = { q with queue := queue, tx_ready_pending := pending }
  arrived : QueueRole.Arrived parent q.tx_ready_pending s.dropped_packets b packet.size_bytes.val
    q.egress_link.isSome q.in_service q.queue.contents place (some act)
    (.Ok o, b', mid.tx_ready_pending, s'.dropped_packets, mid.queue.contents)
  ranks : if o.kept then scalar.switch.rank mid packet parent.key.time_ns rate node.id = ok (.Ok (), q') else q' = mid
  same : y.packets = x.packets

/-- **The packet joins the high FIFO**, and the switch may have cut it. The data queue and its bytes stay. -/
structure Raised (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (packet : image.PacketDescriptor)
    (slot : Nat) (index : Usize) (s s' : image.SwitchState) (q q' : image.SwitchQueueState) (port port' : trim.TrimQueueState) (cut : Option U64)
    (o : scalar.pfc.egress.Admission) (place : scalar.queue.Place) (rate b count : U64) (v v' : alloc.vec.Vec U64) : Prop
    extends Chosen x y node packet slot index s s' q q' place rate b b count v v' where
  gates : gate x.image q (QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index)) packet =
    some (.high (highView port') cut)
  trims : trimOf q.pfc = some port
  config : port'.config = port.config
  joins : port'.high.contents = port.high.contents ++ [packet.id]
  after : q' = { q with pfc := withPort q.pfc port', tx_ready_pending := q.tx_ready_pending || rouses q }
  drops : s'.dropped_packets = s.dropped_packets
  answer : o = { choice := some (if cut.isSome then .Trim else .High), kept := true, mark := false
                 token := if rouses q then some parent.payload else none, update := (none, none) }
  cuts : match cut with
    | none => y.packets = x.packets
    | some size => size.val = min port.config.size_bytes.val packet.size_bytes.val ∧
        Cut x.image q.egress_link packet x.packets y.packets (.Trimmed size)

theorem pfcOf_withPort (control : Option image.SwitchLinkControl) (port : trim.TrimQueueState) :
    pfcOf (withPort control port) = pfcOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem withPort_same {control : Option image.SwitchLinkControl} {port : trim.TrimQueueState} (which : trimOf control = some port) :
    withPort control port = control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> cases which <;> rfl

/-- Only WFQ stamps a packet that joins. -/
theorem unranked {q : image.SwitchQueueState} (plain : ∀ wfq, q.scheduler ≠ .WeightedFairQueue wfq) (packet : image.PacketDescriptor)
    (now rate : U64) (node : event.NodeId) : scalar.switch.rank q packet now rate node = ok (.Ok (), q) := by
  unfold scalar.switch.rank
  cases kind : q.scheduler <;> first | rfl | exact absurd kind (plain _)

/-- The count is the cast of the shipped length. -/
theorem count_cast {q : Library.Ids} {n : U64} (run : lineOps.count q = ok n) :
    ∃ c, alloc.collections.vec_deque.VecDeque.len q = ok c ∧ UScalar.cast .U64 c = n := by
  simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting.count] at run
  obtain ⟨c, len, run⟩ := bound run
  simp only [RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift, bind_ok] at run
  exact ⟨c, len, same run⟩

/-- **The common step of an arrival after `queue::trim`**, if the data queue takes the packet or the port drops it. -/
theorem arrival_answered {q q' : Library.Ids} {e : event.Event} {id seed : U64} {packet : image.PacketDescriptor}
    {flow : image.FlowDescriptor} {pol : model.DropMarkPolicy} (adm : QueueRole.Admitted pol) {cap : U64}
    {K C : Type} {lanes : scalar.pfc.order.Lane K} {ctrl : scalar.pfc.reception.Controllers C}
    {b b' : scalar.pfc.egress.Buffer K} (unordered : b.order = none)
    {link : Option event.LinkId} {busy : Option event.PayloadId} {pending pending' : Bool} {drops drops' : U64}
    {place : scalar.queue.Place} (fits : QueueRole.Place.fits place q.contents.length) {out} {act : QueueSpec.Action} {n : U64}
    (count : lineOps.count q = ok n)
    (said : act = .drop ∨ QueueRole.decision pol cap n b.bytes packet seed e id = some act)
    (run : scalar.queue.arrive lanes ctrl lineOps e id packet flow none pol cap seed b ⟨none, link, busy⟩
      pending drops q place (some (QueueProof.answer act)) = ok (out, b', pending', drops', q')) :
    b'.order = none ∧ QueueRole.Arrived e pending drops b.bytes packet.size_bytes.val link.isSome busy q.contents place
        (some act) (out, b'.bytes, pending', drops', q'.contents) := by
  rcases said with rfl | said
  · rw [show QueueProof.answer .drop = .Drop from rfl, QueueRole.high_refusal (n := count)] at run
    have spec := U64.checked_add_bv_spec drops 1#u64
    cases more : U64.checked_add drops 1#u64 with
    | none =>
      rw [more] at run spec
      cases same run
      refine ⟨unordered, ?_⟩
      simp only [QueueRole.Arrived, QueueSpec.kept, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by simp only [QueueSpec.maxWord, QueueSpec.word]; scalar_tac)]
      trivial
    | some total =>
      rw [more] at run spec
      cases same run
      refine ⟨unordered, ?_⟩
      simp only [QueueRole.Arrived, QueueSpec.kept, Bool.false_eq_true, ite_false]
      rw [ite_eq_left (by simp only [QueueSpec.maxWord, QueueSpec.word]; scalar_tac)]
      exact ⟨_, by have := spec.2.1; simpa using this, rfl⟩
  · have answers := QueueRole.decide_spec pol adm cap n b.bytes packet seed e id
    rw [said] at answers
    rw [QueueRole.precomputed (n := count) (a := act) (answer := answers)] at run
    obtain ⟨m, size, _, free, arrived⟩ := arrival_plain adm unordered fits run
    obtain rfl : m = n := UScalar.eq_of_val_eq (size.trans (counts count).2.symm)
    rw [said] at arrived
    exact ⟨free, arrived⟩

theorem taken_at {HPCC SPRAY TRIM : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {slot index : Usize} {s : image.SwitchState} {q : image.SwitchQueueState}
    {o : scalar.pfc.egress.Admission} (read : x.switch_states.val[slot.val]? = some s)
    (found : s.queues.val[index.val]? = some q) (bare : pfcOf q.pfc = none) (adm : QueueRole.Admitted q.drop_mark)
    (off : TRIM = false → trimOf q.pfc = none) (plain : trimOf q.pfc ≠ none → ∀ wfq, q.scheduler ≠ .WeightedFairQueue wfq)
    (whole : ∀ r back, packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
      scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets packet.id = ok (some r, back) → r.descriptor = packet)
    (fits : ∀ (_ : image.FlowDescriptor) place rate, scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate)) →
      QueueRole.Place.fits place q.queue.contents.length)
    (run : scalar.switch.TransitionState.decide_arrival HPCC SPRAY TRIM x node parent packet slot index = ok (.Ok o, y)) :
    (∃ s' mid q' act place rate b b' count v v',
      Taken x y node parent packet slot.val index s s' q mid q' act o place rate b b' count v v') ∨
    ∃ s' q' port port' cut place rate b count v v',
      Raised x y node parent packet slot.val index s s' q q' port port' cut o place rate b count v v' := by
  obtain ⟨noPfc, back0, noPfc', back0'⟩ := pfc_none HPCC bare
  unfold scalar.switch.TransitionState.decide_arrival at run
  obtain ⟨s0, readState, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readState))
  obtain ⟨q0, readQueue, run⟩ := bound run
  have at0 := looked readQueue
  rw [found] at at0
  obtain rfl : q = q0 := Option.some.inj at0
  obtain ⟨id, cast, run⟩ := bound run
  have id0 : id = UScalar.cast .U64 index := (same cast).symm
  obtain ⟨r, placeRun, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨place, rate⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨r, _, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨flow, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨_, look, run⟩ := bound run
  cases same (noPfc.symm.trans look)
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨s1, putState⟩, readState, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain rfl : s = s1 := Option.some.inj (read.symm.trans atState)
  obtain ⟨_, more, run⟩ := bound run
  cases same more
  obtain ⟨r, count', run⟩ := bound run
  cases counted : U64.checked_add s.arrived_packets 1#u64 with
  | none => rw [counted] at count'; cases same count'; stopped run
  | some arrived =>
  rw [counted] at count'
  cases same count'
  kept run
  obtain ⟨⟨q1, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  have at1 := atQueue
  rw [found] at at1
  obtain rfl : q = q1 := Option.some.inj at1
  obtain ⟨⟨v, putBytes⟩, readBytes, run⟩ := bound run
  obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
  obtain ⟨⟨b, putByte⟩, readByte, run⟩ := bound run
  obtain ⟨atByte, writeByte⟩ := taken readByte
  subst id0
  have queue1 : ∀ qn, (putQueue qn).val = s.queues.val.set index.val qn := writeQueue
  cases trims : trimOf q.pfc with
  | none =>
    left
    have gates : ∀ d, gate x.image q d packet = d.map .low := fun d => by simp only [gate, trims]
    -- The call has the same steps with and without the flag.
    cases TRIM
    case' true =>
      simp only [ite_true] at run
      obtain ⟨_, look, run⟩ := bound run
      cases same ((trim_read q).symm.trans look)
      simp only [trims, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
    case' false => simp only [Bool.false_eq_true, ite_false] at run
    all_goals
      obtain ⟨⟨_, back⟩, look, run⟩ := bound run
      cases same (noPfc'.symm.trans look)
      obtain ⟨⟨slice, _⟩, _, run⟩ := bound run
      obtain ⟨⟨r, b1, pending, drops, left⟩, arrive, run⟩ := bound run
      try dsimp only at run
      replace run := passed run
      rcases run with ⟨admission, rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
      obtain ⟨count, size, short, free, arrived'⟩ := arrival_plain adm rfl (fits flow _ _ placeRun) arrive
      obtain ⟨act, said⟩ : ∃ act, QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index) = some act := by
        cases d : QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index) with
        | none => rw [d] at arrived'; simp [QueueRole.Arrived] at arrived'
        | some act => exact ⟨act, rfl⟩
      rw [said] at arrived'
      obtain ⟨ports, order, bytes1⟩ := b1
      obtain rfl : order = none := free
      cases hold : admission.kept with
      | true =>
        simp only [hold, ite_true] at run
        obtain ⟨⟨r, q'⟩, rank, run⟩ := bound run
        try dsimp only at run
        replace run := passed run
        rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
        swap
        · failed run
        cases same run
        rw [back0'] at rank
        exact ⟨_, { q with queue := left, tx_ready_pending := pending }, q', act, place, rate, b, bytes1, count, v, putByte bytes1,
          { flow := ⟨flow⟩, placed := placeRun, bytes := atBytes, byte := atByte
            bytes' := writeBytes _, byte' := writeByte _, states := writeState _
            frame := ⟨_, _, _, rfl⟩, queues := queue1 _, counted := counted, state := ⟨_, _, _, rfl⟩
            gates := by rw [gates, said]; rfl, same := rfl
            waiting := ⟨_, _, rfl⟩, size := size, short := short, arrived := arrived'
            ranks := by rw [hold]; exact rank }⟩
      | false =>
        simp only [hold, Bool.false_eq_true, ite_false] at run
        cases same run
        exact ⟨_, { q with queue := left, tx_ready_pending := pending }, _, act, place, rate, b, bytes1, count, v, putByte bytes1,
          { flow := ⟨flow⟩, placed := placeRun, bytes := atBytes, byte := atByte
            bytes' := writeBytes _, byte' := writeByte _, states := writeState _
            frame := ⟨_, _, _, rfl⟩, queues := queue1 _, counted := counted, state := ⟨_, _, _, rfl⟩
            gates := by rw [gates, said]; rfl, same := rfl
            waiting := ⟨_, _, rfl⟩, size := size, short := short, arrived := arrived'
            ranks := by rw [hold]; simp only [Bool.false_eq_true, ite_false, back0'] }⟩
  | some port =>
    obtain rfl : TRIM = true := by
      cases TRIM
      · rw [off rfl] at trims; cases trims
      · rfl
    simp only [ite_true] at run
    obtain ⟨_, look, run⟩ := bound run
    cases same ((trim_read q).symm.trans look)
    simp only [trims, core.option.Option.is_some, Option.isSome_some, ite_true] at run
    obtain ⟨⟨r, q2, ps⟩, cutting, run⟩ := bound run
    try dsimp only at run
    replace run := passed run
    rcases run with ⟨choice, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨ask, out, port', asks, step, rfl, rfl, cut⟩ := trim_run trims adm whole cutting
    obtain ⟨noPfc2, back2, lent2, back2'⟩ := pfc_none HPCC (control := withPort q.pfc port') ((pfcOf_withPort _ _).trans bare)
    obtain ⟨⟨_, back⟩, look, run⟩ := bound run
    cases same (lent2.symm.trans look)
    obtain ⟨⟨slice, _⟩, _, run⟩ := bound run
    obtain ⟨⟨r, b1, pending, drops, left⟩, arrive, run⟩ := bound run
    try dsimp only at run
    replace run := passed run
    rcases run with ⟨admission, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨count, counted'⟩ : ∃ n, lineOps.count q.queue = ok n := by
      unfold scalar.queue.arrive at arrive
      obtain ⟨n, shipped, _⟩ := bound arrive
      exact ⟨n, shipped⟩
    obtain ⟨short, size⟩ := counts counted'
    have gates : gate x.image q (QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index)) packet =
        some (gateOf port' out) := by
      obtain ⟨c, len, rfl⟩ := count_cast counted'
      simp only [gate, trims, asks c len, Option.bind_some, step, ControlFrame.result_ok, Option.map_some]
    have unstamped := plain (by rw [trims]; simp)
    -- The data queue takes the packet, or the port drops it.
    have low : ∀ act, TrimProof.choice out = QueueProof.answer act → gateOf port' out = .low act → ps = x.packets → port' = port →
        (act = .drop ∨ QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index) = some act) →
        ∃ s' mid q' act place rate b b' count v v',
          Taken x y node parent packet slot.val index s s' q mid q' act o place rate b b' count v v' := by
      rintro act chosen gated rfl rfl said
      rw [chosen] at arrive
      obtain ⟨free, arrived'⟩ := arrival_answered adm rfl (fits flow _ _ placeRun) counted' said arrive
      obtain ⟨ports, order, bytes1⟩ := b1
      obtain rfl : order = none := free
      have control : back2 none = q.pfc := back2'.trans (withPort_same trims)
      cases hold : admission.kept with
      | true =>
        simp only [hold, ite_true] at run
        obtain ⟨⟨r, q'⟩, rank, run⟩ := bound run
        try dsimp only at run
        replace run := passed run
        rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
        swap
        · failed run
        cases same run
        rw [control] at rank
        exact ⟨_, { q with queue := left, tx_ready_pending := pending }, q', act, place, rate, b, bytes1, count, v, putByte bytes1,
          { flow := ⟨flow⟩, placed := placeRun, bytes := atBytes, byte := atByte
            bytes' := writeBytes _, byte' := writeByte _, states := writeState _
            frame := ⟨_, _, _, rfl⟩, queues := queue1 _, counted := counted, state := ⟨_, _, _, rfl⟩
            gates := by rw [gates, gated], same := rfl
            waiting := ⟨_, _, rfl⟩, size := size, short := short, arrived := arrived'
            ranks := by rw [hold]; exact rank }⟩
      | false =>
        simp only [hold, Bool.false_eq_true, ite_false] at run
        cases same run
        exact ⟨_, { q with queue := left, tx_ready_pending := pending }, _, act, place, rate, b, bytes1, count, v, putByte bytes1,
          { flow := ⟨flow⟩, placed := placeRun, bytes := atBytes, byte := atByte
            bytes' := writeBytes _, byte' := writeByte _, states := writeState _
            frame := ⟨_, _, _, rfl⟩, queues := queue1 _, counted := counted, state := ⟨_, _, _, rfl⟩
            gates := by rw [gates, gated], same := rfl
            waiting := ⟨_, _, rfl⟩, size := size, short := short, arrived := arrived'
            ranks := by rw [hold]; simp only [Bool.false_eq_true, ite_false, control] }⟩
    -- The packet joins the high FIFO.
    have high : ∀ cut' : Option U64, TrimProof.choice out = (if cut'.isSome then .Trim else .High) → gateOf port' out = .high (highView port') cut' →
        port'.config = port.config → port'.high.contents = port.high.contents ++ [packet.id] → (match cut' with
          | none => ps = x.packets
          | some size => size.val = min port.config.size_bytes.val packet.size_bytes.val ∧
              Cut x.image q.egress_link packet x.packets ps (.Trimmed size)) →
        ∃ s' q' port port' cut place rate b count v v',
          Raised x y node parent packet slot.val index s s' q q' port port' cut o place rate b count v v' := by
      intro cut' chosen gated config joins cuts
      rw [QueueRole.high_admission (n := counted') (unordered := rfl) (high := by rw [chosen]; cases cut' <;> simp)] at arrive
      cases same arrive
      simp only [ite_true] at run
      rw [unranked (by exact unstamped)] at run
      simp only [bind_ok, uncurry] at run
      kept run
      cases same run
      have vEq : putByte b = v := alloc.vec.Vec.ext _ _ (by
        rw [writeByte]
        obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp atByte
        rw [← eq, List.set_getElem_self])
      exact ⟨_, _, port, port', cut', place, rate, b, count, v, putByte b,
        { flow := ⟨flow⟩, placed := placeRun, bytes := atBytes, byte := atByte
          bytes' := writeBytes _, byte' := writeByte _, states := writeState _
          frame := ⟨_, _, _, rfl⟩, queues := queue1 _, counted := counted, state := ⟨_, _, _, rfl⟩
          size := size, short := short, gates := by rw [gates, gated], trims := trims, config := config, joins := joins
          after := by rw [back2']; rfl
          drops := rfl, answer := by rw [chosen]; rfl, cuts := by cases cut' <;> exact cuts }⟩
    have fifo := arrive_joins step
    have decided : let d := QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index)
        (out = .Queued → d = some .enqueue) ∧ (out = .Marked → d = some .mark) := by
      obtain ⟨c, len, rfl⟩ := count_cast counted'
      exact asked_low (asks c len) step
    cases out with
    | Queued => exact .inl (low .enqueue rfl rfl cut fifo (.inr (decided.1 rfl)))
    | Marked => exact .inl (low .mark rfl rfl cut fifo (.inr (decided.2 rfl)))
    | Dropped => exact .inl (low .drop rfl rfl cut fifo (.inl rfl))
    | High => exact .inr (high none rfl rfl fifo.2 fifo.1 cut)
    | Trimmed n => exact .inr (high (some n) rfl rfl fifo.2.1 fifo.1 ⟨fifo.2.2, cut⟩)

end DispatchProof.SwitchArrive
