import Proof.Dispatch.SwitchLanding
import Proof.Queue.Arrival
import Proof.Dispatch.SwitchOrder
import Proof.Sp.Rank

/-! # What an arrival at a switch does to the real state, without link control

`queued_arrival` (`executor/src/scalar/switch.rs`) finds the port, takes the queue's
decision, records it, and either publishes the ready event or ends the packet. `Admitted`
states what one successful call does at a port without PFC and credits, in a run without
spraying. -/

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

theorem enqueued {x y : Rust} {node : event.NodeId} {key : event.EventKey}
    {packet : image.PacketDescriptor} {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.TransitionState.observe_scheduler_enqueue x node key packet = ok (status, y)) :
    Recorded x y := by
  unfold scalar.TransitionState.observe_scheduler_enqueue at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨cf, _, run⟩ := bound run
  cases cf with
  | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
  | Continue val =>
  cases val with
  | none => cases same run; exact .refl x
  | some t =>
  obtain ⟨at', slot, link⟩ := t
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨cf, _, run⟩ := bound run
  cases cf with
  | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
  | Continue state =>
  dsimp only at run
  obtain ⟨queue, _, run⟩ := bound run
  generalize queue.scheduler = kind at run
  cases kind with
  | Fifo =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
    | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, _, _, _, rfl⟩
  | StaticPriority priorities =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
    | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, _, _, _, rfl⟩
  | WeightedFairQueue wfq =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
    | Continue _ => 
    obtain ⟨_, _, run⟩ := bound run
    split at run
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ => 
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ => 
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, _, _, _, rfl⟩
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ => 
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, _, _, _, rfl⟩
  | DeficitRoundRobin state => cases same run; exact .refl x
  | WeightedRoundRobin state => cases same run; exact .refl x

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
    have log := enqueued log
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Continue _ => cases same run; exact first.trans (.of log)
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact first.trans (.of log)
  | Dropped => cases same run; exact first
  | Delivered => cases same run; exact first
  | Feedback => cases same run; exact first

theorem logged {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {key : event.EventKey} {disposition : scalar.ArrivalDisposition}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.arrival sink x node packet key disposition = ok (status, y)) : Logged x y := by
  unfold scalar.record.arrival at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨z, first, run⟩ := bound run
  have head : Recorded x z := by
    split at first
    · exact observed first
    · cases same first; exact .refl x
  obtain ⟨⟨totals, back⟩, read, run⟩ := bound run
  have lens : ∀ v, Logged x (back v) := by
    intro v; cases same read; exact .of (head.trans ⟨_, _, _, _, rfl⟩)
  cases disposition
  all_goals
    obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact lens _
    | Continue _ =>
      dsimp only at run
      split at run
      · obtain ⟨⟨r', w⟩, last, run⟩ := bound run
        have tail := (lens _).trans (arrived last)
        obtain ⟨cf, _, run⟩ := bound run
        cases cf with
        | Continue _ => cases same run; exact tail
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact tail
      · cases same run; exact lens _

/-- The table after a decision with this mark. -/
def marking (table : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (p : Nat) (mark : Bool) :
    StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor) := fun q =>
  if q = p then (table q).map fun e =>
    { e with descriptor := { e.descriptor with ecn_marked := e.descriptor.ecn_marked || mark } }
  else table q

/-- **Recording a decision** writes observations, and the CE bit of a marked packet. -/
theorem decided {x y : Rust} {node : event.NodeId} {parent : event.Event} {packet : image.PacketDescriptor}
    {kept mark : Bool} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.record.decided sink x node parent packet kept mark = ok (.Ok (), y)) :
    ∃ ps, Logged { x with packets := ps } y ∧ StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreProof.specOf StoreProof.storeView ps = marking (packets x) parent.payload.val mark := by
  unfold scalar.record.decided at run
  cases mark with
  | false =>
    obtain ⟨disposition, _, run⟩ := bound run
    refine ⟨x.packets, logged run, store, ?_⟩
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
    refine ⟨_, logged run, inv, ?_⟩
    funext q
    simp only [StoreProof.specOf, view, marking, StoreSpec.Map.put]
    split
    · rename_i eq
      subst eq
      simp [packets, StoreProof.specOf, entry, StoreProof.entryOf]
    · rfl

theorem ramped {x y : Rust} {parent : event.Event} {a b : Usize} {bytes : U64} {packet : image.PacketDescriptor}
    {choice : Option scalar.QueueAdmissionAction}
    (run : scalar.switch.TransitionState.observe_ramp x parent a b bytes packet choice = ok y) : Logged x y := by
  unfold scalar.switch.TransitionState.observe_ramp at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run; exact .refl x
  · split at run
    · cases same run; exact .refl x
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨rows, _, run⟩ := bound run
      cases same run
      exact ⟨x.arrivals, rows, .refl _⟩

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
      pending drops q place = ok (out, b', pending', drops', q')) :
    ∃ count : U64, count.val = q.contents.length ∧ q.contents.length ≤ Usize.max ∧ b'.order = none ∧
      QueueRole.Arrived e pending drops b.bytes packet.size_bytes.val link.isSome busy q.contents place
        (QueueRole.decision pol cap count b.bytes packet seed e id)
        (out, b'.bytes, pending', drops', q'.contents) := by
  have swap : ∀ n, lineOps.count q = ok n → scalar.queue.arrive lanes ctrl lineOps e id packet flow none pol cap
      seed b ⟨none, link, busy⟩ pending drops q place = scalar.queue.arrive lanes ctrl wideOps e id packet flow none pol
      cap seed b ⟨none, link, busy⟩ pending drops q place := by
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
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _) <;> simp [pfcOf, image.SwitchLinkControl.pfc_in,
    image.SwitchLinkControl.pfc_in_mut] at bare ⊢

/-- **What `decide_arrival` does at a port without PFC.** Queue `q` of the LP in state `s`
    becomes `q'`, by way of `mid`, before WFQ stamps the packet. -/
structure Taken (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (packet : image.PacketDescriptor)
    (slot : Nat) (s s' : image.SwitchState) (q mid q' : image.SwitchQueueState) (o : scalar.pfc.egress.Admission)
    (place : scalar.queue.Place) (rate b b' count : U64) (v v' : alloc.vec.Vec U64) : Prop where
  flow : Nonempty image.FlowDescriptor
  placed : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate))
  bytes : x.switch_queue_bytes.val[slot]? = some v
  byte : v.val[0]? = some b
  bytes' : y.switch_queue_bytes.val = x.switch_queue_bytes.val.set slot v'
  byte' : v'.val = v.val.set 0 b'
  states : y.switch_states.val = x.switch_states.val.set slot s'
  frame : ∃ states bytes, y = { x with switch_states := states, switch_queue_bytes := bytes }
  queues : s'.queues.val = [q']
  counted : U64.checked_add s.arrived_packets 1#u64 = some s'.arrived_packets
  state : ∃ queues arrived dropped, s' =
    { s with queues := queues, arrived_packets := arrived, dropped_packets := dropped }
  waiting : ∃ queue pending, mid = { q with queue := queue, tx_ready_pending := pending }
  size : count.val = q.queue.contents.length
  short : q.queue.contents.length ≤ Usize.max
  arrived : QueueRole.Arrived parent q.tx_ready_pending s.dropped_packets b packet.size_bytes.val
    q.egress_link.isSome q.in_service q.queue.contents place
    (QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent 0#u64)
    (.Ok o, b', mid.tx_ready_pending, s'.dropped_packets, mid.queue.contents)
  ranks : if o.kept then scalar.switch.rank mid packet parent.key.time_ns rate node.id = ok (.Ok (), q') else q' = mid

theorem taken_at {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {slot zero : Usize} {s : image.SwitchState} {q : image.SwitchQueueState}
    {o : scalar.pfc.egress.Admission} (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    (first : zero.val = 0) (bare : pfcOf q.pfc = none) (adm : QueueRole.Admitted q.drop_mark)
    (fits : ∀ (_ : image.FlowDescriptor) place rate, scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate)) →
      QueueRole.Place.fits place q.queue.contents.length)
    (run : scalar.switch.TransitionState.decide_arrival HPCC SPRAY x node parent packet slot zero = ok (.Ok o, y)) :
    ∃ s' mid q' place rate b b' count v v',
      Taken x y node parent packet slot.val s s' q mid q' o place rate b b' count v v' := by
  obtain ⟨noPfc, back0, noPfc', back0'⟩ := pfc_none HPCC bare
  unfold scalar.switch.TransitionState.decide_arrival at run
  obtain ⟨s0, readState, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readState))
  obtain ⟨q0, readQueue, run⟩ := bound run
  have at0 := looked readQueue
  rw [lone, first] at at0
  obtain rfl : q = q0 := Option.some.inj at0
  obtain ⟨id, cast, run⟩ := bound run
  have id0 : id = 0#u64 := by
    cases same cast
    exact UScalar.eq_of_val_eq (by simp [first])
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
  rw [lone, first] at at1
  obtain rfl : q = q1 := Option.some.inj at1
  obtain ⟨⟨v, putBytes⟩, readBytes, run⟩ := bound run
  obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
  obtain ⟨⟨b, putByte⟩, readByte, run⟩ := bound run
  obtain ⟨atByte, writeByte⟩ := taken readByte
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
  subst id0
  have queue1 : ∀ qn, (putQueue qn).val = [qn] := fun qn => by simp [writeQueue, lone, first]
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
    exact ⟨_, { q with queue := left, tx_ready_pending := pending }, q', place, rate, b, bytes1, count, v, putByte bytes1,
      { flow := ⟨flow⟩, placed := placeRun, bytes := atBytes, byte := by rw [← first]; exact atByte
        bytes' := writeBytes _, byte' := by rw [writeByte, first], states := writeState _
        frame := ⟨_, _, rfl⟩, queues := queue1 _, counted := counted, state := ⟨_, _, _, rfl⟩
        waiting := ⟨_, _, rfl⟩, size := size, short := short, arrived := arrived'
        ranks := by rw [hold]; exact rank }⟩
  | false =>
    simp only [hold, Bool.false_eq_true, ite_false] at run
    cases same run
    exact ⟨_, { q with queue := left, tx_ready_pending := pending }, _, place, rate, b, bytes1, count, v, putByte bytes1,
      { flow := ⟨flow⟩, placed := placeRun, bytes := atBytes, byte := by rw [← first]; exact atByte
        bytes' := writeBytes _, byte' := by rw [writeByte, first], states := writeState _
        frame := ⟨_, _, rfl⟩, queues := queue1 _, counted := counted, state := ⟨_, _, _, rfl⟩
        waiting := ⟨_, _, rfl⟩, size := size, short := short, arrived := arrived'
        ranks := by rw [hold]; simp only [Bool.false_eq_true, ite_false, back0'] }⟩

end DispatchProof.SwitchArrive
