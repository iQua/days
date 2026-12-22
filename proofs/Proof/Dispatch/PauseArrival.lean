import Proof.Dispatch.CreditArrival
import Proof.Dispatch.Pausing

/-! # The arrival of a pause frame, as a case of `host_remote_arrival`

The frame pauses or resumes one class of the host's link. A resume that empties the class's
controller set releases the class: if the transmitter is idle, the host wakes it for the first
packet whose class is open, and all queue pairs that waited for the class start again. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step of the protocol -/

/-- `restart_all` for the parked pairs of one class, as the pause arm calls it. -/
abbrev restartClass (a : Raw) (net : image.SimulationImage) (gens : stage_index.ProbedTable image.FlowGeneratorState)
    (pairs : Option roce_selective.HostSelectiveRoceState) (positions : alloc.vec.Vec Usize) :=
  scalar.pfc.resume.restart_all
    scalar.host.TransitionState.receive_pause.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionUsize
    scalar.host.TransitionState.receive_pause.closure_2.Insts.CoreOpsFunctionFnTupleFlowIdResultU8ExecutionError
    a net.stop_time_ns gens pairs (positions, 0#usize) net
    (alloc.vec.Vec.new mechanism_trace.MechanismTransitionRecord) (alloc.vec.Vec.new (event.PayloadId × U64))

abbrev Parks := Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize

/-- **What the frame does besides the controller sets.** If it does not release the class, the
    host keeps its ready bit, its pairs and the parked sets, and sends nothing. If it does, the
    host may wake its transmitter, the class's parked set becomes empty, and its pairs start again. -/
def Resumed (a : Raw) (net : image.SimulationImage) (p : Nat) (change : scalar.pfc.Change)
    (queue : List Nat) (seen : List Seen) (busy : Option event.PayloadId) (pending : Bool) (parked : Parks)
    (gens : stage_index.ProbedTable image.FlowGeneratorState) (pairs : Option roce_selective.HostSelectiveRoceState)
    (ready : Option event.PayloadId) (wake : Bool) (left : Parks)
    (after : stage_index.ProbedTable image.FlowGeneratorState) (timers : List (event.PayloadId × U64)) : Prop :=
  if change.released then
    ∃ candidate class' positions records timers', candidate.map UScalar.val = firstClear net change.paused queue seen ∧
      (ready, wake) = rung busy pending candidate ∧ parked.val[p]? = some class' ∧
      scalar.pfc.resume.members class' = ok positions ∧
      restartClass a net gens pairs positions = ok (.Ok (), after, records, timers') ∧
      timers = timers'.val ∧ left.val = parked.val.set p ⟨[]⟩
  else ready = none ∧ wake = pending ∧ left = parked ∧ after = gens ∧ timers = []

/-- **What a pause frame does to its host.** The run fixes the packet with its header (`sent`). -/
def pauseReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header link change sets busy ready wake left after timers,
      Brings sent a packet ∧ packet.kind = .Pfc header ∧
      input.privateState.rest.state.pfc = some link ∧ link.is_pfc = ok true ∧
      Commands a header link.paused_by_controller change sets ∧
      busy.map UScalar.val = input.committedService.head? ∧
      Resumed a input.privateState.rest.net header.priority.val change input.serviceQueue input.privateState.waiting
        busy input.privateState.wake link.pause_parked (lentSenders input.privateState.rest.state.generators)
        input.privateState.rest.state.roce_selective ready wake left after timers ∧
      plan = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                  generators := keptSenders after,
                  pfc := some { link with paused_by_controller := sets, pause_parked := left } } }
               wake := wake, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩
               ops := restartOps a.target a.key.time_ns ready timers } ∧
      timer = none

/-! ## The shipped dispatch -/

/-- **`host_remote_arrival` sends a pause frame to its handler.** -/
theorem pause_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.PfcHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (frame : e.descriptor.kind = .Pfc header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_pfc_remote_arrival x node a header blank = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [frame] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, frame] at run
    exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, frame] at run
    exact run

/-! ## The port's decision -/

/-- **`Port::receive_host` and `HostStep::store` on the shipped code**, from the success of the
    receipt. -/
theorem ported {x : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {a : Raw} {header : image.PfcHeader}
    {link : image.HostPfcState} {busy : Option event.PayloadId} {pending : Bool} {cursor : U64} {q : Contents}
    {left right : Slice event.PayloadId} {class' : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global}
    {positions : alloc.vec.Vec Usize} {gens after : stage_index.ProbedTable image.FlowGeneratorState}
    {pairs : Option roce_selective.HostSelectiveRoceState} {blank out : Children} {step : scalar.pfc.resume.HostStep}
    {receipt : scalar.pfc.reception.Receipt} {sets : Paused} {parked : Parks} {wake : Bool} {last : U64}
    (cut : alloc.collections.vec_deque.VecDeque.as_slices q = ok (left, right))
    (here : link.pause_parked.val[header.priority.val]? = some class')
    (members : scalar.pfc.resume.members class' = ok positions)
    (run : scalar.pfc.reception.host setOps
      scalar.host.TransitionState.receive_pause.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
      scalar.host.TransitionState.receive_pause.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionUsize
      scalar.host.TransitionState.receive_pause.closure_2.Insts.CoreOpsFunctionFnTupleFlowIdResultU8ExecutionError
      a header x.image.stop_time_ns link.paused_by_controller busy pending cursor (left, right) (x.image, x.packets)
      gens pairs (positions, 0#usize) x.image blank = ok (step, after, out))
    (store : scalar.pfc.reception.HostStep.store setOps
      alloc.collections.btree.set.BTreeSetUsizeGlobal.Insts.Days_executorScalarPfcReceptionParked step
      link.paused_by_controller link.pause_parked pending cursor = ok (receipt, sets, parked, wake, last))
    (fine : receipt.result = .Ok ()) :
    receipt.terminal = a.payload ∧ ∃ change ready timers, Commands a header link.paused_by_controller change sets ∧
      Resumed a x.image header.priority.val change (q.contents.map UScalar.val) (seenOf x q.contents) busy pending
        link.pause_parked gens pairs ready wake parked after timers ∧
      ∃ rows, Batch a cursor blank rows last out ∧
        rows.map Recorded.wire = emits a cursor.val (restartOps a.target a.key.time_ns ready timers) ∧
        ∀ row ∈ rows, Resumes a timers row := by
  unfold scalar.pfc.reception.host at run
  simp only [lift, bind_ok] at run
  obtain ⟨port, snap, run⟩ := bound run
  unfold scalar.pfc.reception.snapshot at snap
  obtain ⟨old, slot, snap⟩ := bound snap
  obtain ⟨row, list, snap⟩ := bound snap
  obtain ⟨bits, mask, snap⟩ := bound snap
  cases same snap
  have small : (core.convert.num.FromUsizeU8.from header.priority).val = header.priority.val := by simp
  have old' : link.paused_by_controller.val[header.priority.val]? = some old := by
    rw [Array.index_usize, Array.getElem?_Usize_eq, small] at slot
    cases h : link.paused_by_controller.val[header.priority.val]? <;> simp [h] at slot; rw [slot]
  unfold scalar.pfc.resume.Port.receive_host at run
  try dsimp only [uncurry] at run
  obtain ⟨change, apply, run⟩ := bound run
  have priority : change.record.priority = header.priority := by
    unfold scalar.pfc.apply at apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨⟨_, _⟩, _, apply⟩ := bound apply
    try simp only [uncurry] at apply
    split at apply <;> cases same apply <;> rfl
  -- The write-back of the controller set.
  have stored : ∀ {record drained records terminal result ready' cursor'},
      step = ⟨record, terminal, ready', cursor', drained, records, result⟩ → record = change.record →
      Commands a header link.paused_by_controller change sets ∧ receipt.terminal = terminal ∧
        receipt.result = result ∧ wake = ready' ∧ last = cursor' ∧
        if drained then parked.val = link.pause_parked.val.set header.priority.val ⟨[]⟩ else parked = link.pause_parked := by
    rintro record drained records terminal result ready' cursor' rfl rfl
    unfold scalar.pfc.reception.HostStep.store at store
    simp only [lift, bind_ok, priority] at store
    obtain ⟨⟨t, put⟩, lend, store1⟩ := bound store
    clear store
    try simp only [uncurry] at store1
    obtain ⟨⟨held, t1⟩, commit, store2⟩ := bound store1
    clear store1
    unfold Array.index_mut_usize at lend
    obtain ⟨t', again, lend⟩ := bound lend
    cases same lend
    obtain rfl := same (slot.symm.trans again)
    have written : (link.paused_by_controller.set (core.convert.num.FromUsizeU8.from header.priority) t1).val =
        link.paused_by_controller.val.set header.priority.val t1 := by simp [small]
    try simp only [uncurry] at store2
    split at store2
    · rename_i yes
      obtain ⟨⟨u, put2⟩, lend2, store3⟩ := bound store2
      clear store2
      try simp only [uncurry] at store3
      obtain ⟨u1, clear', store4⟩ := bound store3
      clear store3
      cases same clear'
      unfold Array.index_mut_usize at lend2
      obtain ⟨_, _, lend2⟩ := bound lend2
      cases same lend2
      cases same store4
      refine ⟨⟨old, row, bits, held, t1, old', list, mask, apply, commit, written⟩, rfl, rfl, rfl, rfl, ?_⟩
      rw [ite_eq_left yes]; simp [small]
    · rename_i no
      cases same store2
      refine ⟨⟨old, row, bits, held, t1, old', list, mask, apply, commit, written⟩, rfl, rfl, rfl, rfl, ?_⟩
      rw [ite_eq_right no]
  cases released : change.released with
  | false =>
    rw [released] at run
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    obtain ⟨commands, terminal, _, rfl, rfl, keeps⟩ := stored rfl rfl
    simp only [Bool.false_eq_true, ite_false] at keeps
    refine ⟨terminal, change, none, [], commands, ?_, [], .nil .., rfl, by simp⟩
    unfold Resumed
    rw [ite_eq_right (by simp [released])]
    exact ⟨rfl, rfl, keeps, rfl, rfl⟩
  | true =>
    rw [released] at run
    simp only [ite_true] at run
    obtain ⟨r, scan, run⟩ := bound run
    cases r with
    | Err e =>
      cases same run
      obtain ⟨_, _, bad, _⟩ := stored rfl rfl
      rw [bad] at fine; cases fine
    | Ok pair =>
    obtain ⟨hit, reads⟩ := pair
    try simp only [uncurry] at run
    have which := found_clear inv (fun _ => rfl) cut scan
    obtain ⟨⟨b1, ready⟩, claim, run⟩ := bound run
    have claim : (ready, b1) = rung busy pending (hit.map (·.2)) := by
      unfold rung
      cases busy <;> cases pending <;> cases hit <;>
        simp [core.option.Option.is_none] at claim <;> obtain ⟨rfl, rfl⟩ := claim <;> rfl
    obtain ⟨⟨r1, gens1, records, timers⟩, restart, run⟩ := bound run
    try simp only [uncurry] at run
    cases r1 with
    | Err e =>
      cases same run
      obtain ⟨_, _, bad, _⟩ := stored rfl rfl
      rw [bad] at fine; cases fine
    | Ok _ =>
    obtain ⟨⟨r2, last1, out1⟩, issue, run⟩ := bound run
    cases same run
    obtain ⟨commands, terminal, good, rfl, rfl, keeps⟩ := stored rfl rfl
    obtain rfl : r2 = .Ok () := good.symm.trans fine
    simp only [ite_true] at keeps
    obtain ⟨rows, batch, wires, all⟩ := resumed issue
    have list' : (alloc.vec.Vec.deref timers).val = timers.val := by simp [alloc.vec.Vec.deref]
    rw [list'] at wires all
    refine ⟨terminal, change, ready, timers.val, commands, ?_, rows, batch, wires, all⟩
    unfold Resumed
    rw [ite_eq_left released]
    exact ⟨hit.map (·.2), class', positions, records, timers, by rw [Option.map_map]; exact which, claim, here, members,
      restart, rfl, keeps⟩

/-! ## The handler -/

/-- **The link without its HPCC records** has the same controller sets and parked sets, and is a
    PFC link if the link is one. -/
theorem link_bare {link : image.HostPfcState} (pfc : link.is_pfc = ok true) :
    ∃ bare, unrecorded (some link) = some bare ∧ bare.is_pfc = ok true ∧
      bare.paused_by_controller = link.paused_by_controller ∧ bare.pause_parked = link.pause_parked ∧
      ∀ sets parked, unrecorded (some { link with paused_by_controller := sets, pause_parked := parked }) =
          some { bare with paused_by_controller := sets, pause_parked := parked } ∧
        recordsOf (some { link with paused_by_controller := sets, pause_parked := parked }) = recordsOf (some link) := by
  obtain ⟨sets, parked, extra⟩ := link
  cases extra with
  | none => exact ⟨_, rfl, pfc, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | some extra =>
    cases extra with
    | Hpcc h => exact ⟨⟨sets, parked, some (.Hpcc { h with live_int := alloc.vec.Vec.new _ })⟩, rfl, pfc, rfl, rfl,
        fun _ _ => ⟨rfl, rfl⟩⟩
    | Credit c => simp [image.HostPfcState.is_pfc] at pfc
    | CreditHpcc c h => simp [image.HostPfcState.is_pfc] at pfc

/-- **The report of the frame**: the trace, if there is one, and then the end of its packet. -/
theorem finished {x y : Rust} {receipt : scalar.pfc.reception.Receipt}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.pfc.reception.Receipt.finish scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink
      receipt x = ok (.Ok (), y)) :
    receipt.result = .Ok () ∧ ∃ trace ps, y = { x with packets := ps, mechanism_transitions := trace } ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) receipt.terminal.val false = .ok (packets y) := by
  unfold scalar.pfc.reception.Receipt.finish at run
  obtain ⟨mode, _, rest⟩ := bound run
  clear run
  obtain ⟨x1, traced, run⟩ := bound rest
  clear rest
  obtain ⟨trace, rfl⟩ : ∃ trace, x1 = { x with mechanism_transitions := trace } := by
    cases mode with
    | Summary => cases same traced; exact ⟨x.mechanism_transitions, rfl⟩
    | Full =>
      obtain ⟨x2, push, extend⟩ := bound traced
      dsimp only [scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink] at push extend
      unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push at push
      unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.extend at extend
      obtain ⟨_, _, push⟩ := bound push
      cases same push
      obtain ⟨⟨_, _⟩, _, extend⟩ := bound extend
      cases same extend
      exact ⟨_, rfl⟩
  obtain ⟨⟨r, x3⟩, mark, rest⟩ := bound run
  clear run
  cases r with
  | Err e => simp [uncurry] at rest
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at rest
  have eq := same rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨good, rfl⟩ := eq
  have mark' : scalar.TransitionState.mark_terminal_mode false { x with mechanism_transitions := trace } receipt.terminal
      = ok (.Ok (), x3) := by
    change scalar.TransitionState.mark_terminal _ _ = _ at mark
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  obtain ⟨⟨ps, rfl⟩, store1, ends⟩ := SourceTick.retired (x := { x with mechanism_transitions := trace }) store mark'
  exact ⟨good, trace, ps, rfl, store1, ends⟩

/-- **What a successful `host_pfc_remote_arrival` did.** -/
structure Heard (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (header : image.PfcHeader)
    (s s' : image.HostState) (link : image.HostPfcState) (change : scalar.pfc.Change) (sets : Paused)
    (ready : Option event.PayloadId) (wake : Bool) (left : Parks)
    (after : stage_index.ProbedTable image.FlowGeneratorState) (timers : List (event.PayloadId × U64))
    (rows : List Recorded) (blank out : Children) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  port : s.pfc = some link
  pfc : link.is_pfc = ok true
  commands : Commands a header link.paused_by_controller change sets
  resumed : Resumed a x.image header.priority.val change (s.queue.contents.map UScalar.val) (seenOf x s.queue.contents)
    s.in_service s.tx_ready_pending link.pause_parked (lentSenders s.generators) s.roce_selective ready wake left after timers
  batch : Batch a s.next_origin_seq blank rows s'.next_origin_seq out
  wires : rows.map Recorded.wire = emits a s.next_origin_seq.val (restartOps a.target a.key.time_ns ready timers)
  rings : ∀ row ∈ rows, Resumes a timers row
  row : s' = { s with generators := keptSenders after, tx_ready_pending := wake, next_origin_seq := s'.next_origin_seq
                      pfc := some { link with paused_by_controller := sets, pause_parked := left } }
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val s'
  slots : indices y.hosts = indices x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = x.local_node
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  timers' : y.superseded_timers = x.superseded_timers
  flag : y.has_selective_roce = x.has_selective_roce
  spray : y.spray = x.spray
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y)

theorem heard {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {header : image.PfcHeader}
    {blank out : Children} (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_pfc_remote_arrival x node a header blank = ok (.Ok (), y, out)) :
    ∃ s s' link change sets ready wake left after timers rows,
      Heard x y node a header s s' link change sets ready wake left after timers rows blank out := by
  unfold scalar.host.TransitionState.host_pfc_remote_arrival at run
  obtain ⟨⟨r, x1, out1⟩, receive, rest⟩ := bound run
  clear run
  cases r with
  | Err e => simp [uncurry] at rest
  | Ok receipt =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at rest
  obtain ⟨⟨r2, x2⟩, finish, run⟩ := bound rest
  clear rest
  cases same run
  unfold scalar.host.TransitionState.receive_pause at receive
  obtain ⟨⟨r, back⟩, lend, rest⟩ := bound receive
  clear receive
  cases r with
  | Err e => simp [uncurry] at rest
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, host, vgens, vpfc, vsel, vlink, vbusy, vwake, vqueue, vpackets, vseq, put⟩ := senders_lent whole lend
  try simp only [uncurry] at rest
  cases port : v.pfc with
  | none => rw [port] at rest; cases same rest
  | some link =>
  rw [port] at rest
  try dsimp only at rest
  obtain ⟨b, pfc, rest1⟩ := bound rest
  clear rest
  split at rest1
  case isFalse => cases same rest1
  case isTrue yes =>
  subst yes
  simp only [lift, bind_ok] at rest1
  obtain ⟨class', here, rest2⟩ := bound rest1
  clear rest1
  obtain ⟨positions, members, rest3⟩ := bound rest2
  clear rest2
  obtain ⟨⟨left', right⟩, cut, rest4⟩ := bound rest3
  clear rest3
  try simp only [uncurry] at rest4
  obtain ⟨⟨step, after, out2⟩, take, rest5⟩ := bound rest4
  clear rest4
  try simp only [uncurry] at rest5
  obtain ⟨⟨receipt1, sets, left, wake, last⟩, stores, rest6⟩ := bound rest5
  clear rest5
  try simp only [uncurry] at rest6
  obtain ⟨hs, eq, slots, own⟩ := put after wake last (some { link with paused_by_controller := sets, pause_parked := left })
  cases same rest6
  have here' : link.pause_parked.val[header.priority.val]? = some class' := by
    rw [Array.index_usize, Array.getElem?_Usize_eq] at here
    have small : (core.convert.num.FromUsizeU8.from header.priority).val = header.priority.val := by simp
    rw [small] at here
    cases h : link.pause_parked.val[header.priority.val]? <;> simp [h] at here; rw [here]
  try dsimp only at eq own
  rw [eq] at finish
  obtain ⟨good, trace, ps, rfl, store1, ends⟩ := finished (x := { x with hosts := hs }) store finish
  rw [vpackets] at take
  obtain ⟨terminal, change, ready, timers, commands, resumed, rows, batch, wires, rings⟩ :=
    ported store cut here' members take stores good
  rw [terminal] at ends
  refine ⟨s, _, link, change, sets, ready, wake, left, after, timers, rows, host, vpfc.symm.trans port, pfc, commands,
    ?_, vseq ▸ batch, vseq ▸ wires, rings, rfl, own, slots, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, store1, ends⟩
  rw [← vqueue, ← vgens, ← vsel, ← vbusy, ← vwake]; exact resumed

/-! ## The case -/

/-- The packet of the event is a pause frame. -/
def Pauses (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .Pfc header

/-- **A pause or resume frame at a host** is the step `pauseReplies`, on the shipped
    `host_remote_arrival`, in every run. `replies` is the step of the whole arm. -/
theorem pause_frame {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, pauseReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached) (tokens : Tokens image net)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Pauses := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored', frame⟩ := case
  obtain ⟨s, s', link, change, sets, ready, wake, left, after, timers, rows, F⟩ :=
    heard real.whole real.store (pause_routed real.store stored' frame ran)
  have still := run.still there
  have counted := at_host still.counted F.host
  have R : Restarts s.roce_selective s.generators.val s'.generators.val timers := by
    rw [F.row]
    have step := F.resumed
    unfold Resumed at step
    split at step
    · obtain ⟨_, _, _, _, _, _, _, _, _, restarts, rfl, _⟩ := step
      exact restarted_all restarts counted
    · obtain ⟨_, _, _, rfl, rfl⟩ := step
      exact .none counted
  obtain ⟨bare, port, pfc, paused, parked, link'⟩ := link_bare F.pfc
  have records' : recordsOf s'.pfc = recordsOf s.pfc := by rw [F.row, F.port]; exact (link' sets left).2
  have count : s'.next_origin_seq.val = s.next_origin_seq.val + (restartOps a.target a.key.time_ns ready timers).length := by
    have := congrArg List.length F.wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result F.batch).2.1, this]
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := n.state_slot.val) (s := s) (s' := s') (by rw [F.row]) records' R.flows
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored']; rfl)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, frame, kindOf]
  refine answering (SPRAY := SPRAY) (reply := none) (echoes := false)
    (ops := restartOps a.target a.key.time_ns ready timers) (rows := rows) (req := none) (timer := none)
    owned ids distinct run given buf held rest' sync wf live mem owner rfl role ran'
    (s := s) (s' := s') ⟨F.host, F.hosts, F.slots, F.switches, F.whole.trans real.whole, F.net, F.ledger, F.flag, F.store,
      ⟨_, F.ends, rfl⟩, by rw [F.row]; rfl, .of F.net F.spray, by rw [F.row], by rw [F.row], by rw [F.row],
      by rw [F.row]; exact count⟩ empty F.batch F.wires ?_
    (R.renewed (by rw [F.row]) (by rw [F.row]; rfl)) trivial (by rw [F.timers']; simp)
    (fun silent _ => data_effect other silent) (by simp) (by simp) (by simp)
    (fun m _ p => .inl (held_host F.host F.hosts F.switches.1 fun _ _ => by rw [records'])) ?_
  · intro row inside
    obtain ⟨target, plain, kind'⟩ := F.rings row inside
    refine ⟨target, plain, kind'.imp id fun ⟨timer, t, mem', payload⟩ => ⟨.inl timer, fun ⟨_, data⟩ => ?_⟩⟩
    obtain ⟨g, sender, token⟩ := R.tokens t mem'
    exact tokens.here still (List.mem_of_getElem? F.host) sender token (payload ▸ data)
  · intro R' N l new
    refine includes ⟨e.descriptor, header, bare, change, sets, s.in_service, ready, wake, left,
      after, timers, (brought run there live.1 call stored').1, frame, ?_, pfc, paused ▸ F.commands, ?_, ?_, ?_, rfl⟩
    · change unrecorded s.pfc = _; rw [F.port]; exact port
    · change _ = (s.in_service.map UScalar.val).toList.head?
      cases s.in_service <;> rfl
    · rw [parked]
      change Resumed a _ _ _ _ ((s.queue.contents.map UScalar.val).map _) _ _ _ _ _ _ _ _ _ _
      rw [List.map_map]; exact F.resumed
    · have state : erase s' = { erase s with
          generators := keptSenders after
          pfc := some { bare with paused_by_controller := sets, pause_parked := left } } := by
        rw [F.row]; simp only [erase]; rw [(link' sets left).1]
      have woke : N.wake = wake := by simp only [N, row]; rw [F.row]
      rw [woke]
      simp only [N, rest, state]
      rfl

end DispatchProof.HostArm
