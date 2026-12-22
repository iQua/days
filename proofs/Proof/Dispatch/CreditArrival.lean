import Proof.Dispatch.Restart

/-! # The arrival of a credit return, as a case of `host_remote_arrival`

The credits go back to the counter of the host's link. If the first packet of the queue is
now paid for and the transmitter is idle, the host wakes it. The queue pairs that waited for
credits and can now pay for their next packet leave the parked sets and start again. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The counter, without the packet records -/

/-- The refund does not read the HPCC records of the port, and keeps them. -/
theorem refund_bare {link link1 : image.HostPfcState} {node : event.NodeId} {egress : event.LinkId}
    {header : image.CreditReturnHeader} {credit : image.CreditEgressState}
    (run : scalar.host.refund link node egress header = ok (.Ok credit, link1)) :
    link1.pause_parked = link.pause_parked ∧
      ∃ bare bare1, unrecorded (some link) = some bare ∧
        scalar.host.refund bare node egress header = ok (.Ok credit, bare1) ∧
        bare1.pause_parked = link.pause_parked ∧ ∀ sets,
          unrecorded (some { link1 with pause_parked := sets }) = some { bare1 with pause_parked := sets } ∧
            recordsOf (some { link1 with pause_parked := sets }) = recordsOf (some link) := by
  obtain ⟨paused, parked, extra⟩ := link
  unfold scalar.host.refund image.HostPfcState.credit_state_mut at run
  cases extra with
  | none => simp at run
  | some extra =>
  cases extra with
  | Hpcc _ => simp at run
  | Credit c =>
    dsimp only at run
    simp only [bind_ok] at run
    obtain ⟨⟨r, c1⟩, pay, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    cases same run
    refine ⟨rfl, _, ⟨paused, parked, some (.Credit credit)⟩, rfl, ?_, rfl, fun _ => ⟨rfl, rfl⟩⟩
    unfold scalar.host.refund image.HostPfcState.credit_state_mut
    simp [pay]
  | CreditHpcc c h =>
    dsimp only at run
    simp only [bind_ok] at run
    obtain ⟨⟨r, c1⟩, pay, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    cases same run
    refine ⟨rfl, _, ⟨paused, parked, some (.CreditHpcc credit { h with live_int := alloc.vec.Vec.new _ })⟩, rfl, ?_, rfl,
      fun _ => ⟨rfl, rfl⟩⟩
    unfold scalar.host.refund image.HostPfcState.credit_state_mut
    simp [pay]

/-! ## The step of the protocol -/

/-- The parked pairs whose next packet the credits pay for leave the parked sets, in the
    order of the flows. -/
def Unparks (node : event.NodeId) (credit : image.CreditEgressState)
    (parked : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize)
    (gens : stage_index.ProbedTable image.FlowGeneratorState) (pairs : Option roce_selective.HostSelectiveRoceState)
    (positions : alloc.vec.Vec Usize)
    (left : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize) : Prop :=
  ∃ waits able sorted, scalar.credit.parked parked = ok waits ∧
    scalar.credit.wakeups node credit (alloc.vec.Vec.deref waits) gens pairs = ok (.Ok able, gens) ∧
    core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize)
      (alloc.vec.Vec.deref_mut able).1 = ok sorted ∧
    scalar.credit.take_all (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut able).2 sorted)) parked = ok (positions, left)

/-- `restart_all` for a list of positions, as the credit arm calls it. -/
abbrev restartListed (a : Raw) (net : image.SimulationImage) (gens : stage_index.ProbedTable image.FlowGeneratorState)
    (pairs : Option roce_selective.HostSelectiveRoceState) (positions : alloc.vec.Vec Usize) :=
  scalar.pfc.resume.restart_all
    scalar.host.TransitionState.restart_parked.closure.Insts.CoreOpsFunctionFnMutTupleOptionUsize
    scalar.host.TransitionState.restart_parked.closure_1.Insts.CoreOpsFunctionFnTupleFlowIdResultU8ExecutionError
    a net.stop_time_ns gens pairs (positions, 0#usize) net
    (alloc.vec.Vec.new mechanism_trace.MechanismTransitionRecord) (alloc.vec.Vec.new (event.PayloadId × U64))

/-- **What a credit return does to its host.** The run fixes the packet with its header
    (`sent`). No packet joins the queue. The host claims the wake-up of its transmitter for
    the first packet, if the credits pay for it. -/
def creditReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header link credit link1 candidate busy ready wake positions left after records timers,
      Brings sent a packet ∧ packet.kind = .CreditReturn header ∧
      input.privateState.rest.state.pfc = some link ∧
      scalar.host.refund link a.target input.privateState.rest.state.egress_link header = ok (.Ok credit, link1) ∧
      candidate.map UScalar.val = (if input.privateState.waiting.head?.any (affords credit)
        then input.serviceQueue.head? else none) ∧
      busy.map UScalar.val = input.committedService.head? ∧
      scalar.credit.claim candidate busy input.privateState.wake = ok (ready, wake) ∧
      Unparks a.target credit link1.pause_parked (lentSenders input.privateState.rest.state.generators)
        input.privateState.rest.state.roce_selective positions left ∧
      restartListed a input.privateState.rest.net (lentSenders input.privateState.rest.state.generators)
        input.privateState.rest.state.roce_selective positions = ok (.Ok (), after, records, timers) ∧
      plan = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                  generators := keptSenders after, pfc := some { link1 with pause_parked := left } } }
               wake := wake, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩
               ops := restartOps a.target a.key.time_ns ready timers.val } ∧
      timer = none

/-! ## The shipped dispatch -/

/-- **`host_remote_arrival` sends a credit return to its handler.** -/
theorem credit_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.CreditReturnHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (credits : e.descriptor.kind = .CreditReturn header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_credit_return_arrival x node a header blank = ok (.Ok (), y, out) := by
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
    rw [credits] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, credits] at run
    exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, credits] at run
    exact run

/-! ## The handler -/

/-- The end of a packet changes nothing that a queue shows. -/
theorem drop_same {m m' : Nat → Option (StoreSpec.Entry image.PacketDescriptor)} {p q : Nat} {b : Bool}
    {e : StoreSpec.Entry image.PacketDescriptor} (drops : StoreSpec.drop m q b = .ok m') (left : m' p = some e) :
    ∃ e0, m p = some e0 ∧ resident e0 = resident e ∧ e0.descriptor = e.descriptor := by
  by_cases other : p = q
  · subst other
    unfold StoreSpec.drop at drops
    cases was : m p with
    | none => rw [was] at drops; cases drops
    | some e0 =>
      rw [was] at drops
      cases drops
      refine ⟨e0, rfl, ?_⟩
      unfold StoreSpec.settle at left
      split at left <;> simp_all [StoreSpec.Map.put, StoreSpec.Map.erase] <;> subst left <;> exact ⟨rfl, rfl⟩
  · exact ⟨e, (drop_other drops other).symm.trans left, rfl, rfl⟩

/-- **The head of the queue**, read after the credit packet has ended. -/
theorem head_paid {x : Rust} {ps : packet_store.PacketStore scalar.ResidentPacket} {k : Nat}
    (store : StoreProof.StoreInv StoreProof.payloadOf ps)
    (drops : StoreSpec.drop (packets x) k false = .ok (packets { x with packets := ps })) {q : Contents}
    {credit : image.CreditEgressState} {hit : Option (event.PayloadId × U64)} {candidate : Option event.PayloadId}
    (run : scalar.pfc.host.credit_head hostQueue
      scalar.host.TransitionState.receive_credit.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultPacketDescriptorExecutionError
      q credit ps = ok (.Ok hit))
    (named : core.option.Option.map
      scalar.host.TransitionState.receive_credit.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairPayloadIdU64PayloadId
      hit () = ok candidate) :
    candidate.map UScalar.val = if (seenOf x q.contents).head?.any (affords credit)
      then (q.contents.map UScalar.val).head? else none := by
  have which := head_affords (HPCC := false) (x := { x with packets := ps }) store (hit := hit) (q := q) (credit := credit) run
  unfold scalar.pfc.host.credit_head at run
  rw [head_read, bind_ok] at run
  rw [seenOf, List.head?_map] at which ⊢
  rw [List.head?_map]
  cases first : q.contents.head? with
  | none =>
    rw [first] at run; cases same run
    simp only [core.option.Option.map, ok.injEq] at named
    simp [← named]
  | some id =>
  rw [first] at run which
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok d =>
  obtain ⟨e, stored, _⟩ := packet_read (x := { x with packets := ps }) store read
  obtain ⟨e0, was, shows, _⟩ := drop_same drops stored
  simp only [Option.map_some, stored, shows, was] at which ⊢
  rw [← which]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨n, _, run⟩ := bound run
  obtain ⟨o, fit, run⟩ := bound run
  cases same run
  simp only [core.bool.Bool.then_some] at fit
  split at fit <;> cases same fit
  · obtain ⟨_, eq, named⟩ := bound named
    cases same eq; cases same named; rfl
  · simp only [core.option.Option.map, ok.injEq] at named
    simp [← named]

/-- **What a successful `host_credit_return_arrival` did.** -/
structure Repaid (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (header : image.CreditReturnHeader)
    (s s' : image.HostState) (link link1 : image.HostPfcState) (credit : image.CreditEgressState)
    (candidate ready : Option event.PayloadId) (wake : Bool) (positions : alloc.vec.Vec Usize)
    (left : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize)
    (after : stage_index.ProbedTable image.FlowGeneratorState)
    (records : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord)
    (timers : alloc.vec.Vec (event.PayloadId × U64)) (cursor : U64) (blank out : Children) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  port : s.pfc = some link
  refund : scalar.host.refund link node.id s.egress_link header = ok (.Ok credit, link1)
  first : candidate.map UScalar.val = (if (seenOf x s.queue.contents).head?.any (affords credit)
    then (s.queue.contents.map UScalar.val).head? else none)
  claim : scalar.credit.claim candidate s.in_service s.tx_ready_pending = ok (ready, wake)
  unparks : Unparks node.id credit link1.pause_parked (lentSenders s.generators) s.roce_selective positions left
  restarts : restartListed a x.image (lentSenders s.generators) s.roce_selective positions = ok (.Ok (), after, records, timers)
  sends : scalar.pfc.resume.issue a s.next_origin_seq ready (alloc.vec.Vec.deref timers) blank = ok (.Ok (), cursor, out)
  row : s' = { s with generators := keptSenders after, tx_ready_pending := wake, next_origin_seq := cursor
                      pfc := some { link1 with pause_parked := left } }
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val s'
  slots : layout y.hosts = layout x.hosts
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
  /-- The call records nothing. -/
  silent : Completion.ledger y = Completion.ledger x

theorem repaid {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {header : image.CreditReturnHeader}
    {blank out : Children} (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_credit_return_arrival x node a header blank = ok (.Ok (), y, out)) :
    ∃ s s' link link1 credit candidate ready wake positions left after records timers cursor,
      Repaid x y node a header s s' link link1 credit candidate ready wake positions left after records timers
        cursor blank out := by
  unfold scalar.host.TransitionState.host_credit_return_arrival at run
  obtain ⟨⟨r, x1⟩, mark, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  have mark' : scalar.TransitionState.mark_terminal_mode false x a.payload = ok (.Ok (), x1) := by
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  obtain ⟨⟨ps, rfl⟩, store1, ends⟩ := SourceTick.retired store mark'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry, lift] at run
  obtain ⟨⟨r, x2⟩, receive, rest⟩ := bound run
  clear run
  cases r with
  | Err e => simp at rest
  | Ok out2 =>
  obtain ⟨ready, positions⟩ := out2
  simp only [uncurry, bind_ok, bind_tc_ok] at rest
  have run := rest
  clear rest
  obtain ⟨⟨r, x3, records, out3⟩, restart, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry, lift] at run
  -- The counter, the head of the queue and the parked sets.
  unfold scalar.host.TransitionState.receive_credit at receive
  obtain ⟨⟨r, back⟩, lend, receive⟩ := bound receive
  cases r with
  | Err e => simp at receive
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, host, vgens, vpfc, vsel, vlink, vbusy, vwake, vqueue, vpackets, vseq, put⟩ := senders_lent (x := { x with packets := ps }) whole lend
  try simp only [uncurry] at receive
  cases port : v.pfc with
  | none => rw [port] at receive; cases same receive
  | some link =>
  rw [port] at receive
  try dsimp only at receive
  obtain ⟨⟨r, link1⟩, refund, receive⟩ := bound receive
  cases r with
  | Err e => simp at receive
  | Ok credit =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry, lift] at receive
  obtain ⟨r, head, receive⟩ := bound receive
  cases r with
  | Err e => simp at receive
  | Ok hit =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry, lift] at receive
  obtain ⟨candidate, named, receive⟩ := bound receive
  obtain ⟨⟨ready1, wake⟩, claim, receive⟩ := bound receive
  obtain ⟨waits, parked, receive⟩ := bound receive
  try dsimp only at receive
  obtain ⟨⟨r, gens1⟩, able, receive⟩ := bound receive
  cases r with
  | Err e => simp at receive
  | Ok selected =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry, lift] at receive
  obtain ⟨sorted, sort, receive⟩ := bound receive
  obtain ⟨⟨positions1, left⟩, take, receive⟩ := bound receive
  obtain rfl : gens1 = v.generators := by
    unfold scalar.credit.wakeups at able
    obtain ⟨_, _, able⟩ := bound able
    cases same able; rfl
  cases same receive
  -- The restarts.
  unfold scalar.host.TransitionState.restart_parked at restart
  obtain ⟨⟨r, back2⟩, lend2, restart⟩ := bound restart
  cases r with
  | Err e => simp at restart
  | Ok p =>
  obtain ⟨w, index2⟩ := p
  obtain ⟨hs1, eq1, slots1, own1⟩ := put v.generators wake v.next_origin_seq (some { link1 with pause_parked := left })
  try dsimp only at eq1 own1
  rw [eq1] at lend2 restart
  obtain ⟨s1, host1, wgens, wpfc, wsel, wlink, wbusy, wwake, wqueue, wpackets, wseq, put2⟩ := senders_lent (x := { { x with packets := ps } with hosts := hs1 }) whole lend2
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp host
  have host1 : (states hs1)[node.state_slot.val]? = some s1 := host1
  rw [own1] at host1
  obtain rfl : _ = s1 := Option.some.inj ((List.getElem?_set_self inside).symm.trans host1)
  try simp only [uncurry] at restart
  obtain ⟨⟨r, after, records1, timers⟩, all, restart⟩ := bound restart
  cases r with
  | Err e => simp at restart
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry, lift] at restart
  obtain ⟨⟨r2, cursor, out4⟩, sends, restart⟩ := bound restart
  try dsimp only at restart
  obtain ⟨hs2, eq2, slots2, own2⟩ := put2 after w.tx_ready_pending cursor w.pfc
  cases same restart
  have eq2 := eq2
  try dsimp only at eq2 own2
  -- The trace, if there is one.
  rw [eq2] at run
  obtain ⟨trace, eq⟩ : ∃ trace, (({ { x with packets := ps } with hosts := hs2, mechanism_transitions := trace } : Rust),
      out3) = (y, out) := by
    obtain ⟨b, _, run⟩ := bound run
    split at run
    · obtain ⟨⟨t, _⟩, _, run⟩ := bound run
      cases same run; exact ⟨_, rfl⟩
    · cases same run; exact ⟨_, rfl⟩
  cases eq
  refine ⟨s, _, link, link1, credit, candidate, ready, wake, positions, left, after, records, timers, cursor,
    host, vpfc.symm.trans port, vlink ▸ refund, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, store1, ends, rfl⟩
  · rw [← vqueue]; rw [vpackets] at head; exact head_paid store1 ends head named
  · rw [← vbusy, ← vwake]; exact claim
  · rw [← vgens, ← vsel]; exact ⟨waits, selected, sorted, parked, able, sort, take⟩
  · rw [wgens, wsel] at all; exact vgens ▸ all
  · rw [← vseq]; exact (show w.next_origin_seq = v.next_origin_seq from wseq) ▸ sends
  · change states hs2 = _
    rw [own2]
    change (states hs1).set _ _ = _
    rw [own1, List.set_set, wwake, wpfc]
  · exact slots2.trans slots1

/-! ## The case -/

/-- The packet of the event is a credit return. -/
def Repays (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .CreditReturn header

/-- **A credit return at a host** is the step `creditReplies`, on the shipped
    `host_remote_arrival`, in every run. `replies` is the step of the whole arm. -/
theorem credit_return {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, creditReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached) (tokens : Tokens image net)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Repays := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored', credits⟩ := case
  obtain ⟨s, s', link, link1, credit, candidate, ready, wake, positions, left, after, records, timers, cursor, F⟩ :=
    repaid real.whole real.store (credit_routed real.store stored' credits ran)
  have still := run.still there
  have counted := at_host still.counted F.host
  have R := restarted_all F.restarts counted
  obtain ⟨rows, batch, wires, rings⟩ := resumed F.sends
  have list : (alloc.vec.Vec.deref timers).val = timers.val := by simp [alloc.vec.Vec.deref]
  rw [list] at wires rings
  obtain ⟨parked, bare, bare1, port, refund, parked1, sets⟩ := refund_bare F.refund
  have rests : Restarts s.roce_selective s.generators.val s'.generators.val timers.val := by rw [F.row]; exact R
  have records' : recordsOf s'.pfc = recordsOf s.pfc := by rw [F.row, F.port]; exact (sets left).2
  have count : cursor.val = s.next_origin_seq.val + (restartOps a.target a.key.time_ns ready timers.val).length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := n.state_slot.val) (s := s) (s' := s') (by rw [F.row]) records' rests.flows
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored']; rfl)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, credits, kindOf]
  refine answering (SPRAY := SPRAY) (mark := none) (reply := none) (echoes := false) (later := [])
    (ops := restartOps a.target a.key.time_ns ready timers.val) (rows := rows) (req := none) (timer := none)
    owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran'
    (s := s) (s' := s') ⟨F.host, F.hosts, F.slots, F.switches, F.whole.trans real.whole, F.net, F.ledger, F.flag, F.store,
      ⟨_, F.ends, by simp, rfl⟩, by rw [F.row]; rfl,
      (KeepsPaths.of F.net F.spray).weaken fun _ => False.elim, by rw [F.row], by rw [F.row], by rw [F.row],
      by rw [F.row]; exact count⟩ empty batch wires ?_
    (rests.renewed (by rw [F.row]) (by rw [F.row]; rfl) (by rw [F.row])) trivial (by rw [F.timers']; simp)
    (fun silent _ => data_effect other silent) (by simp) (by simp) (by simp)
    (fun m _ p => .inl (held_host F.host F.hosts F.switches.1 fun _ _ => by rw [records'])) ?_
    (ends := none) (logged := ⟨e, stored', .silent F.silent⟩) (now := restartOps_due)
  · intro row inside
    obtain ⟨target, plain, kind'⟩ := rings row inside
    refine ⟨target, plain, kind'.imp id fun ⟨timer, t, mem', payload⟩ => .inl ⟨timer, .inl ?_⟩⟩
    obtain ⟨g, sender, token⟩ := R.tokens t mem'
    exact payload ▸ tokens.here still (List.mem_of_getElem? F.host) sender token
  · intro R' N l new
    refine includes ⟨e.descriptor, header, bare, credit, bare1, candidate, s.in_service, ready, wake, positions, left,
      after, records, timers, (brought run there live.1 call stored').1, credits, ?_, own ▸ refund, ?_, ?_, F.claim,
      ?_, F.restarts, ?_, rfl⟩
    · change unrecorded s.pfc = _; rw [F.port]; exact port
    · change _ = if (List.head? (((s.queue.contents.map UScalar.val).map _))).any _ then _ else _
      rw [List.map_map]; exact F.first
    · change _ = (s.in_service.map UScalar.val).toList.head?
      cases s.in_service <;> rfl
    · rw [parked1, ← parked]; exact own ▸ F.unparks
    · have state : erase s' = { erase s with
          generators := keptSenders after, pfc := some { bare1 with pause_parked := left } } := by
        rw [F.row]; simp only [erase]; rw [(sets left).1]
      have woke : N.wake = wake := by simp only [N, F.row, row]
      rw [woke]
      simp only [N, rest, state]
      rfl

end DispatchProof.HostArm
