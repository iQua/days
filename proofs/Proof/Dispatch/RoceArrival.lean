import Proof.Dispatch.RoceTimer
import Proof.Dispatch.Selecting
import Proof.Dispatch.StagePair
import Proof.Words

/-! # The arrival of RoCE feedback, as a case of `host_remote_arrival`

`roce_feedback` is the case of a Go-back-N ACK or NACK. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step of the protocol -/

/-- The packet is Go-back-N feedback with this header. -/
def Says (kind : image.PacketKind) (header : image.RoceAckHeader) (nack : Bool) : Prop :=
  kind = if nack then .RoceNack header else .RoceAck header

/-- **What RoCE feedback does to its host.** The run fixes the packet
    with its header (`sent`). The first pair of the packet's flow reacts, and no
    packet joins the queue. If this ends the pair, the stages that were waiting for it start. -/
def roceReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header nack cls position i g out c ms first, Brings sent a packet ∧ Says packet.kind header nack ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      scalar.image_flow_priority input.privateState.rest.net packet.flow = ok (.Ok cls) ∧
      Reacts a.target input.privateState.rest.net.stop_time_ns cls packet header nack
        input.privateState.rest.state.pfc position g a out ∧
      first = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                    generators := input.privateState.rest.state.generators.set position out.generator
                    pfc := out.pfc } }
                wake := input.privateState.wake, waiting := input.privateState.waiting
                join := ⟨false, [], [], [], input.serviceQueue⟩
                ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
                ends := some .Feedback } ∧
      PairFollows input.privateState.rest.net a.target a.key.time_ns input.privateState.rest.state.roce_selective out.ended packet
        (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧
      timer = out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩

/-! ## The shipped dispatch -/

/-- **`host_remote_arrival` sends RoCE feedback to its handler**, also in a run with
    selective RoCE. -/
theorem roce_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceAckHeader}
    {nack : Bool} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (spoken : Says e.descriptor.kind header nack)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_roce_feedback_arrival x node a e.descriptor header nack blank =
      ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  unfold Says at spoken
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      rw [spoken] at selective
      cases same selective
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
      obtain ⟨r2, _, run⟩ := bound run
      cases r2 with
      | Err e => simp at run
      | Ok flow =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spoken] at run
      exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spoken] at run
      exact run

/-- The search in a table of records always ends. -/
private theorem searched {items : Slice roce_selective.RoceSelectiveSenderState} {flow : event.FlowId} : ∀ (n : Nat) (low high : Usize),
    high.val - low.val ≤ n → high.val ≤ items.val.length → scalar.flow_position_loop
      roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow low high ⦃ res => res.1 = flow ⦄ := by
  intro n
  induction n with
  | zero =>
    intro low high far _
    rw [scalar.flow_position_loop]
    rw [ite_eq_right (by scalar_tac)]
    simp
  | succ n ih =>
    intro low high far room
    rw [scalar.flow_position_loop]
    split
    · step as ⟨i, hi⟩
      step as ⟨half, hh⟩
      step as ⟨middle, hm⟩
      step as ⟨t, ht⟩
      simp only [roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, bind_ok]
      split
      · step as ⟨next, hn⟩
        exact ih next high (by scalar_tac) room
      · exact ih low middle (by scalar_tac) (by scalar_tac)
    · simp

/-- The engine's own search in a table of records always ends. -/
theorem search_ends (state : roce_selective.HostSelectiveRoceState) (flow : event.FlowId) :
    ∃ o, scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow
      state.senders flow = ok o := by
  obtain ⟨⟨f, low⟩, loop, _⟩ := Protocols.success (searched (items := state.senders) (flow := flow) _ 0#usize
    (Slice.len state.senders) (Nat.le_refl _) (by simp))
  unfold scalar.flow_position
  dsimp only
  rw [loop, bind_ok]
  simp only [uncurry]
  split
  · rename_i inside
    obtain ⟨t, read, _⟩ := Protocols.success (Slice.index_usize_spec state.senders low (by simpa [UScalar.lt_equiv] using inside))
    rw [read, bind_ok]
    simp only [roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, bind_ok,
      event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]
    split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- So the search for a record of the flow always ends. -/
theorem record_search_ends (sel : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) :
    ∃ found, scalar.selective.find_sender sel flow = ok found := by
  cases sel with
  | none => exact ⟨_, rfl⟩
  | some state =>
    obtain ⟨o, search⟩ := search_ends state flow
    unfold scalar.selective.find_sender
    dsimp only
    rw [search, bind_ok]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some position =>
      obtain ⟨t, at', _⟩ := position_flow search
      dsimp only
      unfold Slice.index_usize
      rw [show state.senders[position]? = some t from at', bind_ok]
      exact ⟨_, rfl⟩

/-- **A flow without a record**, for the engine's own search. -/
theorem unrecorded_bare {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    (none' : Edges.Unrecorded sel flow) : Bare sel flow := by
  cases sel with
  | none => exact ⟨_, rfl⟩
  | some state =>
    unfold Bare scalar.selective.find_sender_mut
    dsimp only
    obtain ⟨o, search⟩ := search_ends state flow
    rw [search, bind_ok]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some position =>
      obtain ⟨t, at', named⟩ := position_flow search
      exact absurd (same named ▸ List.mem_map_of_mem (List.mem_of_getElem? at')) (none' _ rfl)

/-- **The counters after the reaction.** Without a selective record they are those of the pair. -/
theorem Reacted.renews {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {sel : Option roce_selective.HostSelectiveRoceState} {ack : Nat} (P : Reacted g g' r r' ack) (bare : Bare sel g.flow)
    (edge : Edge r.pacer.mtu_bytes.val r.pacer.total_bytes.val ack) (counted : Counted sel g) : fixedOf g' = fixedOf g ∧ (Idle g → Idle g') ∧ Counted sel g' := by
  obtain ⟨back, none'⟩ := bare
  unfold Counted at counted ⊢
  rw [P.before] at counted
  rw [P.after]
  dsimp only at counted ⊢
  obtain ⟨counts, una, next, order⟩ := counted.1 back none'
  obtain ⟨_, _, _, _, _, header, _, _, _, rfl, react⟩ := P.moved
  obtain ⟨una', next', order'⟩ := Edges.acks_at_edges react una next edge
  have ends : Idle g → r'.pacer.total_bytes.val ≤ r'.snd_una.val := fun idle => by
    rw [P.keeps.total]; exact (counts.all idle).trans P.keeps.una
  refine ⟨?_, fun idle => P.done (ends idle), fun _ _ => ⟨⟨?_, fun idle => (P.just idle).elim id ends⟩, ?_, ?_, order' order⟩, fun s back' some' => ?_⟩
  · simp only [fixedOf, P.before, P.after, P.flow, P.keeps.token, P.keeps.mtu, P.keeps.total]
  · rw [P.bytes, P.keeps.total]; exact counts.within
  · rw [P.keeps.mtu, P.keeps.total]; exact una'
  · rw [P.keeps.mtu, P.keeps.total]; exact next'
  · rw [P.flow, none'] at some'
    cases same some'

/-- The packet of the event is Go-back-N feedback. -/
def Feedback (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header nack, packets x a.payload.val = some e ∧ Says e.descriptor.kind header nack

/-- **A pair whose last byte is acknowledged** is done and has no timer. -/
theorem Reacts.quits {node : event.NodeId} {stop : U64} {cls : U8} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {a : Raw} {out : Reaction} {ack : Nat}
    {sel : Option roce_selective.HostSelectiveRoceState} (run : Reacts node stop cls packet header nack pfc position g a out)
    (P : Reacted g out.generator r out.sender ack) (bare : Bare sel out.generator.flow) (counted : Counted sel out.generator)
    (ended : out.ended ≠ none) : Idle out.generator ∧ armedOf sel out.generator = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ends⟩ := run
  have full : out.sender.pacer.total_bytes.val ≤ out.sender.snd_una.val := by
    by_contra not
    exact ended (ends.trans (if_neg fun both => not both.2))
  refine ⟨P.done full, ?_⟩
  obtain ⟨back, none'⟩ := bare
  have within : out.generator.bytes_emitted.val ≤ out.sender.pacer.total_bytes.val := by
    unfold Counted at counted
    rw [P.after] at counted
    exact (counted.1 back none').1.within
  unfold armedOf
  rw [P.after]
  dsimp only
  rw [recordFor_none none']
  exact if_neg (by simp only [decide_eq_true_eq]; omega)

/-- **RoCE feedback at a host** is the step `roceReplies`, on the shipped
    `host_remote_arrival`. PFC may be on or off. `replies` is the step of the whole arm, and
    the state and the event fix it (`once`). -/
theorem roce_feedback {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (includes : ∀ {input a plan timer}, roceReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (separate : Edges.Separate net) (selecting : SPRAY = true → Selecting net)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Feedback := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, nack, stored, spoken⟩ := case
  obtain ⟨x1, mid, s, s', i, g, position, cls, cursor, out, F, follow⟩ := fed real.whole real.store
    (roce_routed real.store stored spoken ran)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have sent := F.sent
  rw [own] at sent
  obtain ⟨rows, batch, wires, rings⟩ := asked sent
  let ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
  have count : cursor.val = s.next_origin_seq.val + ops.length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  obtain ⟨r, P⟩ := F.pair
  have still := run.still there
  have inside := List.mem_of_getElem? F.host
  have sender := List.mem_of_getElem? F.generator
  have other : (image.packetIdentity out.sender.pacing_timer_payload.val).kind = .rocePacingTimer := by
    rw [P.keeps.token]; exact given.token still inside sender P.before
  have flows : g.flow = e.descriptor.flow := found_flow still F.host F.index F.first F.generator
  have cumulative : Edges.Cumulative net g.flow := by
    rw [flows]
    refine Edges.cumulative_feedback separate (factsOf e.descriptor) ((run.fits there a.payload.val _
      (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)).imp_right (sized _).1) ?_ header.acknowledgment.val ?_ <;>
    · unfold Says at spoken
      cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at spoken <;> simp [factsOf, edgeOf, kindOf, spoken]
  have single : Bare s.roce_selective g.flow := unrecorded_bare (cumulative.unrecorded still
    (by unfold others; rw [List.getElem?_mapIdx, F.host]; rfl))
  -- A sprayed image has no such sender.
  obtain rfl : SPRAY = false := by
    cases on : SPRAY with
    | false => rfl
    | true => exact absurd cumulative ((selecting on).recorded still F.host sender P.before)
  have edge := edge_here still inside sender (n := header.acknowledgment.val) (by
    rw [flows]
    exact edged_here run (fun t is => Edges.bounded t ((sized t).1 is)) there stored (by
      unfold Says at spoken
      cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at spoken <;> simp [factsOf, edgeOf, spoken]))
    (by unfold grid; rw [P.before])
  obtain ⟨fixed, over, counted⟩ := P.renews single edge (at_host still.counted F.host g sender)
  -- The stages that start after the reaction.
  have host1 : (states x1.hosts)[n.state_slot.val]? = some s' := by
    rw [F.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.host).1]
  have index1 : (indices x1.hosts)[n.state_slot.val]? = some i := by
    rw [show indices x1.hosts = indices x.hosts from congrArg Prod.fst F.indices]; exact F.index
  have senders : s'.generators.val.map fixedOf = s.generators.val.map fixedOf := by
    rw [F.row, show (s.generators.set position out.generator).val = s.generators.val.set position.val out.generator by simp]
    exact set_view F.generator fixedOf fixed
  have A : Answering (reply := none) x x1 n.state_slot.val a s s' ops (none : Option stage_index.HostStageSlot) :=
    ⟨F.host, F.hosts, F.indices, F.switches, F.whole.trans real.whole, F.net, F.ledger, F.flag, F.store,
      ⟨_, named ▸ F.ends, by simp, rfl⟩, by rw [F.row]; rfl, F.paths.weaken fun _ => False.elim, by rw [F.row], by rw [F.row], by rw [F.row],
      by rw [F.row]; exact count⟩
  have renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val none) x.tcp_sent_segments x.image n.state_slot.val s').rest :=
    renewed_one F.generator (by rw [F.row]) (by rw [F.row]) fixed over (fun _ => counted) (by rw [F.row]; rfl)
      (fun _ kind => nomatch P.before.symm.trans kind) (by rw [F.row]) (indexed := .still (by rw [F.row]; rfl) rfl)
  have counted1 : ∀ g ∈ s'.generators.val, Counted s'.roce_selective g := renewed.counted (show ∀ g ∈ s.generators.val, Counted s.roce_selective g from at_host still.counted F.host)
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  obtain ⟨c, ms, q, last, step, T⟩ := followed
    (A.supplied (supplied_start mem kindN begin'.nodes begin'.small begin'.lone sync still F.host F.index) index1 senders rfl counted1
      (renewed.unreleased (show Unreleased s.generators.val s.stages.val from at_host still.unreleased F.host)) keyed_none (by simp)) own host1 index1 follow
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := n.state_slot.val) (s := s) (s' := s') (by rw [F.row]) (by rw [F.row]; exact F.records)
    (flows_of F.generator (by rw [F.row]) P.flow)
  let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
    (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)
  let first : Plan Kept :=
    { rest := { input.privateState.rest with state := { input.privateState.rest.state with
        generators := input.privateState.rest.state.generators.set position out.generator, pfc := unrecorded out.pfc } }
      wake := input.privateState.wake, waiting := input.privateState.waiting
      join := ⟨false, [], [], [], input.serviceQueue⟩, ops := ops, ends := some .Feedback }
  have state : first.rest.state = erase s' := by rw [F.row]; rfl
  have board := A.board (sentBits := sentBits) (marks := indices x.hosts) (first := first) (i := i) (causes := noCauses)
    (answered_line A mem kindN owner sync live.1 call (by simp)) senders rfl (by rw [F.row]; rfl) state rfl
  rw [F.net, own, ← board] at step
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have back : kindOf e.descriptor.kind = .feedback := by
    unfold Says at spoken
    cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at spoken <;> rw [spoken] <;> rfl
  have sel : s'.roce_selective = s.roce_selective := by rw [F.row]
  have does : replies .host input a (withStarts first i c ms) _ :=
    includes ⟨e.descriptor, header, nack, cls, position, i, g, { out with pfc := unrecorded out.pfc }, c, ms, first,
      (brought run there live.1 call stored).1, spoken, F.index, F.first, F.generator, F.priority,
      own ▸ F.reacts, rfl, sel ▸ step, rfl, rfl⟩
  have distinct' := given.distinct still inside
  obtain ⟨others, old, new⟩ := one_timer (sel := s.roce_selective) distinct' F.generator P.flow
  have distinct1 := flows_apart senders distinct'
  have mine : out.generator ∈ s'.generators.val := written_here F.generator (by rw [F.row])
  have quits : ms ≠ [] → Idle out.generator ∧ armedOf s.roce_selective out.generator = none := fun some' =>
    F.reacts.quits P (by rw [show ({ out with pfc := unrecorded out.pfc } : Reaction).generator.flow = g.flow from P.flow]; exact single)
      (sel ▸ counted1 _ mine) (step.ended some')
  refine staging (SPRAY := false) (ends := some .Feedback) (reply := none) (echoes := false) (mark := none) (ops := ops) (rows := rows)
    (logged := by exact ⟨e, stored, F.wrote⟩)
    (now := no_wakes wires fun row inside is => by
      obtain ⟨_, _, k | k, _⟩ := rings row inside <;> rw [is] at k <;> cases k)
    (req := out.timers.superseded_ns.map fun t => ⟨n.id, out.sender.pacing_timer_payload, t⟩)
    (timer := out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩)
    owned ids distinct listed begin' (fun t => (sized t).2) run given buf held rest' sync wf live mem owner rfl role ran' A T index1 senders
    empty (by rw [F.row]; exact batch) wires ?_ renewed ?_
    F.released (fun news {_ _ _ _} _ => feedback_starts once armed kindN owner call (flow := g.flow.val)
      (by rw [listed.packet identity]; exact back) (by rw [listed.packet identity, flows]; rfl)
      (host_state mem kindN sync F.host) does (own ▸ T.begins) (by rw [state]; exact T.timers) (by rw [T.port]; exact news)
      (by rw [state]; exact T.sole distinct1) (fun entry inside => P.flow ▸ T.apart distinct1 mine (fun some' => (quits some').1) entry inside)
      others (fun seq => ?_) fun some' => new.trans (quits some').2)
    (by simp) (by simp) (by simp)
    (fun m _ p => .inl (held_host F.host F.hosts F.switches.1 fun _ _ => by rw [F.row]; exact congrFun (congrArg recordIn F.records) p)) ?_
  · intro row inside
    obtain ⟨target, plain, timer, token⟩ := rings row inside
    exact ⟨target, plain, .inr (timer.imp_left fun is => ⟨is, token ▸ other⟩)⟩
  · cases out.timers.superseded_ns with
    | none => trivial
    | some t => exact ⟨congrArg UScalar.val own.symm, rfl, rfl⟩
  · rw [armed_row]
    refine Eq.mpr (congrArg₂ (Swap _ _ · · _ _) old new) ?_
    exact F.reacts.swap P single
  · intro R N l new'
    have wake : N.wake = R.wake := by change s'.tx_ready_pending = s.tx_ready_pending; rw [F.row]
    rw [wake, show N.rest = { R.rest with state := erase s' } from rest, ← state]
    exact does

end DispatchProof.HostArm
