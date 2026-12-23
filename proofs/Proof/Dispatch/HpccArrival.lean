import Proof.Dispatch.HpccFeedback
import Proof.Dispatch.FeedbackArrival
import Proof.Dispatch.StagePair

/-! # HPCC feedback, as a case of `host_remote_arrival`

`hpcc_feedback` is the case of an HPCC ACK or NACK. The feedback packet brings the INT record
of the data that it answers. The host takes it out of its table, and the pair reacts to it
(`HpccFeedback.lean`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The packet is HPCC feedback with this header. -/
def HpccSays (kind : image.PacketKind) (header : image.RoceAckHeader) (nack : Bool) : Prop :=
  kind = if nack then .HpccNack header else .HpccAck header

/-- **What HPCC feedback does to its host.** `carried` is the INT record that the packet
    brought. The first pair of the packet's flow reacts, and no packet joins the queue.
    If this ends the pair, the stages that were waiting for it start. -/
def hpccReplies (sent : Sent) (carried : Carried) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header nack hops position i g out c ms first, Brings sent a packet ∧ HpccSays packet.kind header nack ∧
      carried a.payload.val a.target.val = some hops ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      HpccReacts a.target input.privateState.rest.net packet header nack hops input.privateState.rest.state.pfc position g a out ∧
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

/-- **`host_remote_arrival` sends HPCC feedback to its handler**, in a run with HPCC. -/
theorem hpcc_routed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceAckHeader}
    {nack : Bool} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (spoken : HpccSays e.descriptor.kind header nack)
    (run : scalar.host.TransitionState.host_remote_arrival true SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_hpcc_feedback_arrival x node a e.descriptor header nack blank =
      ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  unfold HpccSays at spoken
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
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spoken, ite_true] at run
      obtain ⟨r3, _, run⟩ := bound run
      cases r3 with
      | Err e => simp at run
      | Ok _ => simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spoken, ite_true] at run
      obtain ⟨r3, _, run⟩ := bound run
      cases r3 with
      | Err e => simp at run
      | Ok _ => simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run

/-- The packet of the event is HPCC feedback. -/
def HpccFeedback (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header nack, packets x a.payload.val = some e ∧ HpccSays e.descriptor.kind header nack

/-- **A pair whose last byte is acknowledged** is done and has no timer. -/
theorem HpccReacts.quits {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {hops : Hops} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out : HpccReaction} {q : hpcc.HpccGenerator} {now : U64} {ack : Nat} {turned : Bool}
    {timers : scalar.hpcc.FeedbackTimers} {sel : Option roce_selective.HostSelectiveRoceState}
    (run : HpccReacts node net packet header nack hops pfc position g a out)
    (P : HpccReacted g out.generator q out.sender now ack turned timers) (counted : Counted sel out.generator)
    (ended : out.ended ≠ none) : Idle out.generator ∧ armedOf sel out.generator = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ends, _⟩ := run
  have full : out.sender.pacer.total_bytes.val ≤ out.sender.snd_una.val := by
    by_contra not
    exact ended (ends.trans (if_neg fun both => not both.2))
  refine ⟨P.done full, ?_⟩
  have within : out.generator.bytes_emitted.val ≤ out.sender.pacer.total_bytes.val := by
    unfold Counted at counted
    rw [P.after] at counted
    exact counted.1.within
  unfold armedOf
  rw [P.after]
  exact if_neg (by simp only [decide_eq_true_eq]; omega)

/-- **HPCC feedback at a host** is the step `hpccReplies`, on the shipped
    `host_remote_arrival`, in every run with HPCC. PFC may be on or off. -/
theorem hpcc_feedback {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival true SPRAY)) (plain : SPRAY = false)
    (includes : ∀ {input a plan timer}, hpccReplies fix.content fix.carried .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival HpccFeedback := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this plain
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, nack, stored, spoken⟩ := case
  obtain ⟨x1, mid, s, s', i, g, position, hops, cursor, out, F, follow⟩ := hpcc_fed real.whole real.store
    (hpcc_routed real.store stored spoken ran)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have brings := F.brings
  have others' := F.records
  rw [named] at brings others'
  have sent := F.sent
  rw [own] at sent
  obtain ⟨rows, batch, wires, rings⟩ := asked sent
  let ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
  have count : cursor.val = s.next_origin_seq.val + ops.length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  obtain ⟨q, P⟩ := F.reacts.keeps
  have still := run.still there
  have inside := List.mem_of_getElem? F.host
  have sender := List.mem_of_getElem? F.generator
  have other : (image.packetIdentity out.sender.pacing_timer_payload.val).kind = .rocePacingTimer := by
    rw [P.token]; exact given.hpcc_token still inside sender P.before
  have flows : g.flow = e.descriptor.flow := found_flow still F.host F.index F.first F.generator
  have edge := edge_here still inside sender (n := header.acknowledgment.val) (by
    rw [flows]
    exact edged_here run (fun t is => Edges.bounded t ((sized t).1 is)) there stored (by
      unfold HpccSays at spoken
      cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at spoken <;> simp [factsOf, edgeOf, spoken]))
    (by unfold grid; rw [P.before])
  obtain ⟨fixed, over, counted⟩ := P.renews edge (at_host still.counted F.host g sender)
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have away := not_waiting mem kindN sync F.host live.1 (by change kind a.kind = _; rw [call]; rfl)
  -- The arriving packet does not wait, so the records of the queue stay.
  have records : DispatchProof.SwitchArm.shown (s'.queue.contents.map (·.val)) (recordsOf s'.pfc) =
      DispatchProof.SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc) := by
    funext p
    unfold DispatchProof.SwitchArm.shown
    rw [F.row]
    dsimp only
    split
    · rename_i waits; exact others' p fun eq => away (eq ▸ waits)
    · rfl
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
  obtain ⟨c, ms, q, last, step, T⟩ := followed
    (A.supplied (supplied_start mem kindN begin'.nodes begin'.small begin'.lone sync still F.host F.index) index1 senders rfl counted1
      (renewed.unreleased (show Unreleased s.generators.val s.stages.val from at_host still.unreleased F.host)) keyed_none (by simp)) own host1 index1 follow
  have rest : (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s').rest =
      { (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest with state := erase s' } := by
    simp only [row, records, flows_of F.generator (show s'.generators = _ by rw [F.row]) P.flow]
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
    unfold HpccSays at spoken
    cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at spoken <;> rw [spoken] <;> rfl
  have sel : s'.roce_selective = s.roce_selective := by rw [F.row]
  have does : replies .host input a (withStarts first i c ms) _ :=
    includes ⟨e.descriptor, header, nack, hops, position, i, g, { out with pfc := unrecorded out.pfc }, c, ms, first,
      (brought run there live.1 call stored).1, spoken, brought_record run there live.1 call mem owner kindN F.host brings,
      F.index, F.first, F.generator,
      own ▸ F.reacts, rfl, sel ▸ step, rfl, rfl⟩
  have distinct' := given.distinct still inside
  obtain ⟨others, old', new⟩ := one_timer (sel := s.roce_selective) distinct' F.generator P.flow
  have distinct1 := flows_apart senders distinct'
  have mine : out.generator ∈ s'.generators.val := written_here F.generator (by rw [F.row])
  have quits : ms ≠ [] → Idle out.generator ∧ armedOf s.roce_selective out.generator = none := fun some' =>
    F.reacts.quits P (sel ▸ counted1 _ mine) (step.ended some')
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
    (fun m declared p => ?_) ?_
  · intro row inside
    obtain ⟨target, plain, timer, token⟩ := rings row inside
    exact ⟨target, plain, .inr (timer.imp_left fun is => ⟨is, token ▸ other⟩)⟩
  · cases out.timers.superseded_ns with
    | none => trivial
    | some t => exact ⟨congrArg UScalar.val own.symm, rfl, rfl⟩
  · rw [armed_row]
    refine Eq.mpr (congrArg₂ (Swap _ _ · · _ _) old' new) ?_
    exact P.swap
  · by_cases here : m.kind = .host ∧ m.stateSlot = n.state_slot.val ∧ a.payload.val = p
    · exact .inr ⟨private_slot owned declared mem (here.1.trans kindN.symm) here.2.1,
        .inr ⟨.inl (by change kind a.kind = _; rw [call]; rfl), here.2.2⟩⟩
    · refine .inl (held_host F.host F.hosts F.switches.1 fun kind' slot => ?_)
      rw [F.row]
      exact others' p fun eq => here ⟨kind', slot, eq.symm⟩
  · intro R N l new'
    have wake : N.wake = R.wake := by change s'.tx_ready_pending = s.tx_ready_pending; rw [F.row]
    rw [wake, show N.rest = { R.rest with state := erase s' } from rest, ← state]
    exact does

end DispatchProof.HostArm
