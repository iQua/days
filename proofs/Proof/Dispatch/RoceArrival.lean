import Proof.Dispatch.HostCase

/-! # The arrival of RoCE feedback, as a case of `host_remote_arrival`

`roce_feedback` is the case of a Go-back-N ACK or NACK. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The timers that a reaction asks for -/

/-- The emissions of `qp::timers`. -/
def asks (node : event.NodeId) (token : event.PayloadId) (tick deadline : Option U64) :
    List scalar.ChildEmission :=
  (tick.map fun t => (⟨node, .PacingTimer, token, t⟩ : scalar.ChildEmission)).toList ++
    (deadline.map fun t => (⟨node, .RetransmissionTimeout, token, t⟩ : scalar.ChildEmission)).toList

/-- A timer of this host that carries `token`. -/
def Rings (a : Raw) (token : event.PayloadId) (row : Recorded) : Prop :=
  row.event.target = a.target ∧ row.marked = false ∧
    (row.event.kind = .PacingTimer ∨ row.event.kind = .RetransmissionTimeout) ∧ row.event.payload = token

private theorem one {a : Raw} {k : event.EventKind} {token : event.PayloadId} {t seq last : U64}
    {before out : Children} (timer : k = .PacingTimer ∨ k = .RetransmissionTimeout)
    (run : scalar.switch.ChildEmission.emit { target := a.target, kind := k, payload := token, time_ns := t }
      a.target seq a before = ok (.Ok (), last, out)) :
    ∃ row : Recorded, row.wire = ⟨⟨t.val, eventPhase (kind k), a.target.val, seq.val⟩, a.target.val, kind k,
        token.val, false⟩ ∧ Rings a token row ∧ last.val = seq.val + 1 ∧
      EventProof.Wrote a row.event seq before last out := by
  obtain ⟨phase, named, wrote⟩ := emitted_one rfl run
  refine ⟨⟨⟨⟨t, phase, a.target, seq⟩, a.target, k, token⟩, none, false⟩, ?_, ⟨rfl, rfl, timer, rfl⟩,
    (wrote_spec wrote).2.1, wrote⟩
  simp only [Recorded.wire, EventProof.wire, EventProof.key]
  rw [named]

/-- **`qp::timers` on the shipped code**, for any token. -/
theorem asked {a : Raw} {token : event.PayloadId} {tick deadline : Option U64} {seq last : U64}
    {before out : Children}
    (run : scalar.qp.timers a.target a token tick deadline seq before = ok (.Ok (), last, out)) :
    ∃ rows, Batch a seq before rows last out ∧
      rows.map Recorded.wire = emits a seq.val (asks a.target token tick deadline) ∧
      ∀ row ∈ rows, Rings a token row := by
  unfold scalar.qp.timers at run
  have finish : ∀ {seq last : U64} {before out : Children},
      (match deadline with
        | none => ok (.Ok (), seq, before)
        | some t => do
          let (r, i, v) ← scalar.switch.ChildEmission.emit
            { target := a.target, kind := .RetransmissionTimeout, payload := token, time_ns := t }
            a.target seq a before
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => ok (.Ok (), i, v)
          | .Break residual => do
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame scalar.ExecutionError) residual
            ok (r, i, v)) = ok (core.result.Result.Ok (), last, out) →
      ∃ rows, Batch a seq before rows last out ∧
        rows.map Recorded.wire = emits a seq.val (asks a.target token none deadline) ∧
        ∀ row ∈ rows, Rings a token row := by
    intro seq last before out run
    cases deadline with
    | none => cases same run; exact ⟨[], .nil .., rfl, by simp⟩
    | some t =>
      obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
      cases r with
      | Err e => simp at run
      | Ok _ =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases same run
      obtain ⟨row, shape, rings, _, wrote⟩ := one (.inr rfl) send
      exact ⟨[row], .cons wrote (.nil ..), by simp [emits, asks, shape], by simpa using rings⟩
  cases tick with
  | none => exact finish run
  | some t =>
    obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨row, shape, rings, inc, wrote⟩ := one (.inl rfl) send
    obtain ⟨rows, batch, wires, all⟩ := finish run
    refine ⟨row :: rows, .cons wrote batch, ?_, ?_⟩
    · rw [List.map_cons, shape, wires, inc]
      simp only [asks, emits, Option.map_some, Option.toList_some, List.singleton_append, Option.map_none,
        Option.toList_none, List.nil_append, List.mapIdx_cons, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact rings
      · exact all r mem

/-! ## The step of the protocol -/

/-- The packet is Go-back-N feedback with this header. -/
def Says (kind : image.PacketKind) (header : image.RoceAckHeader) (nack : Bool) : Prop :=
  kind = if nack then .RoceNack header else .RoceAck header

/-- **What RoCE feedback does to its host.** `said` is the kind of each feedback packet,
    with its header. The run fixes it. The first pair of the packet's flow reacts, and no
    packet joins the queue. -/
def roceReplies (image : SimulationImage (family (Role Kept))) (said : Nat → Option RustTime.image.PacketKind) :
    Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header nack cls position i g out, said a.payload.val = some packet.kind ∧
      Says packet.kind header nack ∧ packet.id = a.payload ∧ packet.flow.val = (image.packetIdentity a.payload.val).flow ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      scalar.image_flow_priority input.privateState.rest.net packet.flow = ok (.Ok cls) ∧
      Reacts a.target input.privateState.rest.net.stop_time_ns cls packet header nack
        input.privateState.rest.state.pfc position g a out ∧
      plan = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                  generators := input.privateState.rest.state.generators.set position out.generator
                  pfc := out.pfc } }
               wake := input.privateState.wake, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩
               ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns } ∧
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

/-- The packet of the event is Go-back-N feedback. -/
def Feedback (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header nack, packets x a.payload.val = some e ∧ Says e.descriptor.kind header nack

/-- **RoCE feedback at a host** is the step `roceReplies`, on the shipped
    `host_remote_arrival`. PFC may be on or off. `replies` is the step of the whole arm.
    `releases` says that the released timer was the flow's. That it is pending comes from
    the run. -/
theorem roce_feedback {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {said : Nat → Option RustTime.image.PacketKind}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, roceReplies image said .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image fix.marks sentBits said reached)
    (releases : ∀ {x s h n a seq rows req r}, reached x s → project fix.marks a ∈ s.pending →
      n ∈ image.nodes → n.id = a.target.val →
      Answers image replies h n a (fix.marks a) (s.localState n) seq rows req r →
      FeedbackTimerEffect image n (project fix.marks a) (s.localState n) r)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Feedback := by
  intro x shown before n h a old children slot this case sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, nack, stored, spoken⟩ := case
  obtain ⟨s, s', i, g, position, cls, cursor, out, F⟩ := fed real.whole real.store
    (fun t at' => given.unstaged there t (List.mem_of_getElem? at')) (roce_routed real.store stored spoken ran)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have answers : kindOf e.descriptor.kind = .feedback := by
    unfold Says at spoken; rw [spoken]; cases nack <;> rfl
  have sent := F.sent
  rw [own] at sent
  obtain ⟨rows, batch, wires, rings⟩ := asked sent
  let ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
  have count : cursor.val = s.next_origin_seq.val + ops.length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  have other : (image.packetIdentity out.sender.pacing_timer_payload.val).kind ≠ .data := by
    obtain ⟨r, roce, token, _⟩ := F.token
    rw [token]
    exact given.tokens there s (List.mem_of_getElem? F.host) g (List.mem_of_getElem? F.generator) r roce
  have calm : ∀ {start}, Resting start (senders x) → Resting start (senders shown) := by
    intro start
    refine calm_of F.host F.hosts F.generator (by rw [F.row]) F.flow fun idle => ?_
    obtain ⟨r, roce, _, over⟩ := F.token
    exact over (given.done there s (List.mem_of_getElem? F.host) g (List.mem_of_getElem? F.generator) r roce idle)
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := n.state_slot.val) (s := s) (s' := s') (by rw [F.row]) (by rw [F.row]; exact F.records)
    (flows_of F.generator (by rw [F.row]) F.flow)
  refine alone (SPRAY := SPRAY) (ops := ops) (rows := rows)
    (req := out.timers.superseded_ns.map fun t => ⟨n.id, out.sender.pacing_timer_payload, t⟩)
    (timer := out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩)
    owned ids distinct run given.filled given.marked buf held rest' sync wf live mem owner rfl role ran'
    (s := s) (s' := s') ⟨F.host, F.hosts, F.indices, F.switches, F.whole.trans real.whole, F.net, F.ledger, F.store,
      named ▸ F.ends, F.paths, by rw [F.row]; exact F.records, by rw [F.row],
      fun tcp net => ⟨(row sentBits (indices x.hosts) tcp net n.state_slot.val s').rest, ?_⟩⟩ empty batch wires ?_ calm ?_
      F.released (fun _ => releases there live.1 mem owner) ?_
  · simp only [row, F.row, count]
  · intro row inside
    obtain ⟨target, plain, timer, token⟩ := rings row inside
    exact ⟨target, plain, timer, fun ⟨_, data⟩ => other (token ▸ data)⟩
  · cases out.timers.superseded_ns with
    | none => trivial
    | some t => exact ⟨congrArg UScalar.val own.symm, rfl, rfl⟩
  · intro R
    rw [rest, F.row]
    refine includes ⟨e.descriptor, header, nack, cls, position, i, g, { out with pfc := unrecorded out.pfc },
      given.said there _ _ stored (.inr answers), spoken, named, ?_, F.index, F.first, F.generator, F.priority,
      own ▸ F.reacts, rfl, rfl⟩
    rw [listed.packet identity]; rfl

end DispatchProof.HostArm
