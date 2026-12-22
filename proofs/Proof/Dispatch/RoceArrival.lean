import Proof.Dispatch.HostAnswer
import Proof.Dispatch.HostArm
import Proof.Dispatch.PacketEnd
import Proof.Dispatch.RoceFeedback

/-! # The arrival of RoCE feedback, as a case of `host_remote_arrival`

`HandlesCase` is `HandlesAt` for the calls whose packet is of one kind. The arm is proved
one kind at a time, because no run brings only one kind of packet to its hosts.
`roce_feedback` is the case of a Go-back-N ACK or NACK. -/

namespace DispatchProof

open Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {v : View S X}

/-- `HandlesAt` for the calls that meet `case`. -/
def HandlesCase (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) (arm : model.TransitionHandler)
    (case : X → RustTime.image.NodeDescriptor → Raw → Prop) : Prop :=
  ∀ {x shown before n h a old children slot}, h = arm → case x n a →
    Synced image v x before → MachineWellFormed image before →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending →
    descriptor n ∈ image.nodes → (descriptor n).id = a.target.val →
    handler h = ((descriptor n).kind, kind a.kind) →
    scalar.state_slot none n = Aeneas.Std.Result.ok (.Ok slot) →
    (v.arena x (descriptor n).kind)[slot.val]? = some (before.localState (descriptor n)) →
    d.ops.dispatch_into x n h a old = Aeneas.Std.Result.ok (.Ok (), shown, children) →
    ∃ seq rows req r, Shown buf image body marks before x shown (descriptor n) h a
      children seq rows req r

/-- Cases that cover every call of the arm give the arm. -/
theorem HandlesAt.of_cases {buf : TimerBuffer d v} {image : SimulationImage S} {body : Body S}
    {marks : Mark} {arm : model.TransitionHandler} {ι : Type} {case : ι → X → RustTime.image.NodeDescriptor → Raw → Prop}
    (each : ∀ i, HandlesCase buf image body marks arm (case i))
    (all : ∀ {x n a old y out}, d.ops.dispatch_into x n arm a old = Aeneas.Std.Result.ok (.Ok (), y, out) →
      ∃ i, case i x n a) : HandlesAt buf image body marks arm := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨i, here⟩ := all ran
  exact each i rfl here sync wf live mem owner role call read ran

end DispatchProof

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

/-! ## From the handler to the run

`alone` is the run-level half of every arrival that puts no packet into the queue. -/

/-- A pair keeps its flow, so the host keeps its part of the TCP ledger. -/
private theorem flows_kept {gens : List image.FlowGeneratorState} {position : Nat}
    {g g' : image.FlowGeneratorState} (at' : gens[position]? = some g) (flow : g'.flow = g.flow)
    (id : event.FlowId) :
    ((gens.set position g').any fun g => decide (g.flow = id)) = gens.any fun g => decide (g.flow = id) := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  have flows : (gens.set position g').map (·.flow) = gens.map (·.flow) := by
    rw [List.map_set, flow]
    exact List.ext_getElem? fun j => by
      by_cases h : position = j
      · subst h; simp [fits]
      · simp [h]
  have := congrArg (fun l => l.any fun f => decide (f = id)) flows
  rw [List.any_map, List.any_map] at this
  exact this

/-- **What the run gives for RoCE feedback**, besides `InRun`. Each field speaks of the
    reached states only. -/
structure Fits (image : SimulationImage (family (Role Kept))) (marks : Mark) (sentBits : SentBits)
    (said : Nat → Option RustTime.image.PacketKind) (reached : Reached Kept) : Prop where
  /-- A stored feedback packet keeps its header, and plain data stays plain data. -/
  said : ∀ {x s}, reached x s → ∀ p e, packets x p = some e →
    e.descriptor.kind = .Data ∨ kindOf e.descriptor.kind = .feedback → said p = some e.descriptor.kind
  /-- No flow of the run is a stage of a collective. -/
  unstaged : ∀ {x s}, reached x s → ∀ h ∈ states x.hosts, Unstaged h
  /-- The token of a queue pair is no data packet. -/
  tokens : ∀ {x s}, reached x s → ∀ h ∈ states x.hosts, ∀ g ∈ h.generators.val, ∀ r, g.kind = .Roce r →
    (image.packetIdentity r.pacing_timer_payload.val).kind ≠ .data
  /-- A finished pair has everything acknowledged. -/
  done : ∀ {x s}, reached x s → ∀ h ∈ states x.hosts, ∀ g ∈ h.generators.val, ∀ r, g.kind = .Roce r →
    Idle g → r.pacer.total_bytes.val ≤ r.snd_una.val
  filled : ∀ {x s}, reached x s → Filled sentBits image x
  /-- A pending event is marked only if it may be. -/
  marked : ∀ {x s}, reached x s → ∀ e ∈ s.pending, EventMarkValid image e

/-- The packet of the event is Go-back-N feedback. -/
def Feedback (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header nack, packets x a.payload.val = some e ∧ Says e.descriptor.kind header nack

/-- **What a call did that took a packet and queued none.** `s` becomes `s'` at one host.
    The other fields of the port stay. `rows` are the timers that it sent. -/
structure Alone (sentBits : SentBits) (x y : Rust) (slot : Nat) (a : Raw) (s s' : image.HostState)
    (ops : List scalar.ChildEmission) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : indices y.hosts = indices x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = none
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y)
  paths : KeepsPaths x y
  records : recordsOf s'.pfc = recordsOf s.pfc
  grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val
  /-- Nothing of the port changes but the private state and the cursor. -/
  port : ∀ tcp net, ∃ rest, row sentBits (indices x.hosts) tcp net slot s' =
    { row sentBits (indices x.hosts) tcp net slot s with
      cursor := s.next_origin_seq.val + ops.length, rest := rest }

/-- **The run-level half of an arrival that queues no packet.** `does` is the protocol, on
    the host's row before the call. -/
theorem alone {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool}
    {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (marked : ∀ {x s}, reached x s → ∀ e ∈ s.pending, EventMarkValid image e)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s' : RustTime.image.HostState} {ops : List scalar.ChildEmission}
    {rows : List Recorded} {cursor : U64} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Alone sentBits x shown n.state_slot.val a s s' ops) (empty : blank.val = [])
    (batch : Batch a s.next_origin_seq blank rows cursor children)
    (wires : rows.map Recorded.wire = emits a s.next_origin_seq.val ops)
    (rings : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .PacingTimer ∨ row.event.kind = .RetransmissionTimeout) ∧ ¬Books image row.wire)
    (calm : ∀ {start}, Resting start (senders x) → Resting start (senders shown))
    (request : Request req (wire a (fix.marks a)) timer)
    (released : shown.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (releases : ∀ {seq rows req r}, r.supersededTimer = timer →
      Answers image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        { rest := (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s').rest
          wake := R.wake, waiting := R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen
          join := ⟨false, [], [], [], R.queue⟩, ops := ops } timer) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, lining, there⟩ := sync.valid
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have pending := fun {r : TransitionResult (family (Role Kept)) (descriptor n).kind}
      (same : r.supersededTimer = timer) => run.released (r := r) there ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
    (req := req) (by change shown.superseded_timers.val = _; rw [released, show x.superseded_timers.val = [] from sync.valid.1]; rfl)
    (same ▸ request)
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RemoteArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
  let N := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s'
  have old : (hosts sentBits x)[n.state_slot.val]? = some R := by
    rw [hosts, List.getElem?_mapIdx, F.host]; rfl
  have state : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := state mid mem
    change (hosts sentBits x)[n.state_slot.val]?.map _ = _ at this
    rw [old] at this
    exact (Option.some.inj this).symm
  have gone := PacketEnd.ended (e := project fix.marks a) real state on live.1
    (.inl (by change kind a.kind = _; rw [kindA]; rfl)) F.ends
  have port : N = { R with cursor := s.next_origin_seq.val + ops.length, rest := N.rest } := by
    obtain ⟨rest, eq⟩ := F.port x.tcp_sent_segments x.image
    change N = { R with cursor := _, rest := rest } at eq
    rw [eq]
  let plan : Plan Kept :=
    { rest := N.rest
      wake := R.wake, waiting := R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen
      join := ⟨false, [], [], [], R.queue⟩, ops := ops }
  have E : Seats sentBits x shown n.state_slot.val R N plan.join (fix.marks a) s.next_origin_seq plan.ops.length :=
    { old := old
      own := by
        change hosts sentBits shown = (hosts sentBits x).set n.state_slot.val N
        simp only [hosts, F.hosts, F.slots, F.ledger, F.net]
        refine List.ext_getElem? fun j => ?_
        simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
        by_cases at' : n.state_slot.val = j
        · subst at'
          by_cases fits : n.state_slot.val < (states x.hosts).length <;> simp [fits, N]
        · simp [at']
      switches := by
        change shown.switch_states.val.mapIdx (SwitchArm.row sentBits shown.switch_queue_bytes shown.switch_pfc_orders
          shown.image) = x.switch_states.val.mapIdx (SwitchArm.row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)
        rw [F.switches.1, F.switches.2.1, F.switches.2.2, F.net]
      same := by
        change N = { R with queue := R.queue, wake := N.wake, cursor := s.next_origin_seq.val + ops.length, rest := N.rest }
        rw [show N.wake = R.wake by rw [port]]
        exact port
      start := rfl
      whole := F.whole.trans real.whole.symm
      single := F.switches.1 ▸ real.single
      store := F.store
      net := F.net
      absent := by simp [plan]
      enter := by simp [plan]
      kept := fun p _ e' now => by
        obtain ⟨e, was, same', _, transmitters, _⟩ := gone.kept p e' now
        exact ⟨e, was, same' ▸ .refl _, by rw [same'], transmitters⟩ }
  have apart : Apart sentBits image x shown before plan.join :=
    { moved := fun p _ => gone.moved p
      ended := fun p e' _ now done => by
        obtain ⟨e, was, _, _, _, final⟩ := gone.kept p e' now
        rcases final done with before' | rfl
        · exact .inl ⟨e, was, before'⟩
        · refine .inr ⟨fun waits => gone.away mid mem ?_, gone.away⟩
          rw [here]; exact waits }
  have waiting : plan.waiting = plan.join.queue.map fun p => ((hostStorage sentBits).table shown p).map Resident.seen := by
    refine List.map_congr_left fun p waits => ?_
    rcases gone.moved p with same' | nowhere
    · change ((packets x p).map resident).map _ = ((packets shown p).map resident).map _
      rw [same']
    · refine absurd ?_ (nowhere mid mem)
      rw [here]; exact List.mem_append_left _ waits
  have does : replies .host (before.localState mid) a plan timer := by rw [here]; exact does
  refine E.answers (SPRAY := SPRAY) (net := net) (fits := fits) (rows := rows) (blank := blank) (req := req)
    apart (filled there) owned ids distinct run.quiet buf held rest' sync wf live mem owner
    (by rw [shape, kindA]; rfl) (marked there _ live.1) kindA rfl rfl ?_ ?_ (by simp [plan]) (by simp [plan])
    (by simp [plan]) ?_ ?_ ?_ (by simp [plan]) (run.booked there) empty batch wires does request
    (fun same call => pending same (releases same call)) ?_ rfl waiting released (run.still there) F.paths calm
    (by simp [plan]) (by simp [plan, Join.own]) (fun m _ p => .inl ?_) next
  · simp [plan, Join.own]
  · exact F.grows
  · change rows.filterMap plan.join.brings = []
    refine List.filterMap_eq_nil_iff.mpr fun row inside => ?_
    obtain ⟨_, _, timer | timer, _⟩ := rings row inside <;> simp [Join.brings, timer, plan]
  · intro row inside
    obtain ⟨target, plain, timer, free⟩ := rings row inside
    refine ⟨target, plain, ?_⟩
    rcases timer with timer | timer
    · exact .inr (.inl ⟨timer, fun booked => absurd booked free⟩)
    · exact .inr (.inr (.inl timer))
  · intro row inside _ _ booked
    exact absurd booked (rings row inside).2.2.2
  · rw [show N.wake = R.wake by rw [port]]
  · exact held_host F.host F.hosts F.switches.1 fun _ _ => by rw [F.records]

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
  -- A finished sender stays finished.
  have calm : ∀ {start}, Resting start (senders x) → Resting start (senders shown) := by
    intro start rest
    have all : senders shown = (senders x).set n.state_slot.val s'.generators.val := by
      unfold senders; rw [F.hosts, List.map_set]
    rw [all]
    have set := @Resting.set _ _ rest n.state_slot.val s.generators.val s'.generators.val
      (by unfold senders; rw [List.getElem?_map, F.host]; rfl)
    refine @set fun i' g0 at' idle => ?_
    rw [F.row]
    change ∃ g' : RustTime.image.FlowGeneratorState, (s.generators.set position out.generator).val[i']? = some g' ∧ _
    rw [show (s.generators.set position out.generator).val = s.generators.val.set position.val out.generator by simp]
    by_cases eq : position.val = i'
    · subst eq
      obtain rfl := Option.some.inj (F.generator.symm.trans at')
      obtain ⟨r, roce, _, over⟩ := F.token
      exact ⟨out.generator, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, F.flow,
        over (given.done there s (List.mem_of_getElem? F.host) g (List.mem_of_getElem? at') r roce idle)⟩
    · exact ⟨g0, by rw [List.getElem?_set_ne eq]; exact at', rfl, idle⟩
  have rest : (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s').rest =
      { (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest with
        state := { erase s with generators := s.generators.set position out.generator, pfc := unrecorded out.pfc } } := by
    have ledger : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) =
        s.generators.val.any fun g => decide (g.flow = id) := by
      intro id
      have := flows_kept F.generator F.flow id
      rw [F.row]; simpa using this
    have records : recordsOf s'.pfc = recordsOf s.pfc := by rw [F.row]; exact F.records
    simp only [row, ledger, records]
    rw [F.row]; rfl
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
    rw [rest]
    refine includes ⟨e.descriptor, header, nack, cls, position, i, g, { out with pfc := unrecorded out.pfc },
      given.said there _ _ stored (.inr answers), spoken, named, ?_, F.index, F.first, F.generator, F.priority,
      own ▸ F.reacts, rfl, rfl⟩
    rw [listed.packet identity]; rfl

end DispatchProof.HostArm
