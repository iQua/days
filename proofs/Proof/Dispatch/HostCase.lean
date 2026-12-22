import Proof.Dispatch.HostAnswer
import Proof.Dispatch.HostArm
import Proof.Dispatch.PacketEnd
import Proof.Dispatch.RoceFeedback

/-! # `host_remote_arrival`, one kind of packet at a time

`HandlesCase` is `HandlesAt` for the calls whose packet is of one kind. The arm is proved
one kind at a time, because no run brings only one kind of packet to its hosts.
`HandlesAt.of_cases` puts the kinds together. This file has what the kinds share. -/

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

/-! ## From the handler to the run

`alone` is the run-level half of every arrival that puts no packet into the queue. -/

/-- A pair keeps its flow, so the host keeps its part of the TCP ledger. -/
theorem flows_kept {gens : List image.FlowGeneratorState} {position : Nat}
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

/-- **What the run gives for an arrival**, besides `InRun`. Each field speaks of the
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

/-- The private state of a host whose queue and records stay. -/
theorem rest_of {indices : List stage_index.HostStageSlot} {ledger : Ledger} {net : image.SimulationImage}
    {slot : Nat} {s s' : image.HostState} (queue : s'.queue = s.queue) (records : recordsOf s'.pfc = recordsOf s.pfc)
    (flows : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) =
      s.generators.val.any fun g => decide (g.flow = id)) :
    (row sentBits indices ledger net slot s').rest =
      { (row sentBits indices ledger net slot s).rest with state := erase s' } := by
  simp only [row, queue, records, flows]

/-- **A finished sender stays finished** through a call that rewrites one sender. -/
theorem calm_of {x y : Rust} {slot : Nat} {s s' : image.HostState} {position : Usize}
    {g g' : image.FlowGeneratorState} (host : (states x.hosts)[slot]? = some s)
    (hosts : states y.hosts = (states x.hosts).set slot s') (at' : s.generators.val[position.val]? = some g)
    (write : s'.generators = s.generators.set position g') (flow : g'.flow = g.flow) (over : Idle g → Idle g')
    {start} (rest : Resting start (senders x)) : Resting start (senders y) := by
  have all : senders y = (senders x).set slot s'.generators.val := by
    unfold senders; rw [hosts, List.map_set]
  rw [all]
  have set := @Resting.set _ _ rest slot s.generators.val s'.generators.val
    (by unfold senders; rw [List.getElem?_map, host]; rfl)
  refine @set fun i g0 here idle => ?_
  rw [write, show (s.generators.set position g').val = s.generators.val.set position.val g' by simp]
  by_cases eq : position.val = i
  · subst eq
    obtain rfl := Option.some.inj (at'.symm.trans here)
    exact ⟨g', List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1, flow, over idle⟩
  · exact ⟨g0, by rw [List.getElem?_set_ne eq]; exact here, rfl, idle⟩

/-- A call that keeps the senders of its host keeps all senders. -/
theorem senders_same {x y : Rust} {slot : Nat} {s s' : image.HostState} (host : (states x.hosts)[slot]? = some s)
    (hosts : states y.hosts = (states x.hosts).set slot s') (same : s'.generators = s.generators) :
    senders y = senders x := by
  unfold senders
  rw [hosts, List.map_set, same]
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_set]
  split
  · rename_i eq; subst eq
    split
    · rw [List.getElem?_map, host]; rfl
    · rename_i out
      rw [List.getElem?_eq_none (Nat.le_of_not_lt out)]
  · rfl

/-- The flows of the senders stay, so the host keeps its part of the TCP ledger. -/
theorem flows_of {s s' : image.HostState} {position : Usize} {g g' : image.FlowGeneratorState}
    (at' : s.generators.val[position.val]? = some g) (write : s'.generators = s.generators.set position g')
    (flow : g'.flow = g.flow) (id : event.FlowId) :
    (s'.generators.val.any fun g => decide (g.flow = id)) = s.generators.val.any fun g => decide (g.flow = id) := by
  have := flows_kept at' flow id
  rw [write]; simpa using this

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

end DispatchProof.HostArm
