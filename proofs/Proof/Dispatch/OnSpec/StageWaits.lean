import Proof.Dispatch.OnSpec.SwitchStep
import Proof.Dispatch.OnSpec.StageQueue
import Proof.Dispatch.OnSpec.StageIndex
import Proof.Dispatch.OnSpec.SourceSound
import Proof.Dispatch.Open

/-! # No feedback before the stage of a pair starts

A pair whose stage has not started has sent nothing. So no data packet of its flow is in a queue or on a link, and no feedback for it.
`Resting` says this of the whole machine, together with `HostStands` for each host. Each step keeps it: a step queues and sends only
packets of flows whose stages have started, and no stage goes back to the state before its start. The witness is in `StageWitness`. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof FelProof.Live RustTime

/-- **What each step keeps of the whole machine holds at each step.** -/
theorem Loop.whole {H M A : Type} {S : StateFamily} {c : Containers H M A} {image : SimulationImage S} {body : Body S} (laws : Laws image body)
    {cut : Option Nat} {q last : Queue H M} {before after : MachineState S} {frames : List (Frame S)}
    (loop : Loop c image body cut q before frames last after) (initial : Represents c image q before) (J : MachineState S → Prop) (start : J before)
    (step : ∀ f ∈ frames, ∀ s s', J s → CanonicalPending s.pending → f.node ∈ image.nodes → f.parent ∈ s.pending → f.input = s.localState f.node →
      s'.localState f.node = f.result.nextState → (∀ n, n ≠ f.node → s'.localState n = s.localState n) →
      (∀ b ∈ s'.pending, b ∈ f.result.children ∨ b ∈ s.pending) → J s') :
    ∀ f ∈ frames, ∃ s, J s ∧ f.node ∈ image.nodes ∧ f.parent ∈ s.pending ∧ f.input = s.localState f.node := by
  induction loop with
  | stop => exact fun f mem => absurd mem List.not_mem_nil
  | @next s before a popped b f mid out frames last after dispatch retire insert rest ih =>
    have ⟨once, model⟩ := iteration (c := c) laws initial dispatch retire insert
    have canonical : CanonicalPending before.pending := initial.machine.1
    have live : f.parent ∈ before.pending := once.1.1.1
    have next := step f List.mem_cons_self before (commit image before b f) start canonical dispatch.call.member live dispatch.call.input
      (by simp [commit, materializeScalarResult]) (fun n ne => by simp [commit, materializeScalarResult, ne])
      (fun x mem => (pending_after (image := image) canonical x mem).imp_right And.left)
    intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨before, start, dispatch.call.member, live, dispatch.call.input⟩
    · exact ih model next (fun g mem => step g (List.mem_cons_of_mem _ mem)) g mem

end DispatchProof

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-! ## The packets that a step sends and queues -/

theorem carrying_lane {k : PacketKind} : Carrying k ↔ k.deliveryLane = some .service := by
  unfold Carrying PacketKind.deliveryLane; cases k <;> simp

section
variable {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {input : RoleState Rows n.kind} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows n.kind}

/-- The card of a host takes the sender of the flow `f`. At a switch nothing does. -/
def TakenBy : (k : NodeKind) → RoleState Rows k → Nat → Prop
  | .switch, _, _ => False
  | .host, st, f => ∃ (place : Nat) (g : image.FlowGeneratorState),
      takes st.privateState.rest.net st.privateState.rest.state st.privateState.waiting = some (.sender place) ∧
      st.privateState.rest.state.generators.val[place]? = some g ∧ f = g.flow.val

/-- Each data or feedback packet, and each header of a cut packet, that the step sends on is from the queue of the LP, or the sender that the card takes has built it. -/
def Leaves (r : Setting HeapT M A Y) {n : NodeDescriptor} (input : RoleState Rows n.kind) (res : TransitionResult Rows n.kind) : Prop :=
  ∀ c ∈ res.children, c.kind = .remoteArrival → Carrying (r.image.packetIdentity c.payload).kind →
    (∃ (i : Nat) (t : Option Nat) (d : image.PacketDescriptor), input.serviceQueue[i]? = some c.payload ∧
      input.privateState.waiting[i]? = some (some (t, d))) ∨ TakenBy n.kind input (r.image.packetIdentity c.payload).flow

/-- A service, with or without the time stamp of Swift. -/
theorem Leaves.serves {port : Model.Port (Role HostArm.Kept)} (call : Serves r.image port h n a mark input seq rows req res) : Leaves r input res := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
  intro c mem remote carries
  split at pick
  · obtain ⟨_, rfl⟩ := pick; cases mem
  · rename_i i _
    obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp inside with ahead | pair
    · exact absurd (carrying_lane.mp carries) (first x (Option.mem_toList.mp ahead)).lane
    · obtain ⟨t, d, there, _⟩ := leaves.packet
      refine .inl ⟨i, t, d, ?_, there⟩
      rw [leaves.at']
      simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
      rcases pair with rfl | rfl <;> rfl

/-- **A wake-up of the transmitter**: a packet of the queue leaves, or the packet that the turn has built. -/
theorem Leaves.wakes {write} (writes : HeaderWrites write) {via : Paths} {port : Model.Port (Role HostArm.Kept)}
    (call : Wakes r.image write via port h n a mark input seq rows req res) : Leaves r input res := by
  rcases call with ⟨_, _, _, _, _, _, d, _, _, _, _, _, call⟩ | ⟨_, call⟩
  · intro c mem remote _
    obtain rfl := call.arrives mem (.inl remote)
    obtain ⟨id, role, slot⟩ := n
    obtain rfl : role = .host := call.host
    obtain ⟨place, _, _, g, _, _, o, _, _, taken, sends, _, eq⟩ := call.does
    refine .inr ⟨place.val, g, taken, sends.sender, ?_⟩
    change (r.image.packetIdentity d.packet.id.val).flow = _
    rw [call.flow, eq]
    change (write a.key.time_ns o.packet).flow.val = _
    rw [(writes.alike _ _).flow, sends.flow]
  · exact .serves call

/-- The other calls of a host send no data and no feedback. -/
theorem Leaves.joins {from' to' q busy marks j} (joins : Model.Joins r.image n a mark from' to' q busy marks j rows)
    (sent : res.children = rows.map Recorded.wire) : Leaves r input res := by
  intro c mem remote carries
  rw [sent] at mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  change kind x.event.kind = _ at remote
  rcases joins.children x inside with ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ | leaves
  any_goals (rw [k] at remote; cases remote)
  replace carries : Carrying (r.image.packetIdentity x.event.payload.val).kind := carries
  rw [leaves.carries, leaves.notice] at carries
  simp [Carrying] at carries

/-- The timer of a queue pair sends no packet. -/
theorem Leaves.alarms {on} (call : Alarm.Alarms r.image on h n a mark input seq rows req res) : Leaves r input res := by
  intro c mem remote
  rcases (call.children c mem).1 with ⟨k | k, _⟩ | ⟨k, _⟩ <;> cases k.symm.trans remote

/-- **Which packets a step sends on**, in a run without Swift. -/
theorem sent_on (call : bodies r h h n a mark input seq rows req res) : Leaves r input res := by
  have complete : Completes r.image (ports finishing) h n a mark input seq rows req res → Leaves r input res := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ c mem remote
    change c ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases remote
    · cases mem
  cases h with
  | HostTxReady => exact .wakes unwritten call
  | SwitchTxReady => exact .wakes unwritten call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostPacingTimer =>
    rcases call with ⟨_, _, _, ⟨p, q, busy, marks, _, _, plan, call⟩, rfl, _⟩ | ⟨_, call⟩
    · exact .joins call.joins (by rw [call.result, call.wires]; rfl)
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms call
    · exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms call
    · exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | SwitchRemoteArrival =>
    obtain ⟨p, q, busy, marks, l, call⟩ := call
    intro c mem remote carries
    rw [call.result] at mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    rcases call.sends x inside with woken | first
    · change kind x.event.kind = _ at remote
      rw [woken.kind] at remote; cases remote
    · exact absurd (carrying_lane.mp carries) first.lane

end

/-- **A packet that joins the queue of a switch arrives from a link.** -/
theorem switch_joins {h : model.TransitionHandler} {n : NodeDescriptor} (switch : n.kind = .switch) {a : Raw} {mark : Bool} {input : RoleState Rows n.kind}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows n.kind}
    (call : bodies r h h n a mark input seq rows req res) : ∀ p ∈ res.nextState.serviceQueue,
      p ∈ input.serviceQueue ∨ a.kind = .RemoteArrival ∧ p = a.payload.val := by
  intro u mem
  rcases at_switch switch call with call | call | call
  · obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact .inl mem
    · obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick; exact .inl (List.mem_of_mem_eraseIdx mem)
  · obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := call
    exact .inl mem
  · obtain ⟨p, q, busy, marks, l, call⟩ := call
    have read := call.read
    subst read
    rw [call.result] at mem
    rcases call.mem.mp (show u ∈ l.queue a q from mem) with ⟨_, eq⟩ | old
    · exact .inr ⟨call.remote, eq⟩
    · exact .inl old

/-! ## The packets of the run -/

/-- The packet with this id is the original of the packet in the store: of a header, the packet that the switch cut. -/
theorem known_of {x : Rust} {s : MachineState Rows} (during : r.During x s) {p : Nat}
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x p = some e) :
    r.values.identity p = some ((factsOf e.descriptor).original r.net) := by
  have now : r.facts.identity x p = some ((factsOf e.descriptor).original r.net) := SwitchArm.identity_of stored
  exact during.known _ _ now

/-- A header travels like the packet that it was cut from. -/
theorem carrying_original {net : image.SimulationImage} {t : SwitchArm.Facts} : Carrying (t.original net).kind ↔ Carrying t.kind := by
  rw [Facts.original_kind]
  split
  · rename_i is; rw [is]; simp [Carrying]
  · rfl

/-- A packet of the store has the flow that the image gives its id. It is data, feedback or a header if the packet with this id is
    data or feedback. -/
theorem identity_of (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (during : r.During x s) {p : Nat}
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x p = some e) :
    (r.image.packetIdentity p).flow = e.descriptor.flow.val ∧
      (Carrying (r.image.packetIdentity p).kind ↔ Carrying (kindOf e.descriptor.kind)) := by
  rw [listed.packet (known_of during stored)]
  exact ⟨congrArg UScalar.val (Facts.original_flow r.net (factsOf e.descriptor)), carrying_original⟩

/-- The descriptor of a packet that waits has the flow that the image gives its id, and it carries the same. -/
theorem waiting_of (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {n : NodeDescriptor}
    (mem : n ∈ r.image.nodes) {i p : Nat} {t : Option Nat} {d : image.PacketDescriptor} (queued : (s.localState n).serviceQueue[i]? = some p)
    (waits : (s.localState n).privateState.waiting[i]? = some (some (t, d))) :
    (r.image.packetIdentity p).flow = d.flow.val ∧ (Carrying (r.image.packetIdentity p).kind ↔ Carrying (kindOf d.kind)) := by
  obtain ⟨arena, _, _, _, inv⟩ := sync
  have at' := arena _ mem
  change (((hostStorage r.values.sent).rows x n.kind).map (decode ((hostStorage r.values.sent).table x)))[n.stateSlot]? = _ at at'
  obtain ⟨R, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  rw [← eq] at queued waits
  change R.queue[i]? = some p at queued
  change (R.queue.map _)[i]? = _ at waits
  rw [List.getElem?_map, queued] at waits
  obtain ⟨u, table, is⟩ := Option.map_eq_some_iff.mp (Option.some.inj waits)
  obtain ⟨e, stored, rfl⟩ := Option.map_eq_some_iff.mp (show (packets x p).map resident = some u from table)
  cases is
  exact identity_of listed inv.2.2.2.2.2.2.2 stored

/-! ## The pairs that sleep -/

/-- **`f` is the flow of a queue pair whose stage has not started**, at some host of the machine. The image has the flow and the
    transport of each sender. -/
def Slept (r : Setting HeapT M A Y) (s : MachineState Rows) (f : event.FlowId) : Prop :=
  ∃ (id slot : Nat) (s₀ : image.HostState) (i : Nat) (g₀ : image.FlowGeneratorState), (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes ∧
    r.net.host_states.val[slot]? = some s₀ ∧ s₀.generators.val[i]? = some g₀ ∧ g₀.flow = f ∧ QueuePair g₀ ∧
      Dormant (s.localState ⟨id, .host, slot⟩).privateState.rest.state.stages.val i

/-- The packet `p` is no data and no feedback of a pair whose stage has not started. -/
def Free (r : Setting HeapT M A Y) (s : MachineState Rows) (p : Nat) : Prop :=
  Carrying (r.image.packetIdentity p).kind → ∀ f, Slept r s f → f.val ≠ (r.image.packetIdentity p).flow

/-- The index of the host finds each sender that the host has in the image. -/
def Finds (s₀ : image.HostState) (k : HostArm.Kept) : Prop :=
  ∀ l, finder k = some l → ∀ g₀ ∈ s₀.generators.val, stage_index.KeyedList.first_position l g₀.flow ≠ ok none

/-- **What each state of a run with stages keeps.** No packet of a pair whose stage has not started waits or is on a link,
    and no packet that arrives at its source is the one of a stage. -/
structure Resting (r : Setting HeapT M A Y) (s : MachineState Rows) : Prop where
  hosts : ∀ {id slot : Nat}, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → ∀ {s₀}, r.net.host_states.val[slot]? = some s₀ →
    HostStands r.net (s.localState ⟨id, .host, slot⟩).privateState.rest ∧ Finds s₀ (s.localState ⟨id, .host, slot⟩).privateState.rest ∧
      Tame (Slept r s) (s.localState ⟨id, .host, slot⟩).privateState.waiting ∧
      Numbering r.net id (s.localState ⟨id, .host, slot⟩).privateState.rest s.pending
  queues : ∀ {id slot : Nat}, (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes → ∀ p ∈ (s.localState ⟨id, .switch, slot⟩).serviceQueue, Free r s p
  links : ∀ b ∈ s.pending, b.kind = .remoteArrival → Free r s b.payload

/-- No stage goes back to the state before its start. -/
theorem Slept.fewer {s s' : MachineState Rows} (less : ∀ {id slot : Nat}, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → ∀ i,
    Dormant (s'.localState ⟨id, .host, slot⟩).privateState.rest.state.stages.val i → Dormant (s.localState ⟨id, .host, slot⟩).privateState.rest.state.stages.val i)
    {f : event.FlowId} (new : Slept r s' f) : Slept r s f := by
  obtain ⟨id, slot, s₀, i, g₀, mem, first, at₀, flow, pair, off⟩ := new
  exact ⟨id, slot, s₀, i, g₀, mem, first, at₀, flow, pair, less mem i off⟩

/-- A step is at the LP that its event names. -/
theorem Wakes.owned {image : SimulationImage Rows} {write paths port h n a mark input seq rows req res} (call : Wakes image write paths port h n a mark input seq rows req res) : n.id = a.target.val := by
  rcases call with ⟨_, call⟩ | ⟨_, call⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, call⟩ := call; exact call.owner
  · obtain ⟨_, _, _, _, owner, _⟩ := call; exact owner

theorem owned {r : Setting HeapT M A Y} {n : NodeDescriptor} {h : model.TransitionHandler} {a mark seq rows req} {input : RoleState Rows n.kind}
    {res : TransitionResult Rows n.kind} (call : bodies r h h n a mark input seq rows req res) : n.id = a.target.val := by
  cases h with
  | HostTxReady | SwitchTxReady => exact Wakes.owned call
  | HostTxComplete | SwitchTxComplete => obtain ⟨_, _, _, _, _, _, owner, _⟩ := call; exact owner
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact call.owner
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact call.owner
  | HostPacingTimer =>
    rcases call with ⟨_, _, _, ⟨_, _, _, _, _, _, _, call⟩, _⟩ | ⟨_, ⟨_, _, owner, _⟩ | ⟨_, _, _, _, _, _, _, _, call⟩⟩
    · exact call.owner
    · exact owner
    · exact call.owner
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, owner, _⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact owner
    · exact call.owner
  | SwitchRemoteArrival => obtain ⟨_, _, _, _, _, call⟩ := call; exact call.owner

/-- A switch sends no packet to a source. -/
theorem switch_away {r : Setting HeapT M A Y} {n : NodeDescriptor} {h : model.TransitionHandler} {a mark seq rows req} {input : RoleState Rows n.kind}
    {res : TransitionResult Rows n.kind} (switch : n.kind = .switch) (call : bodies r h h n a mark input seq rows req res) :
    ∀ c ∈ res.children, c.kind ≠ .packetArrival := by
  rcases at_switch switch call with call | call | call
  · obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    intro c mem is
    split at pick
    · obtain ⟨_, rfl⟩ := pick; cases mem
    · obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp inside with ahead | pair
      · have := (first x (Option.mem_toList.mp ahead)).kind
        rw [is] at this; cases this
      · exact pair_away _ (List.mem_map_of_mem pair) is
  · obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call
    intro c mem is
    change c ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases is
    · cases mem
  · intro c mem is
    obtain ⟨p, q, busy, marks, l, call⟩ := call
    rw [call.result] at mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    rcases call.sends x inside with woken | first
    · have := woken.kind
      change EventProof.kind x.event.kind = _ at is
      rw [this] at is; cases is
    · have := first.kind
      rw [is] at this; cases this

/-- The flows kept back by the stage proof have a non-Falcon sender.
    This excludes a delayed Falcon ACK posted without a data arrival. -/
def WaitingPairs (net : image.SimulationImage) (W : event.FlowId → Prop) : Prop :=
  ∀ f, W f → ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, g.flow = f ∧ QueuePair g

theorem Slept.pairs (r : Setting HeapT M A Y) (s : MachineState Rows) : WaitingPairs r.net (Slept r s) := by
  rintro f ⟨_, _, h, _, g, _, host, gen, flow, pair, _⟩
  exact ⟨h, List.mem_of_getElem? host, g, List.mem_of_getElem? gen, flow, pair⟩

/-- **What a kind of run has to say of its calls** `B`, so that each step keeps `Resting`: which packets a step sends and queues, and that it
    keeps the state of a host. `walks` has it for the calls of a run without Swift. -/
structure Walks (r : Setting HeapT M A Y) (B : model.TransitionHandler → Body Rows) : Prop where
  sends : ∀ {h n a mark input seq rows req res}, B h h n a mark input seq rows req res → Leaves r input res
  joins : ∀ {h n a mark input seq rows req res}, n.kind = .switch → B h h n a mark input seq rows req res → ∀ p ∈ res.nextState.serviceQueue,
    p ∈ input.serviceQueue ∨ a.kind = .RemoteArrival ∧ p = a.payload.val
  away : ∀ {h n a mark input seq rows req res}, n.kind = .switch → B h h n a mark input seq rows req res → ∀ c ∈ res.children, c.kind ≠ .packetArrival
  owner : ∀ {h n a mark input seq rows req res}, B h h n a mark input seq rows req res → n.id = a.target.val
  /-- `host_steps`. -/
  keeps : ∀ {h id slot a mark} {input : RoleState Rows .host} {seq rows req} {res : TransitionResult Rows .host},
    OccursAt r.net slot input.privateState.rest → OneSender r.net → Joined r.net → Controlled r.net → Staffed r.net →
    Heeds r a input.privateState.rest → HostStands r.net input.privateState.rest →
    B h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
    CallSteps r.net a input.privateState.rest res
  /-- `Adds.step`. -/
  adds : ∀ {W : event.FlowId → Prop} {h id slot a mark} {input : RoleState Rows .host} {seq rows req} {res : TransitionResult Rows .host},
    OccursAt r.net slot input.privateState.rest → OneSender r.net → Joined r.net → Controlled r.net → Staffed r.net →
    Heeds r a input.privateState.rest → HostStands r.net input.privateState.rest →
    WaitingPairs r.net W → Awake W input.privateState.rest → AllFound input.privateState.rest →
    (a.kind = .RemoteArrival → ∀ packet, Brings r.values.content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow) →
    (a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → W d.flow → ∃ (i : Nat) (g : image.FlowGeneratorState),
      input.privateState.rest.state.generators.val[i]? = some g ∧ g.flow = d.flow) →
    Tame W input.privateState.waiting → B h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting

/-- **The calls of a run without Swift.** -/
theorem walks (r : Setting HeapT M A Y) : Walks r (bodies r) where
  sends := sent_on
  joins := fun switch call => switch_joins switch call
  away := switch_away
  owner := owned
  keeps := host_steps
  adds := fun now one joined all staffed heeds old _ => Adds.step now one joined all staffed heeds old

/-- The content of an arriving packet is of the packet with this id. -/
theorem content_stored {x : Rust} {s : MachineState Rows} (during : r.During x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending)
    (arrives : Arrives (wire a mark)) : ∃ c e, r.values.content a.payload.val a.target.val = some c ∧ packets x a.payload.val = some e ∧
      e.descriptor = c.2 := by
  obtain ⟨c, now, there, _⟩ := during.comes _ pending arrives
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp (show (packets x a.payload.val).bind _ = some c from now)
  split at is
  · cases is
  · cases is; exact ⟨_, e, there, stored, rfl⟩

/-- No packet arrives for a pair whose stage has not started. -/
theorem Resting.came {s s1 : MachineState Rows} (old : Resting r s) (listed : Listed r.image r.values.identity) {x : Rust}
    (sync : Synced r.image r.shape x s1) {a : Raw} {mark : Bool} (live : wire a mark ∈ s.pending) (pending : wire a mark ∈ s1.pending)
    (kind' : a.kind = .RemoteArrival) (packet : image.PacketDescriptor) (brings : Brings r.values.content a packet)
    (carries : Carrying (kindOf packet.kind)) : ¬Slept r s packet.flow := by
  intro slept
  obtain ⟨time, brought⟩ := brings
  have during : r.During x s1 := by obtain ⟨_, _, _, _, inv⟩ := sync; exact inv.2.2.2.2.2.2.2
  have remote : (wire a mark).kind = .remoteArrival := by change kind a.kind = _; rw [kind']; rfl
  obtain ⟨c, e, there, stored, is⟩ := content_stored during pending (.inl remote)
  cases Option.some.inj (there.symm.trans brought)
  obtain ⟨flow, kind⟩ := identity_of listed during stored
  refine old.links _ live remote (kind.mpr (by rw [is]; exact carries)) _ slept ?_
  change _ = (r.image.packetIdentity a.payload.val).flow
  rw [flow, is]

/-- **What each step of a host needs of the run.** -/
theorem Resting.heeds {s s1 : MachineState Rows} (old : Resting r s) (listed : Listed r.image r.values.identity) (one : OneSender r.net)
    (check : ConstantsAll r.net) (uncut : Uncut r.net) (silent : Silent r.net) (fits : r.fits = Edges.Fits r.net) {id slot : Nat}
    (member : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes) {x : Rust} (sync : Synced r.image r.shape x s1) {a : Raw} {mark : Bool}
    (live : wire a mark ∈ s.pending) (pending : wire a mark ∈ s1.pending) {st : RoleState Rows .host}
    (input : st = s.localState ⟨id, .host, slot⟩) (eq : st = s1.localState ⟨id, .host, slot⟩) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (owner : id = a.target.val) : HostStands r.net st.privateState.rest ∧ Heeds r a st.privateState.rest := by
  have now : OccursAt r.net slot st.privateState.rest := by rw [eq]; exact occurs sync member
  obtain ⟨s₀, first⟩ := now.host
  obtain ⟨stands, _, _, numbers⟩ := old.hosts member first
  rw [← input] at stands numbers
  refine ⟨stands, time, fun remote => told fits sync pending (.inl (by change kind a.kind = _; rw [remote]; rfl)),
    fun remote packet brought feedback i g at' flow pair off => ?_, fun arrives => whole_packet check uncut one now listed fits sync pending arrives,
    phased sync pending, fun arrives => (numbers.comes _ live (congrArg EventProof.kind arrives) owner.symm).2, noticed_timer fits silent sync pending⟩
  obtain ⟨g₀, at₀, same, kinds⟩ := now.before first at'
  exact old.came listed sync live pending remote packet brought (.inr (.inl feedback))
    ⟨id, slot, s₀, i, g₀, member, first, at₀, same.trans flow, kinds.mpr pair, input ▸ off⟩

/-- **Each step keeps it.** `mapped` says that the course of a packet starts at the source of its flow. -/
theorem Resting.step {B : model.TransitionHandler → Body Rows} (W : Walks r B) {t : DispatchProof.Tables r.d r.image} (m : Machine r) (listed : Listed r.image r.values.identity) (mapped : Mapped r t) (one : OneSender r.net) (joined : Joined r.net)
    (all : Controlled r.net) (staffed : Staffed r.net) (check : ConstantsAll r.net) (uncut : Uncut r.net) (silent : Silent r.net)
    (some' : 0 < r.net.nodes.val.length) (fits : r.fits = Edges.Fits r.net) {f : Frame Rows} {s s' : MachineState Rows} (old : Resting r s)
    (member : f.node ∈ r.image.nodes) (live : f.parent ∈ s.pending) (input : f.input = s.localState f.node)
    (here : s'.localState f.node = f.result.nextState) (away : ∀ n, n ≠ f.node → s'.localState n = s.localState n)
    (sent : ∀ b ∈ s'.pending, b ∈ f.result.children ∨ b ∈ s.pending)
    (time : f.parent.key.timeNs ≤ r.net.stop_time_ns.val)
    (called : ∃ h a mark seq rows req, f.parent = wire a mark ∧ handler h = (f.node.kind, kind a.kind) ∧ B h h f.node a mark f.input seq rows req f.result)
    (shown : ∃ x s1, Synced r.image r.shape x s1 ∧ f.parent ∈ s1.pending ∧ f.input = s1.localState f.node) : Resting r s' := by
  obtain ⟨h, a, mark, seq, rows, req, parent, branch, called⟩ := called
  obtain ⟨x, s1, sync, pending, eq⟩ := shown
  obtain ⟨⟨id, role, slot⟩, e, st, res⟩ := f
  simp only at member live input here away sent time parent branch called pending eq
  subst parent
  -- A packet that the LP sends on is free, if it was free in the queue, or if the card takes its sender.
  have forwards : (∀ p, TakenBy role st (r.image.packetIdentity p).flow → Free r s p) → (∀ (i p : Nat) (t : Option Nat) (d : image.PacketDescriptor), st.serviceQueue[i]? = some p → st.privateState.waiting[i]? = some (some (t, d)) → Free r s p) →
      (∀ p, Free r s p → Free r s' p) → ∀ b ∈ s'.pending, b.kind = .remoteArrival → Free r s' b.payload := by
    intro turn queue mono b mem remote
    rcases sent b mem with child | was
    · intro carries
      rcases W.sends called b child remote carries with ⟨i, t, d, queued, waits⟩ | taken
      · exact mono _ (queue i _ t d queued waits) carries
      · exact mono _ (turn _ taken) carries
    · exact mono _ (old.links b was remote)
  cases role with
  | switch =>
    have other : ∀ {id' slot'}, (⟨id', .host, slot'⟩ : NodeDescriptor) ≠ ⟨id, .switch, slot⟩ := by simp
    have less : ∀ {f}, Slept r s' f → Slept r s f := Slept.fewer fun _ _ => by rw [away _ other]; exact _root_.id
    have mono : ∀ p, Free r s p → Free r s' p := fun p free carries f slept => free carries f (less slept)
    refine ⟨fun mem s₀ first => ?_, fun {id' slot'} mem p inside => ?_, forwards (fun p no => no.elim) (fun i p t d queued _ => ?_) mono⟩
    · rw [away _ other]
      obtain ⟨stands, finds, tame, numbers⟩ := old.hosts mem first
      refine ⟨stands, finds, fun t d inside carries slept => tame t d inside carries (less slept), numbers.step some' (.still le_rfl fun _ => _root_.id) ?_⟩
      exact fun b mem' kind _ => .inl ((sent b mem').resolve_left fun child => W.away rfl called b child kind)
    · by_cases same : (⟨id', .switch, slot'⟩ : NodeDescriptor) = ⟨id, .switch, slot⟩
      · cases same
        rw [here] at inside
        rcases W.joins rfl called p inside with was | ⟨remote, rfl⟩
        · exact mono _ (old.queues member p (input ▸ was))
        · exact mono _ (old.links _ live (by change kind a.kind = _; rw [remote]; rfl))
      · rw [away _ same] at inside
        exact mono _ (old.queues mem p inside)
    · exact old.queues member p (input ▸ List.mem_of_getElem? queued)
  | host =>
    have now : OccursAt r.net slot st.privateState.rest := by rw [eq]; exact occurs sync member
    obtain ⟨s₀, first⟩ := now.host
    have ⟨stands, finds, tame, numbers⟩ := old.hosts member first
    rw [← input] at stands finds tame numbers
    have owner : id = a.target.val := W.owner called
    have during : r.During x s1 := by obtain ⟨_, _, _, _, inv⟩ := sync; exact inv.2.2.2.2.2.2.2
    -- A flow has one sender. So the sender of a flow in `Slept` is a queue pair whose stage has not started.
    have alone : ∀ {f}, Slept r s f → ∀ {i g}, st.privateState.rest.state.generators.val[i]? = some g → g.flow = f →
        QueuePair g ∧ Dormant st.privateState.rest.state.stages.val i := by
      rintro f ⟨id', slot', s₀', i', g₀', mem', first', at₀', flow', pair, off⟩ i g at' flow
      obtain ⟨g₀, at₀, same, kinds⟩ := now.before first at'
      obtain ⟨rfl, rfl⟩ := one first first' at₀ at₀' (same.trans (flow.trans flow'.symm))
      obtain rfl := Option.some.inj (first.symm.trans first')
      cases sole m.owned member mem' ⟨rfl, rfl⟩
      obtain rfl := Option.some.inj (at₀.symm.trans at₀')
      exact ⟨kinds.mp pair, input ▸ off⟩
    have home : a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → Slept r s d.flow →
        ∃ (i : Nat) (g : image.FlowGeneratorState), st.privateState.rest.state.generators.val[i]? = some g ∧
          g.flow = d.flow := by
      intro arrival' t d brought slept
      have arrival : (wire a mark).kind = .packetArrival := by change kind a.kind = _; rw [arrival']; rfl
      obtain ⟨c, e, there, stored, is⟩ := content_stored during pending (.inr arrival)
      unfold Setting.brings at brought
      rw [there] at brought
      have flow : d.flow = e.descriptor.flow := by cases brought; rw [is]
      obtain ⟨data, head⟩ := (during.begins _ pending).source arrival
      have ⟨id', slot', s₀', i', g₀', mem', first', at₀', flow', _⟩ := slept
      obtain ⟨fd, inside, own, source⟩ := mapped.placed _ mem' rfl s₀' first' g₀' (List.mem_of_getElem? at₀')
      have known := known_of during stored
      have kind : ((factsOf e.descriptor).original r.net).kind = .data := by
        have is := congrArg PacketIdentity.kind (listed.packet known)
        exact is.symm.trans data
      have := mapped.head listed known kind inside ((own.trans (flow'.trans flow)).trans (Facts.original_flow r.net (factsOf e.descriptor)).symm)
      have target : id' = id := by
        have := Option.some.inj (head.symm.trans this)
        exact source.symm.trans (this.symm.trans owner.symm)
      cases List.inj_on_of_nodup_map m.ids mem' member target
      obtain rfl := Option.some.inj (first.symm.trans first')
      obtain ⟨g, at', same, _⟩ := now.after first at₀'
      exact ⟨i', g, at', same.trans flow'⟩
    have ⟨_, heeds⟩ := old.heeds listed one check uncut silent fits member sync live pending input eq time owner
    have K := W.keeps now one joined all staffed heeds stands called
    have A := W.adds (W := Slept r s) now one joined all staffed heeds stands (Slept.pairs r s)
      (fun i g at' awake slept => by obtain ⟨pair, off⟩ := alone slept at' rfl; exact awake pair off)
      (fun l is i g at' => by obtain ⟨g₀, at₀, same, _⟩ := now.before first at'; exact same ▸ finds l is g₀ (List.mem_of_getElem? at₀))
      (old.came listed sync live pending) home tame called
    have less : ∀ {f}, Slept r s' f → Slept r s f := Slept.fewer fun {id' slot'} _ i => by
      by_cases same : (⟨id', .host, slot'⟩ : NodeDescriptor) = ⟨id, .host, slot⟩
      · cases same
        rw [here, ← input]; exact K.fewer i
      · rw [away _ same]; exact _root_.id
    have mono : ∀ p, Free r s p → Free r s' p := fun p free carries f slept => free carries f (less slept)
    refine ⟨fun {id' slot'} mem s₁ first' => ?_, fun mem p inside => ?_, forwards (fun p taken => ?_) (fun i p t d queued waits => ?_) mono⟩
    · by_cases same : (⟨id', .host, slot'⟩ : NodeDescriptor) = ⟨id, .host, slot⟩
      · cases same
        obtain rfl := Option.some.inj (first.symm.trans first')
        rw [here]
        refine ⟨K.stands, fun l is => finds l (A.table.symm.trans is), fun t d inside carries slept => A.tame t d inside carries (less slept),
          numbers.step some' (owner ▸ K.counts) fun b mem' kind home => (sent b mem').symm.imp_right fun child => ?_⟩
        rw [owner]; exact (K.homeward b child kind).2
      · rw [away _ same]
        obtain ⟨stands, finds, tame, numbers⟩ := old.hosts mem first'
        refine ⟨stands, finds, fun t d inside carries slept => tame t d inside carries (less slept), numbers.step some' (.still le_rfl fun _ => _root_.id) ?_⟩
        refine fun b mem' kind home => .inl ((sent b mem').resolve_left fun child => same ?_)
        exact List.inj_on_of_nodup_map m.ids mem member (home.symm.trans ((K.homeward b child kind).1.trans owner.symm))
    · rw [away _ (by simp)] at inside
      exact mono _ (old.queues mem p inside)
    · -- The card takes only a sender that waits, and its stage has started.
      obtain ⟨place, g, taken, at', flow⟩ := taken
      intro _ f slept is
      obtain ⟨pair, off⟩ := alone slept at' (UScalar.eq_of_val_eq (flow.symm.trans is.symm))
      have seats := now.attended
      rw [← now.occurs.image] at seats
      refine stands.senders.awake at' (taken_waits seats taken at') ?_ off
      intro _ is
      exact (Sourced.falcon (g := g) is).other pair
    · intro carries f slept is
      rw [eq] at queued waits
      obtain ⟨flow, kind⟩ := waiting_of listed sync member queued waits
      rw [← eq] at waits
      refine tame t d (List.mem_of_getElem? waits) (kind.mp carries) ?_
      rw [show d.flow = f from UScalar.eq_of_val_eq (flow.symm.trans is.symm)]; exact slept

/-! ## The start of a run -/

instance (k : PacketKind) : Decidable (Carrying k) := by unfold Carrying; infer_instance

/-- The descriptor is data or feedback. -/
def travels (d : image.PacketDescriptor) : Bool := decide (Carrying (kindOf d.kind))

/-- **What an image with stages must satisfy.** Each field is a finite check over the tables of the image. For an accepted image all of
    them follow from the returns of the validator (`Accept.Accepted.startable`). -/
structure Startable (im : image.SimulationImage) : Prop where
  joined : Joined im
  staffed : Staffed im
  /-- No stage has counted more ends than it waits for. -/
  within : ∀ s ∈ im.host_states.val, Within s.stages.val
  /-- **No initial data or feedback belongs to a pair whose stage has not started** (`validate.senders.awake`). No checkpoint of a run
      is refused for it: by `resting` no state of a run from such an image has a packet like this in a queue or on a link. -/
  unsent : ∀ q ∈ im.initial_packets.val, travels q = true → ∀ s ∈ im.host_states.val, ∀ (i : Nat) (g : image.FlowGeneratorState),
    Dormant s.stages.val i → s.generators.val[i]? = some g → QueuePair g → g.flow ≠ q.flow

/-- **Each selective receiver passed its check against the sender of its flow** (`selective::sender`). -/
def ReceiversFit (im : image.SimulationImage) : Prop :=
  ∀ h ∈ im.host_states.val, ∀ state, h.roce_selective = some state → ∀ p ∈ state.receivers.val,
    ∃ h' ∈ im.host_states.val, ∃ g ∈ h'.generators.val, ∃ r s, g.kind = .Roce r ∧ recordFor h'.roce_selective g.flow = some s ∧
      validate.selective.receiver r s p = ok (.Ok ())

/-- **Each host of the image starts in a state that its steps keep.** For an accepted image this follows from the returns of the validator
    (`Accept.Accepted.checked`). -/
structure HostsStart (im : image.SimulationImage) : Prop where
  senders : ∀ s ∈ im.host_states.val, SendersStand im.stop_time_ns s.roce_selective s.generators.val s.stages.val
  receivers : ReceiversFit im
  /-- For NSCC the validator checks the same selective recovery row before
      the separate history proof starts tracking the congestion window. -/
  nsccRows : ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ r s n, g.kind = .Roce r →
    recordFor h.roce_selective g.flow = some s → controlFor h.roce_selective g.flow = some n → SelectiveProof.SenderInv g r s
  stages : Startable im
  constants : ConstantsAll im
  /-- Only a flow of a queue pair has cut packets (`validate.senders.carries`). -/
  uncut : Uncut im
  silent : Silent im
  numbered : PacketsApart im

/-- The configuration of the sender is valid, whether its stage has started or not. So the receiver starts in a valid state too. -/
theorem HostsStart.receivers_valid {im : image.SimulationImage} (start : HostsStart im) : ∀ s ∈ im.host_states.val, ∀ state,
    s.roce_selective = some state → ∀ p ∈ state.receivers.val, SelectiveProof.ReceiverInv p := by
  intro h inH state is q mem
  obtain ⟨h', inH', g, inG, r, s, kind, look, check⟩ := start.receivers h inH state is q mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inG
  have pair : QueuePair g := .inl ⟨r, kind⟩
  have inv : SelectiveProof.SenderInv g r s := by
    by_cases off : Dormant h'.stages.val i
    · cases (start.senders h' inH').fresh at' pair off with
      | goBackN _ record => cases record.symm.trans look
      | selective kind' record state timer => cases kind.symm.trans kind'; cases look.symm.trans record; exact (state.inv timer).1
      | hpcc kind' | swift kind' => cases kind.symm.trans kind'
    · cases (start.senders h' inH').stands at' pair off with
      | goBackN record => cases record.symm.trans look
      | selective record _ stands => cases kind.symm.trans stands.kind; cases look.symm.trans record; exact stands.inv
      | nscc _ _ control => exact start.nsccRows _ inH' g inG r s _ kind look control
      | hpcc stands | swift stands => cases kind.symm.trans stands.kind
  exact (SelectiveProof.validate_selective_receiver_admits inv.facts.mtu inv.facts.total inv.facts.reorder inv.facts.reorderMax check).1

/-- **It holds at the start of the run.** -/
theorem Resting.initial {mode : scalar.ObservationMode}
    (first' : HostsStart r.net) (ordered : ∀ s ∈ r.net.host_states.val, Gates s.pfc) (nodes : r.image.nodes = r.net.nodes.val.map descriptor)
    (events : r.image.initialEvents = r.net.initial_events.val.map (project (Start.bitOf r.net))) (listed : Listed r.image r.values.identity)
    {before : MachineState Rows} {x : Rust} (start : Start.Starts r.net mode x) (sync : Synced r.image r.shape x before)
    (init : InitialMachine r.image before) : Resting r before := by
  have during : r.During x before := by obtain ⟨_, _, _, _, inv⟩ := sync; exact inv.2.2.2.2.2.2.2
  -- The host of the start is the one of the image.
  have whole : ∀ {id slot : Nat}, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → ∀ {s₀}, r.net.host_states.val[slot]? = some s₀ →
      ∃ h, (states x.hosts)[slot]? = some h ∧ (before.localState ⟨id, .host, slot⟩).privateState.rest.state = erase h ∧
        (before.localState ⟨id, .host, slot⟩).privateState.rest.index = (indices x.hosts)[slot]? ∧ h.generators = s₀.generators ∧ h.stages = s₀.stages ∧
          h.next_payload_seq = s₀.next_payload_seq ∧ h.roce_selective = s₀.roce_selective ∧ h.pfc = s₀.pfc := by
    intro id slot mem s₀ first
    obtain ⟨h, host, state, index, _⟩ := host_at sync mem
    have copy := (List.forall₂_iff_get.mp start.hosts).2 slot (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
    exact ⟨h, host, state, index, by rw [copy.1], by rw [copy.1], by rw [copy.1], by rw [copy.1], by rw [copy.1]⟩
  -- A stored packet is a packet of the image, so it is of no pair that sleeps.
  have quiet : ∀ {k e}, packets x k = some e → Carrying (kindOf e.descriptor.kind) → ¬Slept r before e.descriptor.flow := by
    rintro k e stored carries ⟨id, slot, s₀, i, g₀, mem, first, at₀, flow, pair, dormant⟩
    have stored : Start.packets x k = some e := stored
    rw [start.table] at stored
    obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.mp stored
    have given := Start.image_packet (List.mem_of_find?_eq_some found)
    obtain ⟨h, _, state, _, _, same, _⟩ := whole mem first
    rw [state] at dormant
    change Dormant h.stages.val i at dormant
    rw [same] at dormant
    exact first'.stages.unsent b given (by unfold travels; exact decide_eq_true carries) s₀ (List.mem_of_getElem? first) i _ dormant at₀ pair flow
  have free : ∀ {k u}, r.facts.content x k = some u → Free r before k := by
    intro k u here carries f slept is
    obtain ⟨e, stored, _⟩ := Option.bind_eq_some_iff.mp (show (packets x k).bind _ = some u from here)
    obtain ⟨flow, kind⟩ := identity_of listed during stored
    refine quiet stored (kind.mp carries) ?_
    rw [show e.descriptor.flow = f from UScalar.eq_of_val_eq (flow.symm.trans is.symm)]; exact slept
  refine ⟨fun {id slot} mem s₀ first => ?_, fun mem k inside => ?_, fun b mem remote => ?_⟩
  · obtain ⟨h, host, state, index, gens, same, next, records, link⟩ := whole mem first
    have inside := List.mem_of_getElem? first
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun l is g₀ mem₀ => ?_, fun t d waits carries => ?_, ?_⟩
    · rw [state]
      change SendersStand r.net.stop_time_ns h.roce_selective h.generators.val h.stages.val
      rw [gens, same, records]; exact first'.senders s₀ inside
    · rw [state]; change Within h.stages.val; rw [same]; exact first'.stages.within s₀ inside
    · rw [state]
      change ∀ state, h.roce_selective = some state → _
      rw [records]; exact first'.receivers_valid s₀ inside
    · rw [state]
      refine (ordered s₀ inside).same ?_
      change (HostArm.unrecorded h.pfc).map _ = _
      rw [link]
      rcases s₀.pfc with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl
    · unfold finder at is
      obtain ⟨slot', has, rfl⟩ := Option.map_eq_some_iff.mp is
      rw [index] at has
      obtain ⟨i, at₀⟩ := List.mem_iff_getElem?.mp mem₀
      exact start.complete has host (by rw [gens]; exact at₀)
    · obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp waits
      obtain ⟨arena, _⟩ := sync
      have row := arena _ mem
      change (((hostStorage r.values.sent).rows x .host).map (decode ((hostStorage r.values.sent).table x)))[slot]? = _ at row
      obtain ⟨R, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ row)
      rw [← eq] at at'
      change (R.queue.map _)[i]? = _ at at'
      rw [List.getElem?_map] at at'
      obtain ⟨k, _, at'⟩ := Option.map_eq_some_iff.mp at'
      obtain ⟨u, table, is⟩ := Option.map_eq_some_iff.mp at'
      obtain ⟨e, stored, rfl⟩ := Option.map_eq_some_iff.mp (show (packets x k).map resident = some u from table)
      cases is
      exact quiet stored carries
    · obtain ⟨n, inN, is⟩ := List.mem_map.mp (nodes ▸ mem)
      unfold descriptor at is
      simp only [NodeDescriptor.mk.injEq] at is
      obtain ⟨rfl, role, rfl⟩ := is
      obtain ⟨comes, held⟩ := first'.numbered n inN (by cases k : n.kind with | Host => rfl | Switch => rw [k] at role; cases role) s₀ first
      generalize (before.localState _).privateState.rest = k at state ⊢
      have gens : k.state.generators = s₀.generators := by rw [state]; exact gens
      have same : k.state.stages = s₀.stages := by rw [state]; exact same
      have next : k.state.next_payload_seq = s₀.next_payload_seq := by rw [state]; exact next
      have held : ∀ p, OnTimer k.state.generators.val k.state.stages.val p → _ := fun p ⟨i, g, c, at', kind, gate, waits⟩ =>
        held i g p ⟨same ▸ gate, g, c, gens ▸ at', kind⟩ (gens ▸ at') waits
      refine ⟨fun b mem kind home => ?_, fun p is => next ▸ (held p is).1⟩
      rw [init.1, canonicalizeEvents] at mem
      have mem : b ∈ r.image.initialEvents := by simpa using (mem_insertEvents_iff ..).mp mem
      rw [events] at mem
      obtain ⟨e, inE, rfl⟩ := List.mem_map.mp mem
      have kind := kind_arrival kind
      have home : e.target = n.id := UScalar.eq_of_val_eq home
      exact ⟨next ▸ comes e inE kind home, fun is => (held _ is).2 e inE kind home rfl⟩
  · obtain ⟨u, here⟩ := Option.ne_none_iff_exists'.mp (during.rests.waits _ mem k inside)
    exact free here
  · obtain ⟨u, here, _⟩ := during.comes b mem (.inl remote)
    exact free here

theorem Resting.start {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (first' : HostsStart r.net) (ordered : ∀ s ∈ r.net.host_states.val, Gates s.pfc) (nodes : r.image.nodes = r.net.nodes.val.map descriptor)
    (events : r.image.initialEvents = r.net.initial_events.val.map (project (Start.bitOf r.net))) (listed : Listed r.image r.values.identity)
    {B : model.TransitionHandler → Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts r.net mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after)
    (init : InitialMachine r.image before) : Resting r before :=
  Resting.initial first' ordered nodes events listed start run.began init

/-- **In each state of the run no packet of a pair that sleeps waits or is on a link.** -/
theorem resting {B : model.TransitionHandler → Body Rows} (W : Walks r B) {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    {t : DispatchProof.Tables r.d r.image} (p : Start.Passed im via) (bound : Start.Bound im) (first : HostsStart im) (own : r.net = im)
    (nodes : r.image.nodes = im.nodes.val.map descriptor) (events : r.image.initialEvents = im.initial_events.val.map (project (Start.bitOf im)))
    (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net) (m : Machine r)
    (listed : Listed r.image r.values.identity) (mapped : Mapped r t)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after)
    (init : InitialMachine r.image before) :
    ∀ f ∈ frames, ∃ s, Resting r s ∧ f.node ∈ r.image.nodes ∧ f.parent ∈ s.pending ∧ f.input = s.localState f.node := by
  subst own
  refine run.loop.whole run.protocol.laws run.start (Resting r) (Resting.start first bound.ascending nodes events listed start run init) ?_
  intro f mem s s' old _ member live input here away sent
  obtain ⟨_, h, a, mark, seq, rows, req, parent, branch, called, _⟩ := run.loop.called f mem
  have some' : 0 < r.net.nodes.val.length := by
    obtain ⟨n, inN, _⟩ := List.mem_map.mp (nodes ▸ member)
    exact List.length_pos_of_mem inN
  exact old.step W m listed mapped p.single first.stages.joined bound.controlled first.stages.staffed first.constants first.uncut first.silent some' fits member live input here away sent
    ((Run.within run.serial f mem).trans_eq stop) ⟨h, a, mark, seq, rows, req, parent, branch, called⟩ (run.shown f mem)

/-- **Each step of a host starts from a valid state of its senders, its stages and its receivers**, and the run gives the event what the
    step needs (`Heeds`). -/
theorem stands_in {B : model.TransitionHandler → Body Rows} (W : Walks r B) {im : image.SimulationImage} {via : Wiring.Choices}
    {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y} [Ord M]
    {t : DispatchProof.Tables r.d r.image} (p : Start.Passed im via) (bound : Start.Bound im) (first : HostsStart im) (own : r.net = im)
    (nodes : r.image.nodes = im.nodes.val.map descriptor) (events : r.image.initialEvents = im.initial_events.val.map (project (Start.bitOf im)))
    (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net) (m : Machine r)
    (listed : Listed r.image r.values.identity) (mapped : Mapped r t)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after)
    (init : InitialMachine r.image before) {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (mem : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames) :
    HostStands r.net input.privateState.rest ∧ Heeds r a input.privateState.rest := by
  obtain ⟨s, old, member, live, eq⟩ := resting W p bound first own nodes events stop fits m listed mapped start run init _ mem
  obtain ⟨x', s1, sync, pending, eq'⟩ := run.shown _ mem
  obtain ⟨_, h, a', mark', _, _, _, parent, _, called, _⟩ := run.loop.called _ mem
  subst own
  exact old.heeds listed p.single first.constants first.uncut first.silent fits member sync live pending eq eq'
    ((Run.within run.serial _ mem).trans_eq stop) ((W.owner called).trans (congrArg (·.target) parent).symm)

end DispatchProof.OnSpec
