import Proof.Dispatch.OnSpec.StageQueue
import Proof.Dispatch.OnSpec.StageIndex
import Proof.Dispatch.Open

/-! # No feedback before the stage of a pair starts

A pair whose stage has not started has sent nothing. So no data packet of its flow is in a queue or on a link, and no feedback for it.
`Rest` says this of the whole machine, together with what `Sides` says of each host. Each step keeps it: a step queues and sends only
packets of flows whose pairs do not sleep, and no pair falls asleep again. The witness is in `StageWitness`. -/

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

/-- **A packet that a step sends on is from the queue of the LP**, if it is data or feedback. -/
theorem sent_on {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {input : RoleState Rows n.kind} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows n.kind}
    (call : bodies r h h n a mark input seq rows req res) : ∀ c ∈ res.children, c.kind = .remoteArrival → Carrying (r.image.packetIdentity c.payload).kind →
      ∃ (i : Nat) (t : Option Nat) (d : image.PacketDescriptor), input.serviceQueue[i]? = some c.payload ∧
        input.privateState.waiting[i]? = some (some (t, d)) := by
  have serve : Serves r.image r.port h n a mark input seq rows req res → ∀ c ∈ res.children, c.kind = .remoteArrival →
      Carrying (r.image.packetIdentity c.payload).kind → ∃ (i : Nat) (t : Option Nat) (d : image.PacketDescriptor),
        input.serviceQueue[i]? = some c.payload ∧ input.privateState.waiting[i]? = some (some (t, d)) := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ c mem remote carries
    split at pick
    · obtain ⟨_, rfl⟩ := pick; cases mem
    · rename_i i _
      obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp inside with ahead | pair
      · exact absurd (carrying_lane.mp carries) (first x (Option.mem_toList.mp ahead)).lane
      · obtain ⟨t, d, there, _⟩ := leaves.packet
        refine ⟨i, t, d, ?_, there⟩
        rw [leaves.at']
        simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
        rcases pair with rfl | rfl <;> rfl
  have complete : Completes r.image (ports (finishing r.HPCC)) h n a mark input seq rows req res → ∀ c ∈ res.children, c.kind = .remoteArrival → False := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ c mem remote
    change c ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases remote
    · cases mem
  have joined : ∀ {from' to' q busy marks j}, Model.Joins r.image n a mark from' to' q busy marks j rows → res.children = rows.map Recorded.wire →
      ∀ c ∈ res.children, c.kind = .remoteArrival → ¬Carrying (r.image.packetIdentity c.payload).kind := by
    intro _ _ _ _ _ j joins sent c mem remote carries
    rw [sent] at mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    change kind x.event.kind = _ at remote
    rcases joins.children x inside with ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ | leaves
    any_goals (rw [k] at remote; cases remote)
    replace carries : Carrying (r.image.packetIdentity x.event.payload.val).kind := carries
    rw [leaves.carries, leaves.notice] at carries
    simp [Carrying] at carries
  intro c mem remote carries
  cases h with
  | HostTxReady => exact serve call c mem remote carries
  | SwitchTxReady => exact serve call c mem remote carries
  | HostTxComplete => exact (complete call c mem remote).elim
  | SwitchTxComplete => exact (complete call c mem remote).elim
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    exact absurd carries (joined call.joins (by rw [call.result, call.wires]; rfl) c mem remote)
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    exact absurd carries (joined call.joins (by rw [call.result, call.wires]; rfl) c mem remote)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact absurd carries (joined call.joins (by rw [call.result, call.wires]; rfl) c mem remote)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · rcases (call.children c mem).1 with k | k <;> cases k.symm.trans remote
    · exact absurd carries (joined call.joins (by rw [call.result, call.wires]; rfl) c mem remote)
  | SwitchRemoteArrival =>
    obtain ⟨p, q, busy, marks, l, call⟩ := call
    rw [call.result] at mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    rcases call.sends x inside with woken | first
    · change kind x.event.kind = _ at remote
      rw [woken.kind] at remote; cases remote
    · exact absurd (carrying_lane.mp carries) first.lane

/-- **A packet that joins the queue of a switch arrives from a link.** -/
theorem switch_joins {h : model.TransitionHandler} {n : NodeDescriptor} (switch : n.kind = .switch) {a : Raw} {mark : Bool} {input : RoleState Rows n.kind}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows n.kind}
    (call : bodies r h h n a mark input seq rows req res) : ∀ p ∈ res.nextState.serviceQueue,
      p ∈ input.serviceQueue ∨ a.kind = .RemoteArrival ∧ p = a.payload.val := by
  have serve : Serves r.image r.port h n a mark input seq rows req res → ∀ p ∈ res.nextState.serviceQueue, p ∈ input.serviceQueue := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ u mem
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact mem
    · obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick; exact List.mem_of_mem_eraseIdx mem
  have complete : Completes r.image (ports (finishing r.HPCC)) h n a mark input seq rows req res → ∀ p ∈ res.nextState.serviceQueue, p ∈ input.serviceQueue := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ u mem
    exact mem
  intro u mem
  have host : n.kind ≠ .host := by rw [switch]; simp
  cases h with
  | HostTxReady => exact .inl (serve call u mem)
  | SwitchTxReady => exact .inl (serve call u mem)
  | HostTxComplete => exact .inl (complete call u mem)
  | SwitchTxComplete => exact .inl (complete call u mem)
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host host
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host host
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host host
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, k, _⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd k host
    · exact absurd call.host host
  | SwitchRemoteArrival =>
    obtain ⟨p, q, busy, marks, l, call⟩ := call
    have read := call.read
    subst read
    rw [call.result] at mem
    rcases call.mem.mp (show u ∈ l.queue a q from mem) with ⟨_, eq⟩ | old
    · exact .inr ⟨call.remote, eq⟩
    · exact .inl old

/-! ## The packets of the run -/

theorem known_of {x : Rust} {s : MachineState Rows} (during : r.During x s) {p : Nat}
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x p = some e) : r.values.identity p = some (factsOf e.descriptor) := by
  have now : r.facts.identity x p = some (factsOf e.descriptor) := by change (packets x p).map _ = _; rw [stored]; rfl
  exact identified_iff.mpr ⟨during.known _ _ now, (during.fits _ _ now).imp And.left _root_.id⟩

/-- A packet of the store has the flow and the kind that the image gives its id. -/
theorem identity_of (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (during : r.During x s) {p : Nat}
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x p = some e) :
    (r.image.packetIdentity p).flow = e.descriptor.flow.val ∧ (r.image.packetIdentity p).kind = kindOf e.descriptor.kind := by
  rw [listed.packet (known_of during stored)]; exact ⟨rfl, rfl⟩

/-- The descriptor of a packet that waits has the flow and the kind that the image gives its id. -/
theorem waiting_of (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {n : NodeDescriptor}
    (mem : n ∈ r.image.nodes) {i p : Nat} {t : Option Nat} {d : image.PacketDescriptor} (queued : (s.localState n).serviceQueue[i]? = some p)
    (waits : (s.localState n).privateState.waiting[i]? = some (some (t, d))) :
    (r.image.packetIdentity p).flow = d.flow.val ∧ (r.image.packetIdentity p).kind = kindOf d.kind := by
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

/-- **`f` is the flow of a pair that sleeps**, at some host of the machine. -/
def Slept (r : Setting HeapT M A Y) (s : MachineState Rows) (f : event.FlowId) : Prop :=
  ∃ (id slot : Nat) (s₀ : image.HostState) (i : Nat) (g₀ : image.FlowGeneratorState), (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes ∧
    r.net.host_states.val[slot]? = some s₀ ∧ Sleeps s₀ (s.localState ⟨id, .host, slot⟩).privateState.rest.state.stages.val i ∧
      s₀.generators.val[i]? = some g₀ ∧ g₀.flow = f

/-- The packet `p` is no data and no feedback of a pair that sleeps. -/
def Free (r : Setting HeapT M A Y) (s : MachineState Rows) (p : Nat) : Prop :=
  Carrying (r.image.packetIdentity p).kind → ∀ f, Slept r s f → f.val ≠ (r.image.packetIdentity p).flow

/-- The index of the host finds each sender that the host has in the image. -/
def Finds (s₀ : image.HostState) (k : HostArm.Kept) : Prop :=
  ∀ l, finder k = some l → ∀ g₀ ∈ s₀.generators.val, stage_index.KeyedList.first_position l g₀.flow ≠ ok none

/-- **What each state of a run with stages keeps.** No packet of a pair that sleeps waits or is on a link. -/
structure Resting (r : Setting HeapT M A Y) (s : MachineState Rows) : Prop where
  hosts : ∀ {id slot : Nat}, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → ∀ {s₀}, r.net.host_states.val[slot]? = some s₀ →
    Sided r.net s₀ (s.localState ⟨id, .host, slot⟩).privateState.rest ∧ Finds s₀ (s.localState ⟨id, .host, slot⟩).privateState.rest ∧
      Tame (Slept r s) (s.localState ⟨id, .host, slot⟩).privateState.waiting
  queues : ∀ {id slot : Nat}, (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes → ∀ p ∈ (s.localState ⟨id, .switch, slot⟩).serviceQueue, Free r s p
  links : ∀ b ∈ s.pending, b.kind = .remoteArrival → Free r s b.payload

/-- The senders of a host keep their flows. -/
theorem OccursAt.fixed {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) {s₀ : image.HostState}
    (first : net.host_states.val[slot]? = some s₀) : k.state.generators.val.map fixedOf = s₀.generators.val.map fixedOf := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, first, Option.map_some, Option.some.injEq] at same
  rw [state]; exact same

section
variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} {s₀ : image.HostState} {i : Nat}

theorem OccursAt.before (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) {g : image.FlowGeneratorState}
    (at' : k.state.generators.val[i]? = some g) : ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ g₀.flow = g.flow := by
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at same
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨g₀, at₀, congrArg Prod.fst eq⟩

theorem OccursAt.after (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) {g₀ : image.FlowGeneratorState}
    (at₀ : s₀.generators.val[i]? = some g₀) : ∃ g, k.state.generators.val[i]? = some g ∧ g.flow = g₀.flow := by
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at₀, Option.map_some] at same
  obtain ⟨g, at', eq⟩ := Option.map_eq_some_iff.mp same
  exact ⟨g, at', congrArg Prod.fst eq⟩

end

/-- No pair falls asleep. -/
theorem Slept.fewer {s s' : MachineState Rows} (less : ∀ {id slot : Nat}, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → ∀ i,
    Dormant (s'.localState ⟨id, .host, slot⟩).privateState.rest.state.stages.val i → Dormant (s.localState ⟨id, .host, slot⟩).privateState.rest.state.stages.val i)
    {f : event.FlowId} (new : Slept r s' f) : Slept r s f := by
  obtain ⟨id, slot, s₀, i, g₀, mem, first, sleeps, at₀, flow⟩ := new
  exact ⟨id, slot, s₀, i, g₀, mem, first, ⟨less mem i sleeps.1, sleeps.2⟩, at₀, flow⟩

/-- **Each step keeps it.** `mapped` says that the course of a packet starts at the source of its flow. -/
theorem Resting.step {t : DispatchProof.Tables r.d r.image} (m : Machine r) (listed : Listed r.image r.values.identity) (mapped : Mapped r t) (one : OneSender r.net) (joined : Joined r.net)
    (all : Controlled r.net) (staffed : Staffed r.net) (separate : Edges.Separate r.net) (fits : r.fits = Edges.Fits r.net) {f : Frame Rows} {s s' : MachineState Rows} (old : Resting r s)
    (member : f.node ∈ r.image.nodes) (live : f.parent ∈ s.pending) (input : f.input = s.localState f.node)
    (here : s'.localState f.node = f.result.nextState) (away : ∀ n, n ≠ f.node → s'.localState n = s.localState n)
    (sent : ∀ b ∈ s'.pending, b ∈ f.result.children ∨ b ∈ s.pending)
    (time : f.parent.key.timeNs ≤ r.net.stop_time_ns.val)
    (called : ∃ h a mark seq rows req, f.parent = wire a mark ∧ handler h = (f.node.kind, kind a.kind) ∧ bodies r h h f.node a mark f.input seq rows req f.result)
    (shown : ∃ x s1, Synced r.image r.shape x s1 ∧ f.parent ∈ s1.pending ∧ f.input = s1.localState f.node) : Resting r s' := by
  obtain ⟨h, a, mark, seq, rows, req, parent, branch, called⟩ := called
  obtain ⟨x, s1, sync, pending, eq⟩ := shown
  obtain ⟨⟨id, role, slot⟩, e, st, res⟩ := f
  simp only at member live input here away sent time parent branch called pending eq
  subst parent
  -- A packet that the LP sends on is free, if it was free in the queue.
  have forwards : (∀ (i p : Nat) (t : Option Nat) (d : image.PacketDescriptor), st.serviceQueue[i]? = some p → st.privateState.waiting[i]? = some (some (t, d)) → Free r s p) →
      (∀ p, Free r s p → Free r s' p) → ∀ b ∈ s'.pending, b.kind = .remoteArrival → Free r s' b.payload := by
    intro queue mono b mem remote
    rcases sent b mem with child | was
    · intro carries
      obtain ⟨i, t, d, queued, waits⟩ := sent_on called b child remote carries
      exact mono _ (queue i _ t d queued waits) carries
    · exact mono _ (old.links b was remote)
  cases role with
  | switch =>
    have other : ∀ {id' slot'}, (⟨id', .host, slot'⟩ : NodeDescriptor) ≠ ⟨id, .switch, slot⟩ := by simp
    have less : ∀ {f}, Slept r s' f → Slept r s f := Slept.fewer fun _ _ => by rw [away _ other]; exact _root_.id
    have mono : ∀ p, Free r s p → Free r s' p := fun p free carries f slept => free carries f (less slept)
    refine ⟨fun mem s₀ first => ?_, fun {id' slot'} mem p inside => ?_, forwards (fun i p t d queued _ => ?_) mono⟩
    · rw [away _ other]
      obtain ⟨sided, finds, tame⟩ := old.hosts mem first
      exact ⟨sided, finds, fun t d inside carries slept => tame t d inside carries (less slept)⟩
    · by_cases same : (⟨id', .switch, slot'⟩ : NodeDescriptor) = ⟨id, .switch, slot⟩
      · cases same
        rw [here] at inside
        rcases switch_joins rfl called p inside with was | ⟨remote, rfl⟩
        · exact mono _ (old.queues member p (input ▸ was))
        · exact mono _ (old.links _ live (by change kind a.kind = _; rw [remote]; rfl))
      · rw [away _ same] at inside
        exact mono _ (old.queues mem p inside)
    · exact old.queues member p (input ▸ List.mem_of_getElem? queued)
  | host =>
    have now : OccursAt r.net slot st.privateState.rest := by rw [eq]; exact occurs sync member
    obtain ⟨s₀, first⟩ := Senders.host now
    have ⟨sided, finds, tame⟩ := old.hosts member first
    rw [← input] at sided finds tame
    have during : r.During x s1 := by obtain ⟨_, _, _, _, inv⟩ := sync; exact inv.2.2.2.2.2.2.2
    -- The content of an arriving packet is of the packet with this id.
    have content : Arrives (wire a mark) → ∃ c e, r.values.content a.payload.val a.target.val = some c ∧ packets x a.payload.val = some e ∧
        e.descriptor = c.2 := by
      intro arrives
      obtain ⟨c, now, there, _⟩ := during.comes _ pending arrives
      obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp (show (packets x a.payload.val).bind _ = some c from now)
      split at is
      · cases is
      · cases is; exact ⟨_, e, there, stored, rfl⟩
    have came : h = .HostRemoteArrival → ∀ packet, Brings r.values.content a packet → Carrying (kindOf packet.kind) → ¬Slept r s packet.flow := by
      rintro rfl packet ⟨time, brought⟩ carries slept
      have remote : (wire a mark).kind = .remoteArrival := (congrArg Prod.snd branch).symm
      obtain ⟨c, e, there, stored, is⟩ := content (.inl remote)
      cases Option.some.inj (there.symm.trans brought)
      obtain ⟨flow, kind⟩ := identity_of listed during stored
      have free := old.links _ live remote
      refine free (by change Carrying (r.image.packetIdentity a.payload.val).kind; rw [kind, is]; exact carries) _ slept ?_
      change _ = (r.image.packetIdentity a.payload.val).flow
      rw [flow, is]
    -- A flow has one sender, so a sender that does not sleep has no flow of one that sleeps.
    have alone : ∀ {f}, Slept r s f → ∀ {i g}, st.privateState.rest.state.generators.val[i]? = some g → g.flow = f →
        Sleeps s₀ st.privateState.rest.state.stages.val i := by
      rintro f ⟨id', slot', s₀', i', g₀', mem', first', sleeps, at₀', flow'⟩ i g at' flow
      obtain ⟨g₀, at₀, same⟩ := now.before first at'
      obtain ⟨rfl, rfl⟩ := one first first' at₀ at₀' (same.trans (flow.trans flow'.symm))
      obtain rfl := Option.some.inj (first.symm.trans first')
      cases sole m.owned member mem' ⟨rfl, rfl⟩
      rw [input]; exact sleeps
    have home : h = .HostPacketArrival → ∀ t d, r.brings a = some (t, d) → Slept r s d.flow →
        ∃ (i : Nat) (g : image.FlowGeneratorState), st.privateState.rest.state.generators.val[i]? = some g ∧
          Sleeps s₀ st.privateState.rest.state.stages.val i ∧ g.flow = d.flow := by
      rintro rfl t d brought slept
      have arrival : (wire a mark).kind = .packetArrival := (congrArg Prod.snd branch).symm
      obtain ⟨c, e, there, stored, is⟩ := content (.inr arrival)
      unfold Setting.brings at brought
      rw [there] at brought
      have flow : d.flow = e.descriptor.flow := by cases brought; rw [is]
      obtain ⟨data, head⟩ := (during.begins _ pending).source arrival
      have ⟨id', slot', s₀', i', g₀', mem', first', sleeps, at₀', flow'⟩ := slept
      obtain ⟨fd, inside, own, source⟩ := mapped.placed _ mem' rfl s₀' first' g₀' (List.mem_of_getElem? at₀')
      have kind : (factsOf e.descriptor).kind = .data := (identity_of listed during stored).2.symm.trans data
      have := mapped.head listed (known_of during stored) kind inside (own.trans (flow'.trans flow))
      have target : id' = id := by
        have owner : id = a.target.val := by obtain ⟨_, _, _, _, _, _, _, call⟩ := called; exact call.owner
        have := Option.some.inj (head.symm.trans this)
        exact source.symm.trans (this.symm.trans owner.symm)
      cases List.inj_on_of_nodup_map m.ids mem' member target
      obtain rfl := Option.some.inj (first.symm.trans first')
      obtain ⟨g, at', same⟩ := now.after first at₀'
      exact ⟨i', g, at', alone slept at' (same.trans flow'), same.trans flow'⟩
    have K := Sides.step (r := r) rfl now one joined all staffed separate first time called
      (fun is => told fits sync pending (.inl (by subst is; exact (congrArg Prod.snd branch).symm)))
      (fun is packet brought feedback i g at' flow sleeps =>
        came is packet brought (.inr feedback) (by
          obtain ⟨g₀, at₀, same⟩ := now.before first at'
          exact ⟨id, slot, s₀, i, g₀, member, first, input ▸ sleeps, at₀, same.trans flow⟩)) sided
    have A := Adds.step (W := Slept r s) now one joined all staffed first called sided
      (fun i g at' awake slept => awake (alone slept at' rfl))
      (fun l is i g at' => by obtain ⟨g₀, at₀, same⟩ := now.before first at'; exact same ▸ finds l is g₀ (List.mem_of_getElem? at₀))
      came home tame
    have less : ∀ {f}, Slept r s' f → Slept r s f := Slept.fewer fun {id' slot'} _ i => by
      by_cases same : (⟨id', .host, slot'⟩ : NodeDescriptor) = ⟨id, .host, slot⟩
      · cases same
        rw [here, ← input]; exact K.fewer i
      · rw [away _ same]; exact _root_.id
    have mono : ∀ p, Free r s p → Free r s' p := fun p free carries f slept => free carries f (less slept)
    refine ⟨fun {id' slot'} mem s₁ first' => ?_, fun mem p inside => ?_, forwards (fun i p t d queued waits => ?_) mono⟩
    · by_cases same : (⟨id', .host, slot'⟩ : NodeDescriptor) = ⟨id, .host, slot⟩
      · cases same
        obtain rfl := Option.some.inj (first.symm.trans first')
        rw [here]
        exact ⟨K.sided, fun l is => finds l (A.table.symm.trans is), fun t d inside carries slept => A.tame t d inside carries (less slept)⟩
      · rw [away _ same]
        obtain ⟨sided, finds, tame⟩ := old.hosts mem first'
        exact ⟨sided, finds, fun t d inside carries slept => tame t d inside carries (less slept)⟩
    · rw [away _ (by simp)] at inside
      exact mono _ (old.queues mem p inside)
    · intro carries f slept is
      rw [eq] at queued waits
      obtain ⟨flow, kind⟩ := waiting_of listed sync member queued waits
      rw [← eq] at waits
      refine tame t d (List.mem_of_getElem? waits) (by rw [← kind]; exact carries) ?_
      rw [show d.flow = f from UScalar.eq_of_val_eq (flow.symm.trans is.symm)]; exact slept

end DispatchProof.OnSpec
