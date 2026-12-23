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

/-- A packet of the store has the flow and the kind that the image gives its id. -/
theorem identity_of (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (during : r.During x s) {p : Nat}
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x p = some e) :
    (r.image.packetIdentity p).flow = e.descriptor.flow.val ∧ (r.image.packetIdentity p).kind = kindOf e.descriptor.kind := by
  have now : r.facts.identity x p = some (factsOf e.descriptor) := by change (packets x p).map _ = _; rw [stored]; rfl
  have known : r.values.identity p = some (factsOf e.descriptor) :=
    identified_iff.mpr ⟨during.known _ _ now, (during.fits _ _ now).imp And.left _root_.id⟩
  rw [listed.packet known]; exact ⟨rfl, rfl⟩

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

end DispatchProof.OnSpec
