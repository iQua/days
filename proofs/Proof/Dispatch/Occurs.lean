import Proof.Dispatch.Assembly
import Proof.Dispatch.TcpAckSpec
import Proof.Dispatch.TcpTimeoutArm
import Proof.Dispatch.TcpAckArrival

/-! # The states of a run that the protocol steps start from

Each step of a run starts in a state for which the invariant of the run holds (`Execution.shown`).
`Occurs` says what that means for the host of the step, without the machine around it, so that the
rows of `OnSpec` do not depend on the run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **The host at `slot` has the state `k` in a state of the run.** `net` is the image. -/
def OccursAt (net : image.SimulationImage) (slot : Nat) (k : HostArm.Kept) : Prop :=
  ∃ (x : Rust) (s : image.HostState), Still net x ∧ (states x.hosts)[slot]? = some s ∧
    k.state = erase s ∧ k.index = (indices x.hosts)[slot]? ∧ k.net = net

/-- **A host has the state `k` in a state of the run.** -/
def Occurs (net : image.SimulationImage) (k : HostArm.Kept) : Prop :=
  ∃ (x : Rust) (slot : Nat) (s : image.HostState), Still net x ∧ (states x.hosts)[slot]? = some s ∧
    k.state = erase s ∧ k.index = (indices x.hosts)[slot]? ∧ k.net = net

theorem OccursAt.occurs {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) : Occurs net k := by
  obtain ⟨x, s, now⟩ := now; exact ⟨x, slot, s, now⟩

/-- The state of a host in the model is the one of its slot. -/
theorem host_at {HeapT M A Y : Type} {r : Setting HeapT M A Y} {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s)
    {id slot : Nat} (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    ∃ h, (states x.hosts)[slot]? = some h ∧ (s.localState ⟨id, .host, slot⟩).privateState.rest.state = erase h ∧
      (s.localState ⟨id, .host, slot⟩).privateState.rest.index = (indices x.hosts)[slot]? ∧
      (s.localState ⟨id, .host, slot⟩).privateState.rest.net = x.image := by
  obtain ⟨arena, _⟩ := sync
  have at' := arena _ mem
  change ((hosts r.values.sent x).map _)[slot]? = _ at at'
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  unfold hosts at row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨h, host, rfl⟩ := Option.map_eq_some_iff.mp row
  rw [← eq]
  exact ⟨h, host, rfl, rfl, rfl⟩

/-- The state of a host in the model is a state of the run. -/
theorem occurs {HeapT M A Y : Type} {r : Setting HeapT M A Y} {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s)
    {id slot : Nat} (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    OccursAt r.net slot (s.localState ⟨id, .host, slot⟩).privateState.rest := by
  obtain ⟨h, host, state, index, net⟩ := host_at sync mem
  obtain ⟨_, _, _, _, inv⟩ := sync
  have still : Still r.net x := inv.2.2.2.2.2.2.2.still
  exact ⟨x, h, still, host, state, index, net.trans still.image⟩

/-- **What the run says of a packet that arrives**: it is one of the image, or its maker kept its size and its edge. -/
def Told (net : image.SimulationImage) (content : Sent) (a : Raw) : Prop :=
  ∀ packet, Brings content a packet → Given net ((factsOf packet).original net) ∨ Edges.Fits net ((factsOf packet).original net)

theorem told {HeapT M A Y : Type} {r : Setting HeapT M A Y} (fits : r.fits = Edges.Fits r.net) {x : Rust} {s : MachineState Rows}
    (sync : Synced r.image r.shape x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending) (arrives : Arrives (wire a mark)) :
    Told r.net r.values.content a := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  intro packet ⟨time, brought⟩
  obtain ⟨c, here, there, _⟩ := during.comes _ pending arrives
  cases Option.some.inj (there.symm.trans brought)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl : e.descriptor = packet := congrArg Prod.snd (Option.some.inj is)
    have := during.fits _ ((factsOf e.descriptor).original r.net) (identity_of stored)
    have this : Given r.net _ ∨ r.fits _ := this.imp (·.2) id
    rwa [fits] at this

/-- Feedback of a queue pair is of a flow without selective records. -/
theorem Told.cumulative {net : image.SimulationImage} {content : Sent} {a : Raw} (told : Told net content a) (separate : Edges.Separate net)
    {packet : image.PacketDescriptor} (brought : Brings content a packet) (kind : kindOf packet.kind = .feedback) {n : Nat}
    (ends : edgeOf packet = some n) : Edges.Cumulative net packet.flow :=
  by
  have plain : (factsOf packet).original net = factsOf packet := Facts.intact (by change kindOf packet.kind ≠ _; rw [kind]; decide)
  exact Edges.cumulative_feedback separate (factsOf packet) (plain ▸ told _ brought) kind n ends

/-- **What the run says of a switch LP** at an event of time `t`: it has one queue, its WFQ clock is valid and not ahead
    of `t`, and its queue is in the order of its discipline. -/
structure Port (t : Nat) (st : RoleState Rows .switch) : Prop where
  single : ∃ q, st.privateState.rest.queues = [q]
  clock : Clock st.privateState.rest st.wireCopies (st.privateState.waiting ++ st.privateState.serving)
  behind : ∀ wfq, wfqOf st.privateState.rest = some wfq → wfq.last_updated_ns.val ≤ t
  lined : Lines st.privateState.rest st.privateState.cursor st.privateState.waiting
  words : ∀ n ∈ st.serviceQueue, ∃ id : event.PayloadId, id.val = n
  layout : st.privateState.layout = none

/-- Each pending event has the phase of its kind. -/
theorem phased {HeapT M A Y : Type} {r : Setting HeapT M A Y} {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s)
    {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending) : a.key.phase.val = eventPhase (kind a.kind) := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  exact inv.2.2.1.phases _ pending

/-- The state of a switch LP in the model is the one of its slot. -/
theorem switch_at {HeapT M A Y : Type} {r : Setting HeapT M A Y} {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s)
    {id slot : Nat} (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    ∃ w, x.switch_states.val[slot]? = some w ∧
      (s.localState ⟨id, .switch, slot⟩).privateState.rest.queues = w.queues.val.map SwitchArm.erase ∧
      (s.localState ⟨id, .switch, slot⟩).privateState.rest.net = x.image := by
  obtain ⟨arena, _⟩ := sync
  have at' := arena _ mem
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at at'
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  have row : (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes x.switch_pfc_orders x.image))[slot]? =
    some R := row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨w, here, rfl⟩ := Option.map_eq_some_iff.mp row
  rw [← eq]
  exact ⟨w, here, rfl, rfl⟩

/-- The state of a switch LP in the model is a state of the run. -/
theorem port {HeapT M A Y : Type} {r : Setting HeapT M A Y} {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s)
    {id slot : Nat} (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) {e : DaysExecutor.Event} (pending : e ∈ s.pending) :
    (s.localState ⟨id, .switch, slot⟩).privateState.layout = none →
      Port e.key.timeNs (s.localState ⟨id, .switch, slot⟩) := by
  intro layout
  obtain ⟨arena, _, _, _, inv⟩ := sync
  obtain ⟨real, _, _, _, ticking, _, lining, trace⟩ := inv
  have at' := arena _ mem
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at at'
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  have row : (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes x.switch_pfc_orders x.image))[slot]? =
    some R := row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨w, here, rfl⟩ := Option.map_eq_some_iff.mp row
  have size : w.queues.val.length = 1 := by
    have one := layout
    rw [← eq] at one
    have single := (Row.layout_length (SwitchArm.row r.values.sent x.switch_queue_bytes
      x.switch_pfc_orders x.image slot w)).mp one
    simpa only [SwitchArm.row, List.length_map] using single
  obtain ⟨q, one⟩ := List.length_eq_one_iff.mp size
  refine ⟨?_, (ClockAt.one layout).mp (ticking.clocks _ mem), (BehindAt.one layout).mp (ticking.past _ mem _ pending),
    (LinedAt.one layout).mp (lining.1 _ mem), ?_, layout⟩
  · rw [← eq]; exact ⟨SwitchArm.erase q, by change w.queues.val.map SwitchArm.erase = _; rw [one]; rfl⟩
  · rw [← eq]
    simp only [decode, SwitchArm.row, Row.queue, one, List.map_cons, List.map_nil, PortRow.waiting_one, portRow]
    intro n inside
    obtain ⟨v, _, equal⟩ := List.mem_map.mp inside
    exact ⟨v, equal⟩

namespace Occurs
variable {net : image.SimulationImage} {k : HostArm.Kept} (now : Occurs net k)
include now

/-- The image never changes. -/
theorem image : k.net = net := now.choose_spec.choose_spec.choose_spec.2.2.2.2

/-- Each sender counts as the invariant says. -/
theorem counted : ∀ g ∈ k.state.generators.val, Counted k.state.roce_selective g := by
  obtain ⟨x, slot, s, still, host, state, _, _⟩ := now
  rw [state]
  have := at_host still.counted host
  exact this

/-- The index of the host finds a sender of the flow that it is asked for. -/
theorem named {i : stage_index.HostStageSlot} {position : Usize} {flow : event.FlowId} {g : image.FlowGeneratorState}
    (index : k.index = some i) (first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index))
    (at' : k.state.generators.val[position.val]? = some g) : g.flow = flow := by
  obtain ⟨x, slot, s, still, host, state, idx, _⟩ := now
  rw [state] at at'
  rw [idx] at index
  exact found_flow still host index first at'

/-- The index finds the only sender of a flow. -/
theorem lone (one : OneSender net) {position q : Usize} {g : image.FlowGeneratorState} {i : stage_index.HostStageSlot}
    (at' : k.state.generators.val[position.val]? = some g) (index : k.index = some i)
    (first : stage_index.HostStageIndex.first_generator i.index g.flow = ok (some q, i.index))
    (bound : q.val < k.state.generators.val.length) : q = position := by
  obtain ⟨x, slot, s, still, host, state, idx, _⟩ := now
  rw [state] at at'
  rw [idx] at index
  have at' : s.generators.val[position.val]? = some g := at'
  rw [state] at bound
  have bound : q.val < s.generators.val.length := bound
  have there := List.getElem?_eq_getElem bound
  have flow := found_flow still host index first there
  exact UScalar.eq_of_val_eq (one.still still host host there at' flow).2

/-- A TCP sender has the controller that its flow asks for. -/
theorem controlled (all : Controlled net) {g : image.FlowGeneratorState} (sender : g ∈ k.state.generators.val) {t : image.TcpGenerator}
    (kind : g.kind = .Tcp t) {f : image.FlowDescriptor} (route : scalar.image_flow net g.flow = ok (.Ok f)) :
    TcpProof.mode t.control = f.dctcp := by
  obtain ⟨x, slot, s, still, host, state, _, _⟩ := now
  rw [state] at sender
  exact all.still still (List.mem_of_getElem? host) sender kind route

end Occurs

/-! ## The host of the image -/

namespace OccursAt
variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k)
include now

/-- The host of a run has a host in the image. -/
theorem host : ∃ s₀, net.host_states.val[slot]? = some s₀ := by
  have ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s₀, first, _⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨s₀, first⟩

/-- The senders of a host keep their flows and their fixed parts. -/
theorem fixed {s₀ : image.HostState} (first : net.host_states.val[slot]? = some s₀) :
    k.state.generators.val.map fixedOf = s₀.generators.val.map fixedOf := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, first, Option.map_some, Option.some.injEq] at same
  rw [state]; exact same

/-- No call changes the flow or the fixed part of a sender. -/
theorem fixed_at {s₀ : image.HostState} (first : net.host_states.val[slot]? = some s₀) {i : Nat} {g : image.FlowGeneratorState}
    (at' : k.state.generators.val[i]? = some g) : ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ fixedOf g₀ = fixedOf g := by
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at same
  exact Option.map_eq_some_iff.mp same.symm

/-- No two senders of a host have one flow. -/
theorem single (one : OneSender net) {i j : Nat} {g g' : image.FlowGeneratorState} (at' : k.state.generators.val[i]? = some g)
    (there : k.state.generators.val[j]? = some g') (flow : g.flow = g'.flow) : i = j := by
  obtain ⟨s₀, first⟩ := now.host
  obtain ⟨_, at₀, same⟩ := now.fixed_at first at'
  obtain ⟨_, there₀, same'⟩ := now.fixed_at first there
  exact (one first first at₀ there₀ ((congrArg Prod.fst same).trans (flow.trans (congrArg Prod.fst same').symm))).2

/-- The host has a selective record for a flow exactly if it has one in the image. -/
theorem recorded {s₀ : image.HostState} (first : net.host_states.val[slot]? = some s₀) :
    HostArm.recorded k.state.roce_selective = HostArm.recorded s₀.roce_selective := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.records
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, host, first, Option.map_some, Option.some.injEq] at same
  rw [state]
  exact same

/-- The bytes that feedback acknowledges are whole packets of its sender. -/
theorem edge {content : Sent} {a : Raw} (told : Told net content a) {packet : image.PacketDescriptor} (brought : Brings content a packet)
    {i : Nat} {g : image.FlowGeneratorState} (at' : k.state.generators.val[i]? = some g) (own : g.flow = packet.flow) {n : Nat}
    (plain : kindOf packet.kind ≠ .roceTrimmed) (ends : edgeOf packet = some n) {size total : Nat} (fixed : grid g = some (size, total)) : Edge size total n := by
  obtain ⟨s₀, first⟩ := now.host
  obtain ⟨g₀, at₀, same⟩ := now.fixed_at first at'
  have same' : (factsOf packet).original net = factsOf packet := Facts.intact plain
  refine (Edges.edged (t := factsOf packet) (same' ▸ told _ brought) ends s₀ (List.mem_of_getElem? first) g₀ (List.mem_of_getElem? at₀) ((congrArg Prod.fst same).trans own)).1 _ _ ?_
  have eq := congrArg Prod.snd same
  unfold fixedOf at eq
  unfold grid at fixed ⊢
  cases kind : g.kind <;> cases kind₀ : g₀.kind <;> simp_all

end OccursAt

end DispatchProof.OnSpec
