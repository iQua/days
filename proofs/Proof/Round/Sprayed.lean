import Proof.Round.Passing
import Proof.Local.HostRoute
import Proof.Local.HostSource
import Proof.Dispatch.RemoteOpen
import Proof.Dispatch.SprayPaths

/-! # What a run with spraying knows between two events

With spraying, each data packet of a routed flow gets a path choice when it joins the queue of its host, and it loses the choice when it leaves the packet
table. The worker of an LP has the choices of its packets. These theorems say, for the serial run alone, which packets have a choice at each moment. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
open DispatchProof.Start hiding State Packet packets
open Model

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {g : State} {m : MachineState Rows}

/-- The table has a choice for the packet, so the sprayer has one on record. -/
theorem noted_of {p : event.PayloadId} (some' : picked g.spray p.val ≠ none) : SwitchArm.Noted g p.val := by
  refine ⟨p, rfl, fun no => some' ?_⟩
  unfold Completion.drawnFor at no
  cases h : g.spray with
  | none => rfl
  | some sp =>
    rw [h] at no
    change Completion.choiceAt sp _ = none at no
    unfold Completion.choiceAt at no
    split at no
    · cases no
    · next none' => exact none'

section
variable (E : Shipped r t SWIFT) (sync : Synced r.image r.shape g m)
include E sync

/-- The kind of a stored packet, as the model has it. -/
theorem Shipped.kind_of {p : Nat} {x : StoreSpec.Entry image.PacketDescriptor} (here : packets g p = some x) :
    r.values.identity p = some (SwitchArm.factsOf x.descriptor) ∧ (r.image.packetIdentity p).kind = HostArm.kindOf x.descriptor.kind := by
  have known := (during_of sync).identified (p := p) (t := SwitchArm.factsOf x.descriptor) (show (packets g p).map _ = _ by rw [here]; rfl)
  exact ⟨known, by rw [E.shared.listed.packet known]; rfl⟩

omit E in
/-- **A stored packet whose path the run has chosen has its choice in the table.** The choice of a packet goes to the list of a Full run only when the packet is gone. -/
theorem decided_of (on : r.SPRAY = true) {p : Nat} {x : StoreSpec.Entry image.PacketDescriptor} (here : packets g p = some x)
    (chosen : SwitchArm.chosenPath r.SPRAY g p ≠ none) : Decided g.image g.spray p x.descriptor := by
  intro need
  have still := still_of sync
  obtain rfl := SwitchArm.stored_id sync.valid.2.2.1.store here
  obtain ⟨data, plan, f, is, at', routed⟩ := Start.sprays_iff.mp need
  obtain ⟨runtime, has⟩ : ∃ rt, g.spray = some rt := by
    have := still.sprays
    rw [← still.image, is] at this
    exact Option.isSome_iff_exists.mp this
  have value : Completion.choiceAt runtime x.descriptor.id ≠ none := fun no => by
    have run : HostArm.decodes true g x.descriptor = ok none := by rw [decodes_choice still.choosing is has data at' routed, no]
    refine chosen ?_
    unfold SwitchArm.chosenPath
    simp only [on, here, Option.bind_some, run, Result.match.ok, need, Bool.and_self, ite_true]
  intro none'
  rw [has] at none'
  have none' : StoreProof.storeMap Completion.choiceOf runtime.packets x.descriptor.id.val = none := none'
  unfold Completion.choiceAt at value
  rw [none'] at value
  have gone := ((during_of sync).spent x.descriptor.id.val ⟨x.descriptor.id, rfl, runtime, has, value⟩).2
  have gone : (packets g x.descriptor.id.val).map _ = none := gone
  rw [here] at gone; cases gone

/-- **A packet that waits at an LP has the path choice that it needs.** -/
theorem Shipped.lined (on : r.SPRAY = true) {n : Node} (member : n ∈ g.image.nodes.val) {q : Nat} (waits : q ∈ lines g n) {x : StoreSpec.Entry image.PacketDescriptor}
    (here : packets g q = some x) : Decided g.image g.spray q x.descriptor := by
  have declared := E.declared sync member
  rw [(rowed sync declared).1] at waits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, keeps, chose⟩ := (during_of sync).here
  obtain ⟨z, inside, some'⟩ := chose _ declared q waits
  obtain ⟨w, is⟩ := Option.ne_none_iff_exists'.mp some'
  have now := keeps z inside q w is (show (packets g q).map _ ≠ none by rw [here]; simp)
  exact decided_of sync on here (by rw [show SwitchArm.chosenPath r.SPRAY g q = some w from now]; simp)

/-- **So has a packet that arrives at an LP.** -/
theorem Shipped.comes (on : r.SPRAY = true) {e : Event} (pending : e ∈ m.pending) (kind' : e.kind = .remoteArrival) {x : StoreSpec.Entry image.PacketDescriptor}
    (here : packets g e.payload = some x) : Decided g.image g.spray e.payload x.descriptor := fun need => by
  obtain ⟨data, _⟩ := Start.sprays_iff.mp need
  rw [HostArm.forward_kind] at data
  refine decided_of sync on here ((during_of sync).arrived e pending kind' ?_) need
  rw [(E.kind_of sync here).2, of_decide_eq_true data]; rfl

/-- **A packet with a path choice goes over links in the service lane.** -/
theorem Shipped.steered {p : event.PayloadId} (some' : picked g.spray p.val ≠ none) : (r.image.packetIdentity p.val).kind.deliveryLane = some .service := by
  obtain ⟨u, known, travels⟩ := (during_of sync).steered p.val (noted_of some')
  rw [E.shared.listed.packet known]; exact travels

/-- So a pause frame, a credit return or a stage notice has none. -/
theorem Shipped.plainly {p : event.PayloadId} {x : StoreSpec.Entry image.PacketDescriptor} (here : packets g p.val = some x) (other : control x.descriptor.kind = true) :
    picked g.spray p.val = none := by
  by_contra some'
  have lane := E.steered sync some'
  rw [(E.kind_of sync here).2] at lane
  cases h : x.descriptor.kind <;> rw [h] at lane other <;> first | (cases other; done) | simp [HostArm.kindOf, PacketKind.deliveryLane] at lane

/-- The table of flows has each flow at the place of its number. -/
theorem Shipped.densely : Dense g.image := fun i f at' => by
  rw [(still_of sync).image, deref_val] at at'; exact E.dense i f at'

/-- No host has a receiver of go-back-N. -/
theorem Shipped.deaf (on : r.SPRAY = true) (n : Node) : ∀ s, (HostArm.states g.hosts)[n.state_slot.val]? = some s → (HostArm.receiversOf s).roce = [] :=
  fun _ at' => (E.shared.remoteArrival.selecting on).unheard (still_of sync) at'

/-- **Data starts at the source of its flow.** -/
theorem Shipped.sources {n : Node} (host : n.kind = .Host) {e : Event} (pending : e ∈ m.pending) (kind' : e.kind = .packetArrival) {x : StoreSpec.Entry image.PacketDescriptor}
    (here : packets g e.payload = some x) (owner : n.id.val = e.target) : LocalProof.Starts n g.image x.descriptor := by
  intro _
  obtain ⟨data, head⟩ := ((during_of sync).begins e pending).source kind'
  obtain ⟨known, is⟩ := E.kind_of sync here
  rw [is] at data
  obtain ⟨w, mem, flow⟩ : ∃ w ∈ r.net.flows.deref.val, w.id = x.descriptor.flow := by
    by_contra off
    have none' : r.net.flows.deref.val.find? (·.id.val == (r.image.packetIdentity e.payload).flow) = none := by
      refine List.find?_eq_none.mpr fun w mem eq => off ⟨w, mem, UScalar.eq_of_val_eq ?_⟩
      rw [E.shared.listed.packet known] at eq
      simpa [SwitchArm.factsOf] using eq
    rw [E.shared.mapped.course] at head
    unfold Wiring.courseOf at head
    rw [none', E.shared.listed.packet known] at head
    simp [SwitchArm.factsOf, data] at head
  have source := (E.shared.mapped.head E.shared.listed known data mem flow).symm.trans head
  have source : w.source = n.id := UScalar.eq_of_val_eq ((Option.some.inj source).trans owner.symm)
  obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
  have id := E.dense i w (by rwa [deref_val] at at')
  have low := (List.getElem?_eq_some_iff.mp at').1
  have index : (UScalar.cast .Usize x.descriptor.flow : Usize).val = i := by
    rw [UScalar.cast_val_eq, ← flow, id]
    refine Nat.mod_eq_of_lt ?_
    have := (Slice.len r.net.flows.deref).hBounds
    have : (Slice.len r.net.flows.deref).val = r.net.flows.deref.val.length := Slice.len_val _
    omega
  have fit : fits x.descriptor.flow = true := decide_eq_true (index.trans (show x.descriptor.flow.val = i from flow ▸ id).symm)
  unfold owns
  rw [index, (still_of sync).image, at']
  simp [hosts, host, source, fit]

/-- **A run with spraying handles nothing of go-back-N.** Such a packet belongs to a pair of go-back-N, and the image has none. -/
theorem Shipped.unreturned (on : r.SPRAY = true) {HPCC : Bool} {n : Node} {a : Raw} {blank children : alloc.vec.Vec event.Event} {y : State} {x : StoreSpec.Entry image.PacketDescriptor}
    (owner : n.id = a.target) (here : packets g a.payload.val = some x) (run : scalar.host.TransitionState.host_remote_arrival HPCC r.SPRAY g n a blank = ok (.Ok (), y, children)) : returned x.descriptor.kind = false := by
  by_contra some'
  obtain ⟨header, nack, spoken⟩ : ∃ header nack, HostArm.Says x.descriptor.kind header nack := by
    cases h : x.descriptor.kind <;> rw [h] at some' <;> first
      | exact absurd rfl some'
      | exact ⟨_, false, rfl⟩
      | exact ⟨_, true, rfl⟩
  have real := sync.valid.2.2.1
  have still := still_of sync
  have cumulative : Edges.Cumulative r.net x.descriptor.flow := by
    refine Edges.cumulative_feedback E.shared.remoteArrival.separate (SwitchArm.factsOf x.descriptor) (((during_of sync).fits a.payload.val _
      (by change (packets g a.payload.val).map _ = _; rw [here]; rfl)).imp And.right (E.shared.remoteArrival.sized _).1) ?_ header.acknowledgment.val ?_ <;>
    · unfold HostArm.Says at spoken
      cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at spoken <;> simp [SwitchArm.factsOf, SwitchArm.edgeOf, HostArm.kindOf, spoken]
  obtain ⟨x', _, _, _, _, _, _, _, _, _, _, _, stored, _, R, _, _⟩ := HostArm.roce_heard real owner here spoken (fun s host => HostArm.unrecorded_bare
    (cumulative.unrecorded still (by unfold HostArm.others; rw [List.getElem?_mapIdx, host]; rfl))) (HostArm.roce_routed real.store here spoken run)
  obtain rfl : x' = x := Option.some.inj (stored.symm.trans here)
  have flows := R.owns still
  obtain ⟨_, _, _, _, _, _, _, _, _, _, kind, _⟩ := R.step
  exact (E.shared.remoteArrival.selecting on).recorded still R.host (List.mem_of_getElem? R.generator) kind (flows ▸ cumulative)

end

section
variable {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows} {n : Node}
  (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target)
include E T member owner

/-- **A packet that goes to another LP and is not transmitted has no path choice.** Only the start of a transmission sends a packet of the service lane. -/
theorem Shipped.unrouted : ∀ c ∈ s.sent, serves s.called n c.payload.val = 0 → picked s.called.spray c.payload.val = none := by
  intro c mem idle
  by_contra some'
  have lane := E.steered T.after some'
  have starts := E.started T
  have inside : project r.c.marks c ∈ f.result.children := T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem (List.mem_filter.mp mem).1
  have remote : (project r.c.marks c).kind = .remoteArrival := by
    have away := (List.mem_filter.mp mem).2
    have away : (project r.c.marks c).target ≠ f.node.id := fun eq => (of_decide_eq_true away) (UScalar.eq_of_val_eq (eq.trans T.called.returned.target))
    obtain ⟨channel, declared, carries, _⟩ := T.effects.channels _ inside away
    obtain ⟨_, _, _, _, is⟩ := E.directed channel declared
    exact carries.2.2.1.symm.trans is
  have carried : c.payload.val ∈ carried r.image .remoteArrival f.result.children :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, by simp only [decide_eq_true_eq]; exact ⟨remote, lane⟩⟩, rfl⟩
  by_cases ready : s.parent.kind = .TxReady
  · obtain ⟨_, now, _, sends⟩ := starts.ready ready
    rw [sends, ← now] at carried
    rw [(E.served T member owner c.payload.val).2, ite_eq_left carried] at idle
    cases idle
  · rw [starts.quiet ready] at carried; cases carried

end

end RoundProof
