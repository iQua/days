import Proof.Round.Passing
import Proof.Dispatch.SwiftImage
import Proof.Dispatch.Original
import Proof.Local.SwiftCall

/-! # The packet that leaves a host has no other copy

A host is the first LP of the packets that it sends, and the other copies of a waiting packet are at LPs before it. So nobody transmits a packet that leaves
a host. Swift packets and NSCC acknowledgments get their departure time here, when no other worker can hold a copy. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets dated)
open DispatchProof.Start hiding State
open Model

/-- An LP that is not the last one of a course has a next LP. -/
theorem next_of_after {course : Course} {p a b : Nat} (after : After course p a b) : ∃ t, Next course p a t := by
  obtain ⟨mem, mem', less⟩ := after
  have inside := List.idxOf_lt_length_of_mem mem
  have inside' := List.idxOf_lt_length_of_mem mem'
  refine ⟨(course p)[(course p).idxOf a + 1]'(by omega), (course p).take ((course p).idxOf a), (course p).drop ((course p).idxOf a + 1 + 1), ?_⟩
  conv_lhs => rw [← List.take_append_drop ((course p).idxOf a) (course p), List.drop_eq_getElem_cons inside, List.getElem_idxOf inside,
    List.drop_eq_getElem_cons (show (course p).idxOf a + 1 < _ by omega)]

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows} {n : Node}

/-- The state of a host of the image, in a state of the run. -/
theorem now_at {net : image.SimulationImage} {x : State} (still : HostArm.Still net x) {slot : Nat} {h₀ : image.HostState}
    (at' : net.host_states.val[slot]? = some h₀) : ∃ h, (HostArm.states x.hosts)[slot]? = some h ∧
      h₀.generators.val.map HostArm.fixedOf = h.generators.val.map HostArm.fixedOf ∧ (HostArm.receiversOf h₀).fixed = (HostArm.receiversOf h).fixed := by
  have gens := congrArg (·[slot]?) still.fixed
  have replies := congrArg (·[slot]?) still.replies
  simp only [HostArm.senders, HostArm.others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at gens replies
  cases here : (HostArm.states x.hosts)[slot]? with
  | none => rw [here] at gens; cases gens
  | some h =>
  rw [here] at gens replies
  exact ⟨h, rfl, (Option.some.inj gens).symm, (Option.some.inj replies).symm⟩

section
/-- The target of every Falcon flow has a receiver. The witness may come
from a sender or from an initial packet, including a saved reply. -/
def FalconTargets (net : image.SimulationImage) : Prop :=
  ∀ flow, ((∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val,
      g.flow = flow ∧ (HostArm.fixedOf g).2.isFalcon = true) ∨
    ∃ q ∈ net.initial_packets.val, q.flow = flow ∧ SwitchArm.falconPacket q.kind = true) →
  ∃ f ∈ net.flows.val, f.id = flow ∧ ∃ d ∈ net.nodes.val, d.id = f.target ∧
    ∃ s, net.host_states.val[d.state_slot.val]? = some s ∧ (HostArm.receiversOf s).falcon ≠ []

variable (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target)
include E T member owner

/-- **The host is the first LP of the course of a packet that leaves it.** The packet waited there, or the host has built it in this call. -/
theorem Shipped.leaving (first : First r) (host : n.kind = .Host) (due : s.parent.kind = .TxReady) {q : Nat} (leaves : serves s.called n q ≠ 0) :
    (r.course q).head? = some (descriptor n).id := by
  have is := E.node T member owner
  have start := E.started T
  have free := (start.ready due).1.1 (by rw [is]; exact congrArg EventProof.role host)
  obtain ⟨now, _, sends⟩ := start.one due free
  have here : q ∈ f.result.nextState.committedService := by
    by_contra no
    exact leaves (by rw [(E.served T member owner q).2, ite_eq_right no])
  obtain ⟨c, mem, rfl⟩ := List.mem_map.mp (sends ▸ now ▸ here)
  obtain ⟨mem, kind'⟩ := List.mem_filter.mp mem
  -- After the call the packet is on its way to the next LP, and this host transmits it.
  have course := T.after.valid.2.2.2.2.2.1
  rw [committed T.called] at course
  have sent : c ∈ (materializeScalarResult r.image f.node f.parent f.result before).pending := (mem_insertEvents_iff ..).mpr (.inl mem)
  have copy : c.payload ∈ ((materializeScalarResult r.image f.node f.parent f.result before).localState f.node).wireCopies := by
    have eq : (materializeScalarResult r.image f.node f.parent f.result before).localState f.node = f.result.nextState := by simp [materializeScalarResult]
    rw [eq]
    exact List.mem_append_right _ here
  obtain ⟨_, after⟩ := next_of_after ((course.flying _ sent (.inl (of_decide_eq_true kind').1)).2 f.node T.called.member copy)
  rw [is] at after
  exact first (E.declared T.sync member) (congrArg EventProof.role host) after

/-- **Nobody transmits a packet that waits at a host and leaves it in this call**, before the call. So no other worker has a copy of it. -/
theorem Shipped.alone (first : First r) (host : n.kind = .Host) (due : s.parent.kind = .TxReady) (settled : Settled (Left r) s.before s.pending)
    {q : Nat} (line : q ∈ lines s.before n) (leaves : serves s.called n q ≠ 0) : ∀ k ∈ s.before.image.nodes.val, serves s.before k q = 0 := by
  have start := E.leaving T member owner first host due leaves
  have declared := E.declared T.sync member
  have waits := (rowed T.sync declared).1 ▸ line
  intro k mem
  by_cases same : k = n
  · subst same; exact settled.rests k mem _ line
  have other := E.declared T.sync mem
  by_contra busy
  have copy : q ∈ (before.localState (descriptor k)).committedService := by
    by_contra no
    exact busy (by rw [(rowed T.sync other).2, ite_eq_right no])
  have away : descriptor k ≠ descriptor n := fun eq => same (descriptor_injective eq)
  have less := (T.sync.valid.2.2.2.2.2.1.queued _ declared _ waits).1 _ other away (List.mem_append_right _ copy)
  obtain ⟨_, _, less⟩ := less
  cases h : r.course q with
  | nil => rw [h] at start; cases start
  | cons x rest =>
    rw [h, List.head?_cons] at start
    rw [h, Option.some.inj start, List.idxOf_cons_self] at less
    exact Nat.not_lt_zero _ less

/-- **An NSCC acknowledgment leaves a host with a selective table.** The ordinary
    packet identity makes this a return path. Its additional bit identifies
    the table, even when the image also has other kinds of receivers. -/
theorem Shipped.selective (host : n.kind = .Host) (due : s.parent.kind = .TxReady)
    {q : Nat} (leaves : serves s.called n q ≠ 0) {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : SwitchArm.packets s.called q = some e) (ack : HostArm.nsccAck true e.descriptor.kind = true) :
    selects r.net n = true := by
  have start := E.leaving T member owner E.shared.first host due leaves
  have during := during_of T.after
  have kind : (SwitchArm.factsOf e.descriptor).kind = .feedback := by
    change HostArm.kindOf e.descriptor.kind = _
    cases eq : e.descriptor.kind <;> rw [eq] at ack <;> first | rfl | cases ack
  have now : r.facts.identity s.called q = some (SwitchArm.factsOf e.descriptor) :=
    SwitchArm.identity_whole stored (by change (SwitchArm.factsOf e.descriptor).kind ≠ _; rw [kind]; decide)
  have known : r.values.identity q = some (SwitchArm.factsOf e.descriptor) :=
    during.known _ _ now
  obtain ⟨fd, mem, flow, d, inside, target, enabled⟩ := E.acknowledgments e.descriptor.flow (by
    rcases during.fits _ _ now with ⟨_, ⟨p, mem, same⟩, _⟩ | fresh
    · have whole := SwitchArm.original_eq_of_not_data (by rw [same, kind]; decide :
          ((SwitchArm.factsOf p).original r.net).kind ≠ .data)
      rw [whole] at same
      exact .inr ⟨p, mem, congrArg SwitchArm.Facts.flow same, (congrArg SwitchArm.Facts.nscc same).trans ack⟩
    · have reply := ((E.shared.remoteArrival.sized _).1 fresh).2.2
      simp only [kind] at reply
      exact .inl (reply.2.2.2 ack))
  have is := E.shared.listed.packet known
  have back : (r.image.packetIdentity q).kind = .feedback := by rw [is]; exact kind
  have expected := Wiring.origin E.shared.mapped.tabled E.shared.mapped.decoded (p := q) (f := fd)
    (by rwa [deref_val]) (by rw [is, flow]; rfl) (by rw [back]; rfl)
  rw [← E.shared.mapped.course, start, ite_eq_right (by rw [back]; decide)] at expected
  have own := (Option.some.inj expected).trans (congrArg UScalar.val target.symm)
  have eq := List.inj_on_of_nodup_map E.machine.ids (E.declared T.sync member) (E.shared.declared d inside) own
  exact descriptor_injective eq ▸ enabled

/-- **A packet that leaves a host without Swift is not one of Swift.** `SwiftEnds` says that both ends of a flow of Swift have a state of Swift. -/
theorem Shipped.no_swift (first : First r) (ended : HostArm.SwiftEnds r.net) (host : n.kind = .Host) (due : s.parent.kind = .TxReady) (without : Without n s.before)
    {q : event.PayloadId} (leaves : serves s.called n q.val ≠ 0) {e : StoreSpec.Entry image.PacketDescriptor} (stored : SwitchArm.packets s.called q.val = some e) :
    dated e.descriptor.kind = false := by
  have start := E.leaving T member owner first host due leaves
  by_contra swift
  have swift : dated e.descriptor.kind = true := by simpa using swift
  have during := during_of T.after
  have still := still_of T.sync
  have now : r.facts.identity s.called q.val = some (SwitchArm.factsOf e.descriptor) := by 
    change (SwitchArm.packets s.called _).map _ = _
    rw [stored, Option.map_some, SwitchArm.Facts.intact]
    change HostArm.kindOf e.descriptor.kind ≠ _
    cases kind : e.descriptor.kind <;> rw [kind] at swift <;> first | (cases swift; done) | nofun
  have known : r.values.identity q.val = some (SwitchArm.factsOf e.descriptor) :=
    during.known _ _ now
  -- Its flow has a state of Swift at both ends.
  have swifted : Edges.Swifted r.net e.descriptor.flow := by
    rcases during.fits _ _ now with ⟨_, ⟨q, mem, same⟩, _⟩ | fits
    · have flow := congrArg SwitchArm.Facts.flow same
      have date := congrArg SwitchArm.Facts.dated same
      rw [SwitchArm.Facts.original_flow] at flow
      rw [SwitchArm.Facts.original_dated] at date
      exact .inr ⟨q, mem, flow, date.trans swift⟩
    · exact ((E.shared.remoteArrival.sized _).1 fits).2.1 swift
  obtain ⟨f, mem, flow, source, target⟩ := ended _ swifted
  -- The host is one of the two.
  have is := E.shared.listed.packet known
  have origin := Wiring.origin E.shared.mapped.tabled E.shared.mapped.decoded (p := q.val) (f := f) (by rwa [deref_val])
    (by rw [is, flow]; rfl) (by rw [is]; change (HostArm.kindOf e.descriptor.kind).deliveryLane = _; cases kind : e.descriptor.kind <;> simp [kind, dated] at swift <;> rfl)
  rw [← E.shared.mapped.course, start] at origin
  have own := Option.some.inj origin
  -- The state of this host in the image, and in this state of the run.
  have declared := E.declared T.sync member
  have named : ∀ {d : Node}, d ∈ r.net.nodes.val → d.id.val = n.id.val → d = n := fun inside same => descriptor_injective
    (List.inj_on_of_nodup_map E.machine.ids (E.declared T.sync (by rwa [still.image])) declared same)
  split at own
  · obtain ⟨d, inside, id, _, s₀, first, g₀, mem₀, q, kind⟩ := source
    obtain rfl := named inside ((congrArg UScalar.val id).trans own.symm)
    obtain ⟨h, here, gens, _⟩ := now_at still first
    obtain ⟨g, mem, same⟩ := List.mem_map.mp (gens ▸ List.mem_map_of_mem (f := HostArm.fixedOf) mem₀)
    have none' := (without.1 h here).2 g mem
    have same := congrArg Prod.snd same
    unfold HostArm.fixedOf at same
    cases is : g.kind <;> simp only [is, kind, reduceCtorEq] at same
    exact none' _ is
  · obtain ⟨d, inside, id, _, s₀, first, some'⟩ := target
    obtain rfl := named inside ((congrArg UScalar.val id).trans own.symm)
    obtain ⟨h, here, _, replies⟩ := now_at still first
    have none' := (without.1 h here).1
    have same := congrArg (fun x => x.2.1) replies
    unfold HostArm.Receivers.fixed at same
    dsimp only at same
    rw [none'] at same
    exact some' (List.map_eq_nil_iff.mp same)

/-- Every departure that writes a Falcon reply header is at the receiver.
This includes a duplicate acknowledged after sender completion. -/
theorem Shipped.plain (first : First r) (ended : HostArm.SwiftEnds r.net) (targets : FalconTargets r.net)
    (host : n.kind = .Host) (due : s.parent.kind = .TxReady) (without : Without n s.before)
    {q : event.PayloadId} (leaves : serves s.called n q.val ≠ 0) {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : SwitchArm.packets s.called q.val = some e) : departureStamp e.descriptor.kind = false := by
  have no := E.no_swift T member owner first ended host due without leaves stored
  by_contra on
  obtain ⟨kind, ack⟩ : (SwitchArm.factsOf e.descriptor).kind = .feedback ∧
      (SwitchArm.factsOf e.descriptor).falcon = true := by
    change HostArm.kindOf e.descriptor.kind = _ ∧ SwitchArm.falconPacket e.descriptor.kind = _
    cases eq : e.descriptor.kind <;> rw [eq] at no on <;> first | exact ⟨rfl, rfl⟩ | (cases no; done) | exact (on rfl).elim
  have start := E.leaving T member owner first host due leaves
  have during := during_of T.after
  have now : r.facts.identity s.called q.val = some (SwitchArm.factsOf e.descriptor) :=
    SwitchArm.identity_whole stored (by change (SwitchArm.factsOf e.descriptor).kind ≠ _; rw [kind]; decide)
  have known : r.values.identity q.val = some (SwitchArm.factsOf e.descriptor) :=
    during.known _ _ now
  obtain ⟨fd, mem, flow, d, inside, target, s₀, here, active⟩ := targets e.descriptor.flow (by
    rcases during.fits _ _ now with ⟨_, ⟨p, mem, same⟩, _⟩ | fresh
    · have whole := SwitchArm.original_eq_of_not_data (by rw [same, kind]; decide :
          ((SwitchArm.factsOf p).original r.net).kind ≠ .data)
      rw [whole] at same
      exact .inr ⟨p, mem, congrArg SwitchArm.Facts.flow same, (congrArg SwitchArm.Facts.falcon same).trans ack⟩
    · have reply := ((E.shared.remoteArrival.sized _).1 fresh).2.2
      simp only [kind] at reply
      rcases reply.1 with ⟨s, ini, g, gen, key, _, tag⟩ | ⟨p, ini, key, _, tag⟩
      · exact .inl ⟨s, ini, g, gen, key, tag.trans ack⟩
      · exact .inr ⟨p, ini, key, tag.trans ack⟩)
  have is := E.shared.listed.packet known
  have back : (r.image.packetIdentity q.val).kind = .feedback := by rw [is]; exact kind
  have origin := Wiring.origin E.shared.mapped.tabled E.shared.mapped.decoded (p := q.val) (f := fd)
    (by rwa [deref_val]) (by rw [is, flow]; rfl) (by rw [back]; rfl)
  rw [← E.shared.mapped.course, start, ite_eq_right (by rw [back]; decide)] at origin
  have own := (Option.some.inj origin).trans (congrArg UScalar.val target.symm)
  obtain rfl := descriptor_injective (List.inj_on_of_nodup_map E.machine.ids
    (E.declared T.sync member) (E.shared.declared d inside) own)
  obtain ⟨h, present, _, replies⟩ := now_at (still_of T.sync) here
  have eq := congrArg (fun x => x.2.2) replies
  unfold HostArm.Receivers.fixed at eq
  dsimp only at eq
  rw [(without.2 h present).1] at eq
  exact active (List.map_eq_nil_iff.mp eq)

end

end RoundProof
