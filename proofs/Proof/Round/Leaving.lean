import Proof.Round.Passing
import Proof.Dispatch.SwiftImage
import Proof.Local.SwiftCall

/-! # The packet that leaves a host has no other copy

A host is the first LP of the packets that it sends, and the other copies of a waiting packet are at LPs before it. So nobody transmits a packet that leaves
a host. In a run with Swift this packet gets its departure time, and no other worker may have a copy of it then. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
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

/-- The packet of the first event that a call schedules (`LocalProof.Leaves`, for a list). -/
def Leaving (sent : List Raw) (q : Nat) : Prop := ∃ e, sent.head? = some e ∧ q = e.payload.val

/-- **A host is the first LP of the packets that it sends.** `HostArm.Relayed.first` gives it for a run without spraying. -/
def First (r : Setting HeapT M A Y) : Prop :=
  ∀ {p t : Nat} {m : NodeDescriptor}, m ∈ r.image.nodes → m.kind = .host → Next r.course p m.id t → (r.course p).head? = some m.id

/-- A run with Swift has no sprayer. -/
theorem first_of {m : Machine r} (o : SwiftOpen m t) : First r := fun declared host next => by
  rw [o.mapped.course] at next ⊢; exact o.relayed.first o.unsprayed declared host next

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
variable (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target)
include E T member owner

/-- **The packet that leaves a host** waited there, it is in service after the call, and the host is the first LP of its course. -/
theorem Shipped.leaving (first : First r) (host : n.kind = .Host) (due : s.parent.kind = .TxReady) {e : Raw} (head : s.children.head? = some e) :
    e.payload.val ∈ (before.localState (descriptor n)).serviceQueue ∧ (r.course e.payload.val).head? = some (descriptor n).id := by
  have is := E.node T member owner
  have declared := E.declared T.sync member
  -- The body of the call.
  have branch := T.called.branch
  rw [T.called.parent, show (project r.c.marks s.parent).kind = .txReady from congrArg kind due, is, show (descriptor n).kind = .host from congrArg EventProof.role host] at branch
  have which : b.handler = .HostTxReady := by cases h : b.handler <;> rw [h] at branch <;> simp [handler] at branch ⊢
  have call := T.called.returned.called.1
  have body : ranBodies SWIFT r .HostTxReady = Serves r.image (if SWIFT then HostArm.writing HostArm.stamped r.port else r.port) := by cases SWIFT <;> rfl
  rw [Dispatched, which, body] at call
  obtain ⟨p, q, marks, _, _, _, _, _, _, input, _, _, _, call⟩ := call
  have none' : ∀ {k : NodeKind} (_ : k = .host) (x : Private (SwitchArm.Role HostArm.Kept k)) (i : Nat) (a : Raw) (seq : U64),
      (if SWIFT then HostArm.writing HostArm.stamped r.port else r.port).ahead k x.rest x.waiting i a seq = none := by
    rintro _ rfl; intros; cases SWIFT <;> rfl
  have none' := none' (show f.node.kind = .host by rw [is]; exact congrArg EventProof.role host) p
  have rows : s.children.map (project r.c.marks) = f.result.children := T.output ▸ T.called.output.1
  have waits : (before.localState f.node).serviceQueue = q := by rw [← T.called.input, input]
  split at call
  · obtain ⟨_, result⟩ := call
    have : f.result.children = [] := by rw [result]; rfl
    rw [this] at rows
    rw [List.map_eq_nil_iff.mp rows] at head
    cases head
  · next i pick =>
    obtain ⟨w, d, arr, next, leaves, _, _, result⟩ := call
    rw [none'] at leaves result
    have children : f.result.children = (servicePair w d arr next).map Recorded.wire := by rw [result]; rfl
    have busy : f.result.nextState.committedService = [w.payload.val] := by rw [result]; rfl
    rw [children] at rows
    have named : e.payload.val = w.payload.val := by
      have := congrArg List.head? rows
      rw [List.head?_map, head] at this
      exact congrArg Event.payload (Option.some.inj this)
    rw [named]
    refine ⟨by rw [← is, waits]; exact List.mem_of_getElem? leaves.at', ?_⟩
    -- After the call the packet is on its way to the next LP, and this host transmits it.
    have course := T.after.valid.2.2.2.2.2.1
    rw [committed T.called] at course
    have sent : (w.arrival arr next).wire ∈ (materializeScalarResult r.image f.node f.parent f.result before).pending :=
      (mem_insertEvents_iff ..).mpr (.inl (by rw [children]; exact .tail _ (.head _)))
    have here : w.payload.val ∈ ((materializeScalarResult r.image f.node f.parent f.result before).localState f.node).wireCopies := by
      have eq : (materializeScalarResult r.image f.node f.parent f.result before).localState f.node = f.result.nextState := by simp [materializeScalarResult]
      rw [eq]
      exact List.mem_append_right _ (by rw [busy]; exact List.mem_singleton_self _)
    obtain ⟨_, after⟩ := next_of_after ((course.flying _ sent (.inl rfl)).2 f.node T.called.member here)
    rw [is] at after
    exact first declared (congrArg EventProof.role host) after

/-- **Nobody transmits a packet that leaves a host in this call**, before the call. So no other worker has a copy of it. -/
theorem Shipped.alone (first : First r) (host : n.kind = .Host) (due : s.parent.kind = .TxReady) (settled : Settled (Left r) s.before s.pending)
    {q : Nat} (leaves : Leaving s.children q) : q ∈ lines s.before n ∧ ∀ k ∈ s.before.image.nodes.val, serves s.before k q = 0 := by
  obtain ⟨e, head, rfl⟩ := leaves
  obtain ⟨waits, start⟩ := E.leaving T member owner first host due head
  have declared := E.declared T.sync member
  have line : e.payload.val ∈ lines s.before n := (rowed T.sync declared).1 ▸ waits
  refine ⟨line, fun k mem => ?_⟩
  by_cases same : k = n
  · subst same; exact settled.rests k mem _ line
  have other := E.declared T.sync mem
  by_contra busy
  have copy : e.payload.val ∈ (before.localState (descriptor k)).committedService := by
    by_contra no
    exact busy (by rw [(rowed T.sync other).2, ite_eq_right no])
  have away : descriptor k ≠ descriptor n := fun eq => same (descriptor_injective eq)
  have less := (T.sync.valid.2.2.2.2.2.1.queued _ declared _ waits).1 _ other away (List.mem_append_right _ copy)
  obtain ⟨_, _, less⟩ := less
  cases h : r.course e.payload.val with
  | nil => rw [h] at start; cases start
  | cons x rest =>
    rw [h, List.head?_cons] at start
    rw [h, Option.some.inj start, List.idxOf_cons_self] at less
    exact Nat.not_lt_zero _ less

/-- **A packet that leaves a host without Swift is not one of Swift.** `SwiftEnds` says that both ends of a flow of Swift have a state of Swift. -/
theorem Shipped.plain (first : First r) (ended : HostArm.SwiftEnds r.net) (host : n.kind = .Host) (due : s.parent.kind = .TxReady) (without : Without n s.before)
    {q : Nat} (leaves : Leaving s.children q) {e : StoreSpec.Entry image.PacketDescriptor} (stored : SwitchArm.packets s.before q = some e) :
    dated e.descriptor.kind = false := by
  obtain ⟨c, head, rfl⟩ := leaves
  obtain ⟨_, start⟩ := E.leaving T member owner first host due head
  by_contra swift
  have swift : dated e.descriptor.kind = true := by simpa using swift
  have during := during_of T.sync
  have still := still_of T.sync
  have now : r.facts.identity s.before c.payload.val = some (SwitchArm.factsOf e.descriptor) := by change (SwitchArm.packets s.before _).map _ = _; rw [stored]; rfl
  have known : r.values.identity c.payload.val = some (SwitchArm.factsOf e.descriptor) :=
    identified_iff.mpr ⟨during.known _ _ now, (during.fits _ _ now).imp And.left _root_.id⟩
  -- Its flow has a state of Swift at both ends.
  have swifted : Edges.Swifted r.net e.descriptor.flow := by
    rcases during.fits _ _ now with ⟨_, ⟨q, mem, same⟩, _⟩ | fits
    · exact .inr ⟨q, mem, congrArg SwitchArm.Facts.flow same, (congrArg SwitchArm.Facts.dated same).trans swift⟩
    · exact ((E.shared.remoteArrival.sized _).1 fits).2.1 swift
  obtain ⟨f, mem, flow, source, target⟩ := ended _ swifted
  -- The host is one of the two.
  have is := E.shared.listed.packet known
  have origin := Wiring.origin E.shared.mapped.tabled E.shared.mapped.decoded (p := c.payload.val) (f := f) (by rwa [deref_val])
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
    have none' := (without h here).2 g mem
    have same := congrArg Prod.snd same
    unfold HostArm.fixedOf at same
    cases is : g.kind <;> simp only [is, kind, reduceCtorEq] at same
    exact none' _ is
  · obtain ⟨d, inside, id, _, s₀, first, some'⟩ := target
    obtain rfl := named inside ((congrArg UScalar.val id).trans own.symm)
    obtain ⟨h, here, _, replies⟩ := now_at still first
    have none' := (without h here).1
    have same := congrArg Prod.snd replies
    unfold HostArm.Receivers.fixed at same
    rw [show (HostArm.receiversOf h).swift = [] by simp [HostArm.receiversOf, none']] at same
    exact some' (List.map_eq_nil_iff.mp same)

end

end RoundProof
