import Proof.Dispatch.PortServices
import Proof.Dispatch.Imported
import Proof.Dispatch.Once
import Proof.Dispatch.Placed
import Proof.Dispatch.Transmission

/-! # Where the packets of an imported image are

`Positions` lists what the validator checks of the initial positions: an LP
serves a packet exactly if a completion of it is pending there, a packet has
at most one pending completion and one pending arrival, and each position is on
the packet's course. With `unique_payloads` this gives the parts of the
invariant about packets for the machine at the start: `Sound`, `OnCourse` and
`Issued`. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm
open HostArm (kindOf)

/-- The event brings a packet to its target. -/
def Brings (e : Raw) : Prop := e.kind = .RemoteArrival ∨ e.kind = .PacketArrival

/-- **The initial positions of the packets**, as the validator checks them. -/
structure Positions (im : Image) (course : Course) : Prop where
  serving : ∀ e ∈ im.initial_events.val, e.kind = .TxComplete → ∀ d ∈ im.nodes.val, d.id.val = e.target.val →
    (e.payload.val, false) ∈ heldAt im d
  served : ∀ d ∈ im.nodes.val, ∀ p, (p, false) ∈ heldAt im d → ∃ e ∈ im.initial_events.val,
    e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p
  once : ∀ a ∈ im.initial_events.val, ∀ b ∈ im.initial_events.val,
    (a.kind = .TxComplete ∧ b.kind = .TxComplete) ∨ (Brings a ∧ Brings b) → a.payload.val = b.payload.val → a = b
  /-- A packet in transmission arrives after its sender. -/
  ahead : ∀ a ∈ im.initial_events.val, ∀ b ∈ im.initial_events.val, a.kind = .TxComplete → b.kind = .RemoteArrival →
    a.payload.val = b.payload.val → After course b.payload.val a.target.val b.target.val
  home : ∀ d ∈ im.nodes.val, ∀ x ∈ heldAt im d, d.id.val ∈ course x.1
  enters : ∀ e ∈ im.initial_events.val, Brings e → e.target.val ∈ course e.payload.val
  /-- Each packet is of the image, and its owner has made its id. -/
  known : ∀ p, (∃ d ∈ im.nodes.val, ∃ w, (p, w) ∈ heldAt im d) ∨
    (∃ e ∈ im.initial_events.val, Brings e ∧ e.payload.val = p) → ∃ q ∈ im.initial_packets.val, q.id.val = p
  made : ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val, d.id.val = q.id.val % im.nodes.val.length →
    q.id.val / im.nodes.val.length < nextId im d

/-! ## The parts that `validate/placement.rs` checks -/

section Placement

variable {im : Image} {T1 : Type} {siblings : core.ops.function.Fn T1 (Raw × Raw) Bool} {s1 : T1}

/-- **A completion is pending exactly for a served packet**, in both directions. -/
theorem completions_match
    (run : Services im)
    (owners : validate.ownership.unique_payloads im.nodes.deref im.host_states.deref im.switch_states.deref
      im.initial_events.deref = ok (.Ok ()))
    (slots : Slots.Exact .Switch im.nodes.val im.switch_states.val.length)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i)
    (declared : ∀ e ∈ im.initial_events.val, e.target.val < im.nodes.val.length) (one : OneQueue im) :
    (∀ e ∈ im.initial_events.val, e.kind = .TxComplete → ∀ d ∈ im.nodes.val, d.id.val = e.target.val →
      (e.payload.val, false) ∈ heldAt im d) ∧
    ∀ d ∈ im.nodes.val, ∀ p, (p, false) ∈ heldAt im d → ∃ e ∈ im.initial_events.val,
      e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p := by
  have both {d : image.NodeDescriptor} (own : d ∈ im.nodes.val) (p : Nat) :
      (p, false) ∈ heldAt im d ↔
        ∃ e ∈ im.initial_events.val, e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p := by
    cases mode : Routing.adaptive im with
    | false =>
      simpa only [slice_val, heldAt] using Placed.service_events ((Services.one mode).mp run)
        (by simpa only [slice_val] using dense) (by simpa only [slice_val] using declared)
        (by simpa only [slice_val] using (OneQueue.single mode).mp one) (d := d)
        (by simpa only [slice_val] using own) p
    | true =>
      simpa only [slice_val, heldAt] using Placed.switch_service_events ((Services.ports mode).mp run)
        owners (by simpa only [slice_val] using dense) (by simpa only [slice_val] using declared)
        (by simpa only [slice_val] using slots) (d := d) (by simpa only [slice_val] using own) p
  exact ⟨fun e mem kind d own id => (both own _).mpr ⟨e, mem, kind, id.symm, rfl⟩, fun d own p => (both own p).mp⟩

/-- **A packet has at most one pending completion and at most one pending arrival.** -/
theorem completes_once
    (run : validate.placement.positions siblings im.initial_events.deref s1 = ok (.Ok ())) :
    ∀ a ∈ im.initial_events.val, ∀ b ∈ im.initial_events.val,
      (a.kind = .TxComplete ∧ b.kind = .TxComplete) ∨ (Brings a ∧ Brings b) → a.payload.val = b.payload.val →
        a = b := by
  have single := Placed.positions run
  simp only [slice_val] at single
  intro a ma b mb peers same'
  rcases peers with ⟨ka, kb⟩ | ⟨ka | ka, kb | kb⟩
  · exact single.once _ (by simp) a ma b mb ka kb same'
  · exact single.once _ (by simp) a ma b mb ka kb same'
  · cases ka.symm.trans (single.input b mb a ma kb same'.symm)
  · cases kb.symm.trans (single.input a ma b mb ka same')
  · exact single.once _ (by simp) a ma b mb ka kb same'

/-- **A packet in transmission arrives after its sender on its course.** `route` is
    what the validator asks for two events of one packet: `one_transmission` on
    the links that the packet takes. -/
theorem arrives_ahead {course : Course}
    (run : validate.placement.positions siblings im.initial_events.deref s1 = ok (.Ok ()))
    (route : ∀ a ∈ im.initial_events.val, a.kind = .TxComplete → ∀ b, siblings.call s1 (a, b) = ok true →
      ∃ (path : Slice event.LinkId) (terminal : event.NodeId),
        validate.placement.one_transmission im.links.deref path terminal a b = ok true ∧
          course a.payload.val = (Route.lps im.links.deref path.val terminal).map (·.val))
    (distinct : ∀ p, (course p).Nodup) :
    ∀ a ∈ im.initial_events.val, ∀ b ∈ im.initial_events.val, a.kind = .TxComplete → b.kind = .RemoteArrival →
      a.payload.val = b.payload.val → After course b.payload.val a.target.val b.target.val := by
  have single := Placed.positions run
  simp only [slice_val] at single
  intro a ma b mb ka kb same'
  obtain ⟨path, terminal, sent, here⟩ := route a ma ka b (single.siblings a ma b mb ka kb same')
  exact same' ▸ (Placed.one_transmission sent).after here (distinct _)

end Placement

/-- The kinds that the validator lets carry the CE bit are those that the model allows. -/
theorem may_mark {k : image.PacketKind} {dctcp : Bool} (run : validate.placement.may_mark k dctcp = ok true) :
    (kindOf k).carriesMark = true := by
  cases k <;>
    simp_all [validate.placement.may_mark, image.PacketKind.travels_forward, image.PacketKind.is_data, kindOf, PacketKind.carriesMark]

variable {bits : SentBits} {im : Image} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
  {course : Course} {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind}

/-! ## The initial machine -/

/-- The state of an LP at the start is the decoded row of the image. -/
theorem Projects.opening (projects : Projects bits im c net) (owned : ExactStateOwnership net)
    (one : OneQueue im) {n : NodeDescriptor} (mem : n ∈ net.nodes) :
    ∃ d ∈ im.nodes.val, d.id.val = n.id ∧ stateAt? net n = some ((prepared net fallback).localState n) ∧
      (∀ p, p ∈ ((prepared net fallback).localState n).serviceQueue ↔ (p, true) ∈ heldAt im d) ∧
      (∀ p, p ∈ ((prepared net fallback).localState n).committedService ↔ (p, false) ∈ heldAt im d) ∧
      counters HostArm.payloads ((prepared net fallback).localState n) = nextId im d := by
  obtain ⟨s, here⟩ := declared_state owned mem
  have local' : (prepared net fallback).localState n = s := by simp [prepared, here]
  rw [local']
  obtain ⟨d, own, rfl, r, at', rfl⟩ := projects.state mem here
  refine ⟨d, own, rfl, here, fun p => ?_, fun p => ?_, ?_⟩
  · simp only [(row_at one at').mem_iff]; simp [decode]
  · simp only [(row_at one at').mem_iff]; simp [decode]
  · obtain ⟨id, kind, slot⟩ := d
    cases kind with
    | Host =>
      obtain ⟨h, found, rfl⟩ := indexed (f := HostArm.row bits c.indices c.ledger im) at'
      change im.host_states.val[slot.val]? = some h at found
      exact (show nextId im ⟨id, .Host, slot⟩ = h.next_payload_seq.val by simp [nextId, found]).symm
    | Switch =>
      obtain ⟨h, found, rfl⟩ := indexed (f := row bits c.bytes c.orders im) at'
      change im.switch_states.val[slot.val]? = some h at found
      exact (show nextId im ⟨id, .Switch, slot⟩ = h.next_origin_seq.val by simp [nextId, found]).symm

theorem Imports.pending (h : Imports bits im c net) {e : Event} (mem : e ∈ (prepared net fallback).pending) :
    ∃ a ∈ im.initial_events.val, e = project (bitOf im) a := by
  change e ∈ net.initialEvents at mem
  rw [h.events] at mem
  obtain ⟨a, own, rfl⟩ := List.mem_map.mp mem
  exact ⟨a, own, rfl⟩

theorem brings {a : Raw} : Arrives (project (bitOf im) a) ↔ Brings a := by
  cases kindA : a.kind <;> simp [Arrives, Brings, project, wire, kindA, EventProof.kind]

theorem completes {a : Raw} : (project (bitOf im) a).kind = .txComplete ↔ a.kind = .TxComplete := by
  cases kindA : a.kind <;> simp [project, wire, kindA, EventProof.kind]

/-- What a successful `unique_payloads` says about two LPs. -/
theorem apart (claims : ((Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val).map Prod.fst).Nodup)
    {a b : image.NodeDescriptor} (ma : a ∈ im.nodes.val) (mb : b ∈ im.nodes.val) {p : Nat} {v w : Bool}
    (ha : (p, v) ∈ heldAt im a) (hb : (p, w) ∈ heldAt im b) : a = b := by
  rw [Owners.allHeld, List.map_flatMap] at claims
  have disjoint := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp claims).2
  have pa : p ∈ (heldAt im a).map Prod.fst := List.mem_map.mpr ⟨_, ha, rfl⟩
  have pb : p ∈ (heldAt im b).map Prod.fst := List.mem_map.mpr ⟨_, hb, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mb
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact absurd pb (disjoint i j hi hj lt pa)
  · rfl
  · exact absurd pa (disjoint j i hj hi lt pb)

section Machine

variable (h : Imports bits im c net) (owned : ExactStateOwnership net) (one : OneQueue im)
  (positions : Positions im course)
  (claims : ((Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val).map Prod.fst).Nodup)
  (outside : ∀ e ∈ im.initial_events.val,
    Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e)

include outside in
/-- A packet that an event brings waits at no LP. -/
theorem not_waiting {e : Raw} (mem : e ∈ im.initial_events.val) (comes : Brings e) {d : image.NodeDescriptor}
    (own : d ∈ im.nodes.val) : (e.payload.val, true) ∉ heldAt im d := by
  intro waits
  have here : (e.payload.val, true) ∈ Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val :=
    List.mem_flatMap.mpr ⟨d, own, waits⟩
  rcases comes with remote | input
  · exact (outside e mem).flight remote here
  · exact (outside e mem).input (.inl input) _ here

include outside positions in
/-- An LP that holds a packet in flight is before the LP that the packet reaches. -/
theorem holder_before {e : Raw} (mem : e ∈ im.initial_events.val) (comes : Brings e) {d : image.NodeDescriptor}
    (own : d ∈ im.nodes.val) {w : Bool} (holds : (e.payload.val, w) ∈ heldAt im d) :
    After course e.payload.val d.id.val e.target.val := by
  cases w with
  | true => exact absurd holds (not_waiting outside mem comes own)
  | false =>
    rcases comes with remote | input
    · obtain ⟨a, ma, ka, ta, pa⟩ := positions.served d own _ holds
      rw [← ta]; exact positions.ahead a ma e mem ka remote pa
    · exact absurd (List.mem_flatMap.mpr ⟨d, own, holds⟩) ((outside e mem).input (.inl input) false)

include h owned one positions claims outside in
/-- **`Sound` holds at the start.** -/
theorem Imports.sound (canonical : InitialKeysCanonical net) (marks : InitialMarksValid net) :
    Sound net (prepared net fallback) := by
  refine ⟨?_, ?_, fun e mem => (canonical e mem).1, ?_, ?_, ?_⟩
  · intro n mem
    obtain ⟨_, _, _, here, _⟩ := h.toProjects.opening (fallback := fallback) owned one mem
    refine (marks.2.1 n.kind _ ?_).1
    unfold stateAt? at here
    rw [list_get] at here
    exact List.mem_of_getElem? here
  · intro n mem
    obtain ⟨_, _, _, here, _⟩ := h.toProjects.opening (fallback := fallback) owned one mem
    exact h.toProjects.once one claims mem here
  · intro e mem kind n declared target
    obtain ⟨a, own, rfl⟩ := h.pending mem
    obtain ⟨d, md, id, here, _, busy, _⟩ := h.toProjects.opening (fallback := fallback) owned one declared
    have served := (busy a.payload.val).mpr
      (positions.serving a own (completes.mp kind) d md (id.trans target))
    refine ⟨served, ?_⟩
    generalize (prepared net fallback).localState n = s at here served ⊢
    obtain ⟨d', _, rfl, r, at', rfl⟩ := h.toProjects.state declared here
    have iff := h.marks_iff (List.mem_of_getElem? at') (p := a.payload.val)
    change bitOf im a = List.contains _ a.payload.val
    rw [Bool.eq_iff_iff, List.contains_iff_mem, iff, bitOf, completes.mp kind]
    exact ⟨fun mark => ⟨List.mem_append_right _ served, mark⟩, And.right⟩
  · intro e me f mf peers target payload
    obtain ⟨a, ma, rfl⟩ := h.pending me
    obtain ⟨b, mb, rfl⟩ := h.pending mf
    rw [positions.once a ma b mb (peers.imp (And.imp completes.mp completes.mp) (And.imp brings.mp brings.mp)) payload]
  · intro e me comes n declared target
    obtain ⟨a, ma, rfl⟩ := h.pending me
    obtain ⟨d, md, id, _, queue, busy, _⟩ := h.toProjects.opening (fallback := fallback) owned one declared
    intro holds
    have before : After course a.payload.val d.id.val a.target.val := by
      rcases List.mem_append.mp holds with waits | serves
      · exact holder_before positions outside ma (brings.mp comes) md ((queue _).mp waits)
      · exact holder_before positions outside ma (brings.mp comes) md ((busy _).mp serves)
    have : d.id.val = a.target.val := id.trans target
    rw [this] at before
    exact absurd before.2.2 (lt_irrefl _)

include h owned one positions claims outside in
/-- **`OnCourse` holds at the start.** -/
theorem Imports.on_course (ids : UniqueNodeIds net) : OnCourse net course (prepared net fallback) := by
  have at' {n : NodeDescriptor} (mem : n ∈ net.nodes) := h.toProjects.opening (fallback := fallback) owned one mem
  have holder {n : NodeDescriptor} (mem : n ∈ net.nodes) {p : Nat}
      (holds : p ∈ ((prepared net fallback).localState n).wireCopies) :
      ∃ d ∈ im.nodes.val, d.id.val = n.id ∧ ∃ w, (p, w) ∈ heldAt im d := by
    obtain ⟨d, md, id, _, queue, busy, _⟩ := at' mem
    rcases List.mem_append.mp holds with waits | serves
    · exact ⟨d, md, id, true, (queue p).mp waits⟩
    · exact ⟨d, md, id, false, (busy p).mp serves⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n mem p holds
    obtain ⟨d, md, id, w, own⟩ := holder mem holds
    rw [← id]; exact positions.home d md _ own
  · intro n mem p waits
    obtain ⟨d, md, id, _, queue, _, _⟩ := at' mem
    have own := (queue p).mp waits
    refine ⟨fun m declared ne holds => ?_, fun b pending comes same => ?_⟩
    · obtain ⟨d', md', id', w, own'⟩ := holder declared holds
      have eq := apart claims md' md own' own
      subst eq
      exact absurd (List.inj_on_of_nodup_map ids declared mem (id'.symm.trans id)) ne
    · obtain ⟨a, ma, rfl⟩ := h.pending pending
      exact not_waiting outside ma (brings.mp comes) md (by rw [show a.payload.val = p from same]; exact own)
  · intro e me comes
    obtain ⟨a, ma, rfl⟩ := h.pending me
    refine ⟨positions.enters a ma (brings.mp comes), fun m declared holds => ?_⟩
    obtain ⟨d, md, id, w, own⟩ := holder declared holds
    rw [← id]; exact holder_before positions outside ma (brings.mp comes) md own
  · intro e me f mf ce cf payload
    obtain ⟨a, ma, rfl⟩ := h.pending me
    obtain ⟨b, mb, rfl⟩ := h.pending mf
    rw [positions.once a ma b mb (.inr ⟨brings.mp ce, brings.mp cf⟩) payload]

include h owned one positions in
/-- **`Issued` holds at the start**: every id was made by its LP. -/
theorem Imports.issued : Issued net (counters HostArm.payloads) (prepared net fallback) := by
  have at' {n : NodeDescriptor} (mem : n ∈ net.nodes) := h.toProjects.opening (fallback := fallback) owned one mem
  have size : net.nodes.length = im.nodes.val.length := by rw [← h.nodes, List.length_map]
  have below {p : Nat} (known : (∃ d ∈ im.nodes.val, ∃ w, (p, w) ∈ heldAt im d) ∨
      (∃ e ∈ im.initial_events.val, Brings e ∧ e.payload.val = p)) :
      Below net (counters HostArm.payloads) (prepared net fallback) p := by
    intro m declared owner
    obtain ⟨d, md, id, _, _, _, count⟩ := at' declared
    obtain ⟨q, mq, rfl⟩ := positions.known p known
    change q.id.val / net.nodes.length < counters HostArm.payloads ((prepared net fallback).localState m)
    rw [count, size]
    exact positions.made q mq d md (by rw [id, owner, size])
  constructor
  · intro n mem p holds
    obtain ⟨d, md, _, _, queue, busy, _⟩ := at' mem
    rcases List.mem_append.mp holds with waits | serves
    · exact below (.inl ⟨d, md, true, (queue p).mp waits⟩)
    · exact below (.inl ⟨d, md, false, (busy p).mp serves⟩)
  · intro b mem comes
    obtain ⟨a, ma, rfl⟩ := h.pending mem
    exact below (.inr ⟨a, ma, brings.mp comes, rfl⟩)

end Machine

end DispatchProof.Start
