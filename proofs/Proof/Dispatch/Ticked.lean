import Proof.Dispatch.Stamps
import Proof.Dispatch.Ways

/-! # The WFQ clocks at the start of a run

`Paced` says what the validator checks of a WFQ port, in terms of the packets of the
image, and `Imports.ticking` proves `Ticking` from it: each switch LP starts with a valid
clock that counts exactly the packets of the LP, and no clock is ahead of a pending event.

`Stamped` ([Stamps.lean](Stamps.lean)) is about the returns of `validate::wfq`. That
`validate_scheduler_state` makes these calls for each port is not extracted. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model SwitchArm

variable {im : Image} {via : Wiring.Choices} {bits : SentBits} {c : Caches}
  {net : SimulationImage (family (Role HostArm.Kept))}
  {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind}

/-- The packets of a switch queue: those that wait, the high FIFO first, then the one in service. -/
def portPackets (q : image.SwitchQueueState) : List event.PayloadId := Completion.waitingPackets q ++ q.in_service.toList

/-- **What the validator checks of the WFQ ports.** Each satisfies `Stamped`, where `flow` reads the
    flow of a packet of the image, and `overtaken` found no clock ahead of the first pending event.
    An image that trims has no WFQ port (`validate::trim::check`), so no packet waits in a high FIFO there. -/
structure Paced (im : Image) : Prop where
  stamped : ∃ flow : event.PayloadId → event.FlowId, (∀ d ∈ im.initial_packets.val, flow d.id = d.flow) ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w →
      Stamped w q.queue.contents q.in_service.toList flow
  first : ∃ first, validate.spray.earliest im.initial_events.deref = ok first ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w →
      validate.wfq.overtaken w first = ok none
  plain : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w → Completion.high q.pfc = []

theorem Paced.packets (paced : Paced im) {s} (ms : s ∈ im.switch_states.val) {q} (mq : q ∈ s.queues.val) {w}
    (is : q.scheduler = .WeightedFairQueue w) : portPackets q = q.queue.contents ++ q.in_service.toList := by
  rw [portPackets, Completion.waitingPackets, paced.plain s ms q mq w is, List.nil_append]

/-- No clock is ahead of a pending event. -/
theorem Paced.behind (paced : Paced im) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w →
    ∀ e ∈ im.initial_events.val, w.last_updated_ns.val ≤ e.key.time_ns.val := fun s ms q mq w is e mem => by
  obtain ⟨first, run, over⟩ := paced.first
  obtain ⟨z, rfl, le⟩ := earliest run e (by rwa [slice_val])
  have over := over s ms q mq w is
  unfold validate.wfq.overtaken at over
  simp only at over
  split at over
  · cases same over
  next low => exact (by simpa using low : w.last_updated_ns.val ≤ z.val).trans le

theorem Paced.valid (paced : Paced im) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w →
    WfqProof.Valid w := fun s ms q mq w is => by
  obtain ⟨_, _, stamped⟩ := paced.stamped
  exact (stamped s ms q mq w is).valid

/-- Each packet of the port has a finish tag. -/
theorem Paced.tagged (paced : Paced im) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w →
    ∀ p ∈ portPackets q, WfqProof.Bound Library.tag w.packet_finish_times p.val := fun s ms q mq w is _ mem => by
  obtain ⟨_, _, stamped⟩ := paced.stamped
  exact (stamped s ms q mq w is).bound (paced.packets ms mq is ▸ mem)

/-- The clock counts each packet of the port once, in the class of its flow. -/
theorem Paced.counted (paced : Paced im) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w →
    ∀ ds : List Packet, ds.map (·.id) = portPackets q → (∀ d ∈ ds, d ∈ im.initial_packets.val) →
      ∀ k < w.weights.val.length, (WfqProof.clock w).activePackets.getD k 0 = ds.countP fun d => WfqProof.classId w d = k :=
  fun s ms q mq w is _ ids known k inside => by
    obtain ⟨_, flows, stamped⟩ := paced.stamped
    exact (stamped s ms q mq w is).counted (ids.trans (paced.packets ms mq is)) (fun d mem => flows d (known d mem)) k inside

/-- The packets wait in the order of their finish tags. -/
theorem Paced.ordered (paced : Paced im) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w →
    WfqSpec.Ordered (WfqProof.tags Library.tag w.packet_finish_times) (q.queue.contents.map UScalar.val) :=
  fun s ms q mq w is => by
    obtain ⟨_, _, stamped⟩ := paced.stamped
    exact (stamped s ms q mq w is).ordered

/-- What an LP of the image sees of packets that the image stores. -/
theorem seen_packets : ∀ {ids : List event.PayloadId}, (∀ p ∈ ids, ∃ q ∈ imported im, q.id = p) →
    ∃ ds : List Packet, ds.map (·.id) = ids ∧ (∀ d ∈ ds, d ∈ im.initial_packets.val) ∧
      ids.map (fun p => (imageTable im p.val).map Resident.seen) =
        ds.map fun d => some (none, { d with ecn_marked := false })
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | p :: ids, known => by
    obtain ⟨ds, same', inside, sees⟩ := seen_packets (ids := ids) fun q mem => known q (List.mem_cons_of_mem _ mem)
    obtain ⟨q, mem, rfl⟩ := known p List.mem_cons_self
    cases found : (imported im).find? fun d => d.id.val = q.id.val with
    | none => exact absurd (List.find?_eq_none.mp found q mem) (by simp)
    | some d =>
      have id : d.id = q.id := UScalar.eq_of_val_eq (by simpa using List.find?_some found)
      refine ⟨d :: ds, by simp [id, same'], ?_, ?_⟩
      · intro e me
        rcases List.mem_cons.mp me with rfl | me
        · exact (List.mem_filter.mp (List.mem_of_find?_eq_some found)).1
        · exact inside e me
      · simp only [List.map_cons, sees, List.cons.injEq, and_true]
        simp [imageTable, found, Resident.seen]

section Machine

variable (h : Imports bits im c net) (owned : ExactStateOwnership net) (one : OneQueue im) (stands : Stands im via)
  (paced : Paced im)

include h owned one stands paced in
/-- **`Ticking` holds at the start.** -/
theorem Imports.ticking : Ticking net (prepared net fallback) := by
  -- A switch LP of the image has one queue, and its state is the row of that queue.
  have port {n : NodeDescriptor} (mem : n ∈ net.nodes) :
      (∃ d ∈ im.nodes.val, ∃ s ∈ im.switch_states.val, ∃ q, s.queues.val = [q] ∧ ∃ same' : n.kind = .switch,
        (∀ p ∈ portPackets q, ∃ w, (p.val, w) ∈ heldAt im d) ∧
        ∃ i, same' ▸ (prepared net fallback).localState n = decode (k := .switch) (R := Role HostArm.Kept) (imageTable im)
          (row bits c.bytes c.orders im i s)) ∨ n.kind = .host := by
    obtain ⟨s, here⟩ := declared_state owned mem
    have local' : (prepared net fallback).localState n = s := by simp [prepared, here]
    rw [local']
    obtain ⟨d, own, rfl, r, at', rfl⟩ := h.toProjects.state mem here
    have wires := row_at one at'
    obtain ⟨id, kind, slot⟩ := d
    cases kind with
    | Host => exact .inr rfl
    | Switch =>
      obtain ⟨s, found, rfl⟩ := indexed (f := row bits c.bytes c.orders im) at'
      obtain ⟨q, lone⟩ := List.length_eq_one_iff.mp (one s (List.mem_of_getElem? found))
      refine .inl ⟨_, own, s, List.mem_of_getElem? found, q, lone, rfl, fun p holds => ?_, _, rfl⟩
      have waiting {i : Nat} : (row bits c.bytes c.orders im i s).queue = (Completion.waitingPackets q).map (·.val) := by simp [row, lone]
      have serving {i : Nat} : (row bits c.bytes c.orders im i s).busy = q.in_service.map (·.val) := by simp [row, lone]
      rw [wires, waiting, serving]
      rcases List.mem_append.mp holds with waits | serves
      · exact ⟨true, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem waits))⟩
      · exact ⟨false, List.mem_append_right _ (List.mem_map_of_mem (by simp at serves; simp [serves]))⟩
  have scheduled {s : image.SwitchState} {q : image.SwitchQueueState} {i : Nat} {w : WfqProof.State Library.Finish}
      (lone : s.queues.val = [q]) (is : wfqOf (row bits c.bytes c.orders im i s).rest = some w) :
      q.scheduler = .WeightedFairQueue w := by
    obtain ⟨q', queues, kind⟩ := wfqOf_some is
    simp only [row, lone, List.map_cons, List.map_nil, List.cons.injEq, and_true] at queues
    rw [← queues] at kind
    exact kind
  constructor
  · intro n mem
    rcases port mem with ⟨d, own, s, ms, q, lone, kind, holds, i, is⟩ | kind
    · generalize (prepared net fallback).localState n = st at is
      obtain ⟨id, k, slot⟩ := n
      cases kind
      cases is
      have stored : ∀ p ∈ portPackets q, ∃ r ∈ imported im, r.id = p := fun p mp => by
        obtain ⟨w, held⟩ := holds p mp
        obtain ⟨r, mr, id, _⟩ := stands.held d own _ held
        have id : r.id = p := UScalar.eq_of_val_eq id
        exact ⟨r, held_import stands.raised mr (id ▸ held), id⟩
      obtain ⟨ds, ids, known, sees⟩ := seen_packets stored
      have queue : (row bits c.bytes c.orders im i s).queue ++ (row bits c.bytes c.orders im i s).busy.toList =
          (portPackets q).map (·.val) := by
        cases busy : q.in_service <;> simp [row, lone, portPackets, busy]
      have sight : (decode (k := .switch) (R := Role HostArm.Kept) (imageTable im) (row bits c.bytes c.orders im i s)).privateState.waiting ++
          (decode (k := .switch) (R := Role HostArm.Kept) (imageTable im) (row bits c.bytes c.orders im i s)).privateState.serving =
          ds.map fun d => some (none, { d with ecn_marked := false }) := by
        change ((row bits c.bytes c.orders im i s).queue.map fun p => (imageTable im p).map Resident.seen) ++
          ((row bits c.bytes c.orders im i s).busy.toList.map fun p => (imageTable im p).map Resident.seen) = _
        rw [← List.map_append, queue, List.map_map]
        exact sees
      have packets : descriptors (ds.map fun d => some (none, { d with ecn_marked := false })) =
          ds.map fun d => { d with ecn_marked := false } := by
        induction ds <;> simp_all [descriptors, List.filterMap_map]
      have lone' : q ∈ s.queues.val := by rw [lone]; exact List.mem_singleton_self q
      suffices main : Clock (row bits c.bytes c.orders im i s).rest ((portPackets q).map (·.val))
          (ds.map fun d => some (none, { d with ecn_marked := false })) by
        rw [← queue, ← sight] at main; exact main
      refine ⟨by rw [← ids]; simp [Function.comp_def], fun w is => paced.valid s ms q lone' w (scheduled lone is),
        fun w is e me => ?_, fun w is k inside => ?_⟩
      · rw [packets] at me
        obtain ⟨r, mr, rfl⟩ := List.mem_map.mp me
        exact paced.tagged s ms q lone' w (scheduled lone is) r.id (ids ▸ List.mem_map_of_mem mr)
      · rw [packets, paced.counted s ms q lone' w (scheduled lone is) ds ids known k inside, List.countP_map]
        rfl
    · obtain ⟨id, k, slot⟩ := n
      cases kind; trivial
  · intro n mem b pending
    obtain ⟨e, me, rfl⟩ := h.pending pending
    rcases port mem with ⟨d, own, s, ms, q, lone, kind, holds, i, is⟩ | kind
    · generalize (prepared net fallback).localState n = st at is
      obtain ⟨id, k, slot⟩ := n
      cases kind
      cases is
      intro w is
      exact paced.behind s ms q (by rw [lone]; exact List.mem_singleton_self q) w (scheduled lone is) e me
    · obtain ⟨id, k, slot⟩ := n
      cases kind; trivial

end Machine

end DispatchProof.Start
