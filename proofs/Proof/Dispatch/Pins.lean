import Proof.Dispatch.Setup
import Proof.Dispatch.StartArms

/-! # The packets that the model image pins

`Passed.pins`: the hosts of the model image pin the packets that go nowhere (`Spare`), and no others. A timer
token is one of them: it is in no queue and on no link, and its timer brings no packet. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Assembly
open HostArm (kindOf payloads)

variable {HeapT M A Y : Type} [Ord M] {im : Image} {via : Wiring.Choices}

section Flows

variable {E A B : Type} {sender : core.ops.function.FnMut A image.FlowDescriptor (core.result.Result Unit E)}
  {carrier : core.ops.function.Fn B image.FlowDescriptor validate.flows.Carrier} {a a' : A} {b : B}

/-- **Each flow starts at a host** (`flows::check`). -/
theorem flows_start (run : validate.flows.check sender carrier im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref a b =
      ok (.Ok (), a')) : ∀ f ∈ im.flows.val, ∃ n ∈ im.nodes.val, n.id = f.source ∧ n.kind = .Host := by
  intro f mem
  obtain ⟨s, t, here⟩ := flows_run run f mem
  unfold validate.flows.flow at here
  split at here
  · simp at here
  split at here
  · simp at here
  obtain ⟨⟨r, s'⟩, _, here⟩ := bound here
  cases r with
  | Err e => simp at here
  | Ok _ =>
    obtain ⟨r, ends, here⟩ := bound here
    cases r with
    | Err e => simp at here
    | Ok _ => simpa [slice_val] using (flow_ends ends).1

end Flows

/-- **An image with a packet has a host**: the source of the flow of the packet. -/
theorem Passed.host (p : Passed im via) {q : Packet} (mem : q ∈ im.initial_packets.val) : ∃ n ∈ im.nodes.val, n.kind = .Host := by
  obtain ⟨f, found⟩ := p.known q mem
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := p.routed
  obtain ⟨n, mn, _, kind⟩ := flows_start run f (by simpa using (Wiring.flow_known found).1)
  exact ⟨n, mn, kind⟩

/-- A timer token goes nowhere. -/
theorem Passed.token_loose (p : Passed im via) {d : Packet} (mem : d ∈ im.initial_packets.val) (kind : kindOf d.kind = .rocePacingTimer) :
    Loose im d := by
  have same {q : Packet} (mq : q ∈ im.initial_packets.val) (id : q.id.val = d.id.val) : q = d :=
    List.inj_on_of_nodup_map p.packets mq mem id
  refine ⟨fun n mn own => ?_, fun e me is eq => ?_⟩
  · obtain ⟨q, mq, id, path, terminal, step, way, leaves⟩ := p.stands.held n mn _ own
    obtain rfl := same mq id
    rcases way.lane (leaving_some leaves) with lane | ⟨h, frame⟩
    · rw [kind] at lane; cases lane
    · rw [kind] at frame; cases frame
  · rcases is with is | is | ⟨_, later⟩
    · exact p.lanes.tokens e me (.inl is) d mem (UScalar.eq_of_val_eq eq.symm) kind
    · exact p.lanes.tokens e me (.inr is) d mem (UScalar.eq_of_val_eq eq.symm) kind
    · rw [kind] at later; rcases later with k | k <;> cases k

variable {l : Launch HeapT M A Y} {mode : scalar.ObservationMode}
  (p : Passed l.im via) (start : Starts l.im mode l.x) (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed)

include p start whole in
/-- **A stored packet of the image goes nowhere in the model just when it does in the Rust image.** -/
theorem Passed.spare_iff {d : Packet} (mem : d ∈ imported l.im) :
    Spare l.setting.image l.setting.facts l.x d.id.val ↔ Loose l.im d := by
  have h := p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start (log := l.log) whole
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  have stored : l.setting.facts.content l.x d.id.val ≠ none := by
    obtain ⟨e, stored, _⟩ := start.stored mem
    change content l.x d.id.val ≠ none
    simp [content, stored, (start.entry stored).2.2]
  -- No timer brings a cut packet.
  have known : ∀ e ∈ l.im.initial_events.val, e.kind = .PacingTimer → e.payload.val = d.id.val →
      (l.setting.image.packetIdentity d.id.val).kind = kindOf d.kind := by
    intro e me is eq
    obtain ⟨q, mq, id, kind⟩ := p.claims e me is
    obtain rfl : q = d := List.inj_on_of_nodup_map p.packets mq (image_packet mem) ((congrArg UScalar.val id).trans eq)
    exact h.kind mem (by rcases kind with k | ⟨_, k | k⟩ <;> rw [k] <;> decide)
  have queue : ∀ m ∈ l.setting.image.nodes, ∀ v, stateAt? l.setting.image m = some v →
      ∃ n ∈ l.im.nodes.val, descriptor n = m ∧ (d.id.val ∈ v.serviceQueue ↔ (d.id.val, true) ∈ heldAt l.im n) := by
    intro m declared v here
    obtain ⟨n, own, rfl, r, at', rfl⟩ := h.toProjects.state declared here
    exact ⟨n, own, rfl, by rw [row_at p.one at']; simp [decode]⟩
  have arrival {e : Raw} : Arrives (project (bitOf l.im) e) ↔ e.kind = .RemoteArrival ∨ e.kind = .PacketArrival := brings
  constructor
  · rintro ⟨_, off, still⟩
    refine ⟨fun n mn own => ?_, fun e me is eq => ?_⟩
    · have declared : descriptor n ∈ l.setting.image.nodes := List.mem_map_of_mem mn
      obtain ⟨v, here⟩ := declared_state owned declared
      obtain ⟨n', mn', same, iff⟩ := queue _ declared v here
      obtain rfl : n' = n := List.inj_on_of_nodup_map p.ids mn' mn (congrArg NodeDescriptor.id same)
      exact off _ declared v here (iff.mpr own)
    · have there : project (bitOf l.im) e ∈ l.setting.image.initialEvents := by
        rw [show l.setting.image.initialEvents = _ from h.events]; exact List.mem_map_of_mem me
      refine still _ there ?_ eq
      rcases is with is | is | ⟨is, later⟩
      · exact .inl (arrival.mpr (.inl is))
      · exact .inl (arrival.mpr (.inr is))
      · refine .inr ⟨timer.mpr is, ?_⟩
        change Deferred (l.setting.image.packetIdentity e.payload.val).kind
        rw [eq, known e me is eq]; exact later
  · rintro ⟨off, still⟩
    refine ⟨stored, fun m declared v at' waits => ?_, fun b mb is eq => ?_⟩
    · obtain ⟨n, mn, _, iff⟩ := queue m declared v at'
      exact off n mn (iff.mp waits)
    · rw [show l.setting.image.initialEvents = _ from h.events] at mb
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mb
      refine still e me ?_ eq
      rcases is with is | ⟨is, later⟩
      · exact (arrival.mp is).imp_right .inl
      · refine .inr (.inr ⟨timer.mp is, ?_⟩)
        change Deferred (l.setting.image.packetIdentity e.payload.val).kind at later
        rw [show e.payload.val = _ from eq, known e me (timer.mp is) eq] at later; exact later

include p start whole in
/-- **The model image pins the packets that go nowhere.** -/
theorem Passed.pins (k : Nat) :
    k ∈ l.setting.image.nodes.flatMap (fun n => l.setting.image.pinnedPayloads n.id) ↔ Spare l.setting.image l.setting.facts l.x k := by
  have nodes : (l.im.nodes.val.map (·.id.val)).Nodup := p.ids
  rw [List.mem_flatMap]
  change (∃ n ∈ l.im.nodes.val.map descriptor, k ∈ pinsOf l.im n.id) ↔ _
  constructor
  · rintro ⟨n, mem, pin⟩
    unfold pinsOf at pin
    rw [nodeOf_mem nodes mem] at pin
    obtain ⟨id, kind, slot⟩ := n
    cases kind with
    | switch => cases pin
    | host =>
      rcases List.mem_append.mp pin with token | loose
      · cases here : l.im.host_states.val[slot]? with
        | none => simp [here] at token
        | some s =>
          simp only [here, Option.elim_some, List.mem_map, List.mem_filterMap] at token
          obtain ⟨q, ⟨g, mg, token⟩, rfl⟩ := token
          obtain ⟨d, own, rfl, _, kind, _⟩ := p.tokens s (List.mem_of_getElem? here) g mg q token
          exact (p.spare_iff start whole (Senders.token_imported own kind)).mpr (p.token_loose own kind)
      · obtain ⟨d, mem, rfl⟩ := List.mem_map.mp loose
        obtain ⟨own, is⟩ := List.mem_filter.mp mem
        exact (p.spare_iff start whole own).mpr (by simpa using is)
  · intro spare
    obtain ⟨d, own, rfl⟩ : ∃ d ∈ imported l.im, d.id.val = k := by
      have has : content l.x k ≠ none := spare.1
      unfold content at has
      cases stored : SwitchArm.packets l.x k with
      | none => simp [stored] at has
      | some e => obtain ⟨own, id, _⟩ := start.entry stored; exact ⟨_, own, id⟩
    obtain ⟨n, mn, kind⟩ := p.host (image_packet own)
    refine ⟨descriptor n, List.mem_map_of_mem mn, ?_⟩
    unfold pinsOf
    rw [nodeOf_mem nodes (List.mem_map_of_mem mn)]
    simp only [descriptor, role, kind]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨own, by simpa using (p.spare_iff start whole own).mp spare⟩))

end DispatchProof.Start
