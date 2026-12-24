import Proof.Local.AheadSwitch
import Proof.Local.SwitchReady
import Proof.Dispatch.SwitchCredit

/-! # The packet that a switch sends waits at the port

The serial engine reads the packets of a port under the numbers in its queue. So the packet that a scheduler chooses has one of these numbers. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

/-- A stored packet has the number under which it is stored. -/
theorem read_id {ps : Packets} {p : event.PayloadId} {a : Packet} (inv : StoreProof.StoreInv StoreProof.payloadOf ps) (run : scalar.resident_packet ps p = ok (.Ok a)) : a.id = p := by
  obtain ⟨e, here, rfl⟩ := read inv run
  unfold StoreProof.specOf at here
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp here
  exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ inv _ r i)

/-- The packet whose transmission starts is the one that the call names. -/
theorem started_id {ps ps' : Packets} {at' : event.NodeId} {p : event.PayloadId} {d : Packet} (inv : StoreProof.StoreInv StoreProof.payloadOf ps)
    (run : scalar.residency.start StoreProof.shippedStore ps at' p = ok (.Ok d, ps')) : d.id = p := by
  obtain ⟨_, _, rfl, one⟩ := stepped (StoreProof.shipped_start _ inv at' p) run
  obtain ⟨e, here, rfl, _⟩ := started one
  unfold StoreProof.specOf at here
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp here
  exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ inv _ r i)

section rules
variable {W : Way} {g k : State} {net : image.SimulationImage} {p : event.PayloadId}

@[agree] theorem packet_id_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) :
    Follow (Tries fun a b => a = b ∧ a.id = p) (scalar.TransitionState.packet g p) (scalar.TransitionState.packet k p) := by
  rw [A.rest]
  rintro r run ⟨a, rfl⟩
  exact ⟨_, run, a, a, rfl, rfl, rfl, read_id store run⟩

@[agree] theorem start_id_follow {node : event.NodeId} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ a.id = p) (scalar.TransitionState.start_transmission g node p) (scalar.TransitionState.start_transmission k node p) := by
  rintro ⟨r, x⟩ run ⟨a, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq, B⟩ := start_transmission_follow A whole same' _ run ⟨a, rfl⟩
  refine ⟨b, two, a', b', i, j, eq, B, ?_⟩
  cases i
  unfold scalar.TransitionState.start_transmission at run
  obtain ⟨⟨_, _⟩, one, run⟩ := bound run
  cases same run; exact started_id store one

end rules

/-- The packets that may leave are among those that the scan read. -/
theorem candidates_from {S U V : Type} {C F K} {sets slots ps} {c : S} {k : V} {left right : Slice event.PayloadId} {found} {P : Packet → Prop} (i : Usize)
    (reads : ∀ p ∈ left.val ++ right.val, ∀ a, F.call c p = ok (.Ok a) → P a) (old : ∀ a ∈ ps.val, P a)
    (run : scalar.pfc.order.candidates_loop (T1 := U) C F K sets c k left right slots ps i = ok (.Ok found)) : ∀ a ∈ found.packets.val, P a := by
  rw [scalar.pfc.order.candidates_loop.eq_def] at run
  obtain ⟨total, add, run⟩ := bound run
  have sum := size add
  split at run
  · rename_i more
    have more : i.val < total.val := more
    obtain ⟨p, here, run⟩ := bound run
    obtain ⟨r, look, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok a =>
    kept run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    obtain ⟨b, _, run⟩ := bound run
    obtain ⟨⟨slots', ps'⟩, wrote, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    refine candidates_from j reads (fun x mem => ?_) run
    split at wrote
    · obtain ⟨_, _, wrote⟩ := bound wrote
      obtain ⟨_, push, wrote⟩ := bound wrote
      cases same wrote
      rw [DispatchProof.Route.pushed push, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact old _ mem
      · exact reads p (member_at here) _ look
    · cases same wrote; exact old _ mem
  · cases same run; exact old
termination_by (left.val ++ right.val).length - i.val
decreasing_by have := next step; omega

variable {q : Library.Ids} {P : Packet → Prop}

theorem offered_from {S U V : Type} {C F K sets} {c : S} {k : V} {found} (reads : ∀ p ∈ q.contents, ∀ a, F.call c p = ok (.Ok a) → P a)
    (run : scalar.pfc.order.candidates (T1 := U) Library.queueOps C F K q sets c k = ok (.Ok found)) : ∀ a ∈ found.packets.val, P a := by
  obtain ⟨⟨left, right⟩, cut, run⟩ := bound run
  exact candidates_from 0#usize (fun p mem => reads p (member_slices cut mem)) (by simp) run

/-- The service of a port sends one of the packets that may leave. -/
theorem service_from {Fair K Q T : Type} {L : scalar.pfc.order.Lane K} {Z : scalar.pfc.host.Queue Q} {G : core.ops.function.Fn T event.PayloadId (Option event.FlowId)}
    {parent : event.Event} {i} {s : model.SchedulerKind Fair} {found choice into buffer} {w : Q} {busy} {t : T} {v s' b' w' busy'}
    (run : scalar.round_robin.serve L Z G parent i s found choice into buffer w busy t = ok (.Ok v, s', b', w', busy')) : v.packet ∈ found.packets.val := by
  unfold scalar.round_robin.serve at run
  obtain ⟨chosen, win, run⟩ := bound run
  obtain ⟨⟨r, _, _, _⟩, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases r with
  | Err => stopped run
  | Ok u =>
  kept run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  unfold scalar.pfc.order.Eligible.winner at win
  obtain ⟨_, _, win⟩ := bound win
  obtain ⟨p, here, win⟩ := bound win
  cases same win
  exact List.mem_of_getElem? (index_get here)

/-- The packet that leaves a port with credits is one of those that wait there. -/
theorem credit_from {node : event.NodeId} {pos : Usize} {packet : Packet} {incoming pending egress ports busy bytes v plan b e s w busy' d}
    (run : scalar.credit.start DispatchProof.SwitchReady.waitingOps node pos packet incoming pending egress ports q busy bytes = ok (.Ok (some (v, plan)), b, e, s, w, busy', d)) :
    v ∈ q.contents := by
  obtain ⟨_, ⟨no, _⟩ | ⟨_, _, _, _, _, eq, _, _, _, _, here, _⟩⟩ := SwitchReady.credit_started run
  · cases no
  · cases eq; exact List.mem_of_getElem? here

end LocalProof
