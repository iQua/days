import Proof.QueueHop.Directions

namespace QueueHopProof

open Aeneas Aeneas.Std Result RustQueueHop.image
open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet Event)
open private LeanGuard.Days.LinkReplay.route LeanGuard.Days.LinkReplay.isData
  LeanGuard.Days.LinkReplay.physical LeanGuard.Days.LinkReplay.transmit from LeanGuard.Days.LinkReplay

/-- Agreement is needed only at the next link, if present. -/
def nextLink (im : SimulationImage) (net : Network) (path : Slice U64) (i : Usize) : Prop :=
  ∀ id, path.val[i.val + 1]? = some id → ∃ l w, lookupLink im id = some l ∧
    lookup net.links id.val "next hop" = .ok w ∧ w.source = l.source.val

private theorem next_slot_refines (im : SimulationImage) (net : Network)
    (path : Slice U64) (i : Usize) (terminal : U64) (width : System.Platform.numBits = 64)
    (bound : i.val < path.val.length) (agrees : nextLink im net path i) :
    ∃ target, nextHop im path i terminal = ok (some target) ∧
      (match (path.val.map UScalar.val)[i.val + 1]? with
        | some id => do pure (← lookup net.links id "next hop").source
        | none => pure terminal.val : Except String Nat) = .ok target.val := by
  rw [next_hop_refines im path i terminal width, ite_eq_right (bound.trans_le path.property).ne,
    destination, List.getElem?_map]
  cases h : path.val[i.val + 1]? with
  | none =>
    have stop : i.val + 1 = path.val.length := by
      have := List.getElem?_eq_none_iff.mp h
      omega
    exact ⟨terminal, by simp [stop], rfl⟩
  | some id =>
    obtain ⟨l, w, hit, read, source⟩ := agrees id h
    refine ⟨l.source, by simp [hit], ?_⟩
    simp only [Option.map_some, read, Bind.bind, Except.bind, Pure.pure, Except.pure, source]

/-- The replay checks for a mismatched queue, a missing channel, and a
    channel bound that exceeds transmission time remain active on both sides. -/
def children (cs : Channels) (q : Queue) (packet : PacketDescriptor) (l : LinkDescriptor)
    (source target : U64) (i : Usize) (time seq line : Nat) : Except String (List Event) := do
  LeanGuard.Shared.require line (l.id.val == q.link) "wrong transmitting hop"
  let due := time + DaysExecutor.serializationTimeNs packet.size_bytes.val l.rate_bps.val
  let bound ← lookup cs.delays (q.link, target.val) "physical channel"
  LeanGuard.Shared.require line (time + bound ≤ due + l.propagation_ns.val)
    "physical channel delay exceeds transmission"
  return [⟨⟨due, 1, source.val, seq⟩, "tx_complete", source.val, packet.id.val, some i.val⟩,
          ⟨⟨due + l.propagation_ns.val, 0, source.val, seq + 1⟩, "remote_arrival", target.val,
            packet.id.val, some i.val⟩]

/-- The extracted witness producer chooses the validation slot. Both the
    next-link and terminal cases of the destination formula then give the
    actual LinkReplay event pair or the same replay error. This theorem
    neither assumes successful replay nor requires unique route IDs. -/
theorem transmit_refines (im : SimulationImage) (net : Network) (cs : Channels) (q : Queue)
    (packet : PacketDescriptor) (p : Packet) (source : U64) (f : FlowDescriptor)
    (path : Slice U64) (i : Usize) (time seq line : Nat)
    (width : System.Platform.numBits = 64)
    (named : p.kind = label packet.kind) (traffic : LeanGuard.Days.LinkReplay.physical p)
    (payload : p.payload = packet.id.val) (size : p.bytes = packet.size_bytes.val)
    (flow : RustQueueHop.validate.flow im packet.flow = ok (some f))
    (mapped : lookup net.flows p.flow "flow" = .ok (runFlow f))
    (direction : RustQueueHop.validate.packet_route f packet.kind = ok path)
    (valid : canonical im path.val (some i.val)) (agrees : nextLink im net path i)
    (run : RustQueueHop.certificate_capture.witnesses.hop im packet source = ok (some i)) :
    RustQueueHop.validate.route_outgoing_index im path source = ok (some i) ∧
    ∃ l terminal target,
      path.val[i.val]? = some l.id ∧ RustQueueHop.validate.link im l.id = ok (some l) ∧
      l.source = source ∧ RustQueueHop.validate.packet_terminal f packet.kind = ok terminal ∧
      nextHop im path i terminal = ok (some target) ∧
      afterEgress im path.val terminal l.id = some target ∧
      LeanGuard.Days.LinkReplay.transmit net cs q (runLink l) p i.val time seq line =
        children cs q packet l source target i time seq line := by
  have slotRun := witness_hop_refines im packet p source f path width named traffic flow direction
    (some i) valid run
  obtain ⟨route, terminal, _, _, paths, finish, routes, ends⟩ :=
    path_refines f packet.kind p named traffic
  rw [direction, Result.ok.injEq] at paths
  subst route
  obtain ⟨id, l, slot, found, ident, origin, _, formula⟩ :=
    egress_refines im path source terminal width i slotRun
  subst id
  obtain ⟨target, step, dest⟩ := next_slot_refines im net path i terminal width
    (outgoing_slot_refines im path source width i slotRun).1 agrees
  refine ⟨slotRun, l, terminal, target, slot, found, origin, finish, step,
    Result.ok_injective (formula.symm.trans step), ?_⟩
  have read : (path.val.map UScalar.val)[i.val]? = some l.id.val := by
    rw [List.getElem?_map, slot]
    rfl
  simp only [LeanGuard.Days.LinkReplay.transmit, mapped, Bind.bind, Except.bind,
    Pure.pure, Except.pure, ← routes, ← ends, read, traffic, Bool.and_true, children, size, payload,
    runLink, origin]
  cases h : (path.val.map UScalar.val)[i.val + 1]? with
  | none =>
    simp only [h, Pure.pure, Except.pure, Except.ok.injEq] at dest
    rw [dest]
    rfl
  | some id =>
    cases hl : lookup net.links id "next hop" <;>
      simp only [h, Bind.bind, Except.bind, hl, Pure.pure, Except.pure, Except.ok.injEq] at dest
    · contradiction
    · simp only [hl, dest]
      rfl

end QueueHopProof
