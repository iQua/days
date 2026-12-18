import Proof.QueueHop.Witness

namespace QueueHopProof

open Aeneas Aeneas.Std Result RustQueueHop.image
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.route LeanGuard.Days.LinkReplay.physical
  from LeanGuard.Days.LinkReplay

/-- The list searches below express the two validation formulas in
    validate.rs:9827–9853. Neither outer wrapper was translated. -/
def afterEgress (im : SimulationImage) (path : List U64) (terminal egress : U64) : Option U64 :=
  (path.findIdx? (· = egress)).bind (fun i => destination im path i terminal)

def incoming (im : SimulationImage) (path : List U64) (terminal node : U64) : Option U64 :=
  ((List.range path.length).findIdx? (fun i => destination im path i terminal = some node)).bind
    (fun i => path[i]?)

/-- The first occurrence of this egress ID and the first valid link from
    the sender have the same index, even if the route repeats an ID. -/
theorem egress_refines (im : SimulationImage) (path : Slice U64) (source terminal : U64)
    (width : System.Platform.numBits = 64) (i : Usize)
    (run : RustQueueHop.validate.route_outgoing_index im path source = ok (some i)) :
    ∃ id l, path.val[i.val]? = some id ∧ RustQueueHop.validate.link im id = ok (some l) ∧
      l.id = id ∧ l.source = source ∧ path.val.findIdx? (· = id) = some i.val ∧
      nextHop im path i terminal = ok (afterEgress im path.val terminal id) := by
  obtain ⟨bound, ⟨id, l, hit, found, ident, origin⟩, earlier⟩ :=
    outgoing_slot_refines im path source width i run
  have active : fromNode im source id = true := by
    rw [link_refines im id width, Result.ok.injEq] at found
    simp [fromNode, found, origin]
  have first : path.val.findIdx? (· = id) = some i.val := by
    apply List.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨bound, ?_, ?_⟩
    · exact decide_eq_true (Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans hit))
    · intro j hj same
      have prev := earlier j hj id
        ((List.getElem?_eq_getElem (hj.trans bound)).trans (congrArg some (of_decide_eq_true same)))
      rw [active] at prev
      contradiction
  refine ⟨id, l, hit, found, ident, origin, first, ?_⟩
  have small := bound.trans_le path.property
  rw [next_hop_refines im path i terminal width, ite_eq_right small.ne, afterEgress, first]
  rfl

/-- At a noninitial transmit hop the first incoming transmission to the
    sender is the immediately preceding hop. No global uniqueness premise
    or terminal/source separation is required. -/
theorem incoming_refines (im : SimulationImage) (path : Slice U64) (source terminal : U64)
    (width : System.Platform.numBits = 64) (i : Usize) (positive : 0 < i.val)
    (run : RustQueueHop.validate.route_outgoing_index im path source = ok (some i)) :
    ∃ j id, i - 1#usize = ok j ∧ j.val = i.val - 1 ∧ path.val[j.val]? = some id ∧
      nextHop im path j terminal = ok (some source) ∧
      incoming im path.val terminal source = some id := by
  obtain ⟨bound, ⟨out, l, hit, found, _, origin⟩, earlier⟩ :=
    outgoing_slot_refines im path source width i run
  rw [link_refines im out width, Result.ok.injEq] at found
  obtain ⟨j, sub, val, _⟩ := Protocols.success (Usize.sub_spec (x := i) (y := 1#usize)
    (by rw [show (1#usize).val = 1 from rfl]; omega))
  rw [show (1#usize).val = 1 from rfl] at val
  have below : j.val < path.val.length := by omega
  have step : j.val + 1 = i.val := by omega
  have dest : destination im path.val j.val terminal = some source := by
    simp [destination, step, hit, found, origin]
  have first : (List.range path.val.length).findIdx?
      (fun x => destination im path.val x terminal = some source) = some j.val := by
    apply List.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by simpa using below, ?_, ?_⟩
    · simp [List.getElem_range, dest]
    · intro x hx reached
      have before : x + 1 < i.val := by omega
      have slot := List.getElem?_eq_getElem (before.trans bound)
      have no := earlier (x + 1) before _ slot
      simp only [List.getElem_range, destination, slot, decide_eq_true_eq,
        Option.map_eq_some_iff] at reached
      obtain ⟨link, valid, same⟩ := reached
      simp [fromNode, valid, same] at no
  refine ⟨j, _, sub, val, List.getElem?_eq_getElem below, ?_, ?_⟩
  · rw [next_hop_refines im path j terminal width, ite_eq_right (below.trans_le path.property).ne,
      dest]
  · rw [incoming, first]
    exact List.getElem?_eq_getElem below

/-- For a physical witness hop past injection, the incoming link selected
    by the formula is exactly the PFC monitor slot read at LinkReplay.lean:375. -/
theorem monitor_slot_refines (im : SimulationImage) (packet : PacketDescriptor) (p : Packet)
    (source : U64) (f : FlowDescriptor) (path : Slice U64) (terminal : U64)
    (width : System.Platform.numBits = 64)
    (named : p.kind = label packet.kind) (traffic : LeanGuard.Days.LinkReplay.physical p)
    (flow : RustQueueHop.validate.flow im packet.flow = ok (some f))
    (direction : RustQueueHop.validate.packet_route f packet.kind = ok path)
    (i : Usize) (positive : 0 < i.val) (valid : canonical im path.val (some i.val))
    (run : RustQueueHop.certificate_capture.witnesses.hop im packet source = ok (some i)) :
    ∃ id, incoming im path.val terminal source = some id ∧
      (LeanGuard.Days.LinkReplay.route p (runFlow f))[i.val - 1]? = some id.val := by
  have slotRun := witness_hop_refines im packet p source f path width named traffic flow direction
    (some i) valid run
  obtain ⟨j, id, _, val, slot, _, matched⟩ :=
    incoming_refines im path source terminal width i positive slotRun
  obtain ⟨route, _, _, _, hroute, _, mapped, _⟩ := path_refines f packet.kind p named traffic
  rw [direction, Result.ok.injEq] at hroute
  subst route
  refine ⟨id, matched, ?_⟩
  rw [← mapped, List.getElem?_map, ← val, slot]
  rfl

end QueueHopProof
