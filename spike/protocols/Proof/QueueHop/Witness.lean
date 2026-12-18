import Proof.QueueHop.Target

namespace QueueHopProof

open Aeneas Aeneas.Std Result RustQueueHop.image
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.isData LeanGuard.Days.LinkReplay.isControl
  LeanGuard.Days.LinkReplay.physical from LeanGuard.Days.LinkReplay

private abbrev witnessTest : core.ops.function.FnMut (SimulationImage × U64) U64 Bool :=
  RustQueueHop.certificate_capture.witnesses.hop.closure.Insts.CoreOpsFunctionFnMutTupleShared2LinkIdBool

def witnessSearch (im : SimulationImage) (path : Slice U64) (source : U64) :
    Result (Option Usize) := do
  let it ← core.slice.Slice.iter path
  let (o, _) ←
    RustQueueHop.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      witnessTest it (im, source)
  ok o

/-- An outer none indicates an invalid vector access. Some none means
    the search exhausted the route. No suffix is read after a match. -/
def rawPosition (im : SimulationImage) (source : U64) : List U64 → Option (Option Nat)
  | [] => some none
  | id :: rest =>
    match im.links.val[id.val]? with
    | none => none
    | some l => if l.source = source then some (some 0)
      else (rawPosition im source rest).map (Option.map (· + 1))

def observed (start : Nat) (actual : Result (Option Usize)) : Option (Option Nat) → Prop
  | none => actual = fail .arrayOutOfBounds
  | some index => ∃ hit, actual = ok hit ∧ hit.map (·.val) = index.map (start + ·)

private theorem vec_read {α : Type} (v : alloc.vec.Vec α) (id : U64)
    (width : System.Platform.numBits = 64) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v (UScalar.cast .Usize id) =
      ofOption v.val[id.val]? .arrayOutOfBounds := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
    Slice.getElem?_Usize_eq, index_value width, show v.slice.val = v.val from rfl]
  cases v.val[id.val]? <;> rfl

private theorem read_link (im : SimulationImage) (source id : U64)
    (width : System.Platform.numBits = 64) :
    witnessTest.call_mut (im, source) id =
      match im.links.val[id.val]? with
      | none => fail .arrayOutOfBounds
      | some l => ok (decide (l.source = source), im, source) := by
  simp only [
    RustQueueHop.certificate_capture.witnesses.hop.closure.Insts.CoreOpsFunctionFnMutTupleShared2LinkIdBool.call_mut,
    Aeneas.Std.uncurry, lift, bind_ok, vec_read im.links id width,
    RustQueueHop.event.NodeId.Insts.CoreCmpPartialEqNodeId.eq]
  cases im.links.val[id.val]? <;> simp only [ofOption, bind_fail, bind_ok] <;> rfl

private theorem witness_scan (im : SimulationImage) (source : U64) (xs : List U64)
    (start : Usize) (bound : start.val + xs.length ≤ Usize.max)
    (width : System.Platform.numBits = 64) :
    observed start.val (RustQueueHop.findPosition witnessTest (im, source) start xs)
      (rawPosition im source xs) := by
  induction xs generalizing start with
  | nil => exact ⟨none, by rw [RustQueueHop.findPosition], rfl⟩
  | cons id xs ih =>
    rw [RustQueueHop.findPosition, read_link im source id width, rawPosition]
    cases h : im.links.val[id.val]? with
    | none => simp only [observed, bind_fail]
    | some l =>
      by_cases hit : l.source = source
      · simp only [hit, decide_true, ite_true, bind_ok, observed]
        exact ⟨some start, rfl, by simp⟩
      rw [List.length_cons] at bound
      obtain ⟨j, add, val⟩ := Protocols.success (Usize.add_spec (x := start) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega))
      rw [show (1#usize).val = 1 from rfl] at val
      have tail := ih j (by omega)
      simp only [hit, decide_false, bind_ok, Aeneas.Std.uncurry, Bool.false_eq_true, ite_false,
        add]
      cases atTail : rawPosition im source xs with
      | none =>
        rw [atTail] at tail
        exact tail
      | some index =>
        rw [atTail] at tail
        obtain ⟨got, run, value⟩ := tail
        refine ⟨got, run, ?_⟩
        rw [value]
        simp [val, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem witness_search_refines (im : SimulationImage) (path : Slice U64) (source : U64)
    (width : System.Platform.numBits = 64) :
    observed 0 (witnessSearch im path source) (rawPosition im source path.val) := by
  have spec := witness_scan im source path.val 0#usize
    (by rw [show (0#usize).val = 0 from rfl, Nat.zero_add]; exact path.property) width
  cases h : rawPosition im source path.val with
  | none =>
    rw [h, observed] at spec
    simp only [observed, witnessSearch, core.slice.Slice.iter, bind_ok,
      RustQueueHop.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position,
      List.drop_zero]
    rw [spec, bind_fail, bind_fail]
  | some index =>
    rw [h] at spec
    obtain ⟨hit, run, value⟩ := spec
    refine ⟨hit, ?_, value⟩
    simp only [witnessSearch, core.slice.Slice.iter, bind_ok,
      RustQueueHop.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position,
      List.drop_zero]
    rw [run, bind_ok, bind_ok]
    rfl

def suppressed : PacketKind → Bool
  | .Pfc _ | .CreditReturn _ | .StageNotify => true
  | _ => false

def witnessPath (f : FlowDescriptor) : PacketKind → Slice U64
  | .Data | .TcpData _ | .RoceData _ => f.route.deref
  | _ => f.reverse_route.deref

/-- Exact producer behavior, including suppressed control frames and
    stage notifications. The pacing timer would take the reverse route. -/
theorem witness_route (im : SimulationImage) (packet : PacketDescriptor) (source : U64) :
    RustQueueHop.certificate_capture.witnesses.hop im packet source =
      if suppressed packet.kind then ok none else (do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice FlowDescriptor)
          im.flows (UScalar.cast .Usize packet.flow)
        witnessSearch im (witnessPath f packet.kind) source) := by
  cases packet with
  | mk _ _ _ _ k =>
    cases k <;>
      simp only [RustQueueHop.certificate_capture.witnesses.hop, PacketKind.is_control_frame,
        PacketKind.is_data, suppressed, witnessPath, lift, bind_ok, Bool.false_eq_true, ite_true,
        ite_false, Aeneas.Std.uncurry] <;> rfl

def recorded (im : SimulationImage) (packet : PacketDescriptor) (source : U64) :
    Option (Option Nat) :=
  if suppressed packet.kind then some none
  else im.flows.val[packet.flow.val]?.bind
    (fun f => rawPosition im source (witnessPath f packet.kind).val)

/-- All images and packet kinds, including malformed tables that produce
    an out-of-bounds failure in the extracted certificate producer. -/
theorem witness_refines (im : SimulationImage) (packet : PacketDescriptor) (source : U64)
    (width : System.Platform.numBits = 64) :
    observed 0 (RustQueueHop.certificate_capture.witnesses.hop im packet source)
      (recorded im packet source) := by
  rw [witness_route, recorded]
  by_cases h : suppressed packet.kind
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨none, rfl, rfl⟩
  rw [ite_eq_right h, ite_eq_right h, vec_read im.flows packet.flow width]
  cases im.flows.val[packet.flow.val]? with
  | none => simp only [ofOption, bind_fail, Option.bind_none, observed]
  | some f =>
    simp only [ofOption, bind_ok, Option.bind_some]
    exact witness_search_refines im _ source width

/-- Validation checks link identity at the selected slot. The producer
    indexes directly, so this is the only ID equality needed for agreement. -/
def canonical (im : SimulationImage) (xs : List U64) (hit : Option Nat) : Prop :=
  ∀ i id l, hit = some i → xs[i]? = some id → im.links.val[id.val]? = some l → l.id = id

private theorem validated (im : SimulationImage) (source : U64) (xs : List U64)
    (hit : Option Nat) (run : rawPosition im source xs = some hit)
    (valid : canonical im xs hit) :
    xs.findIdx? (fromNode im source) = hit := by
  induction xs generalizing hit with
  | nil =>
    simp [rawPosition] at run
    simp [← run]
  | cons id xs ih =>
    rw [rawPosition] at run
    rw [List.findIdx?_cons]
    cases h : im.links.val[id.val]? with
    | none => simp [h] at run
    | some l =>
      by_cases same : l.source = source
      · simp [h, same] at run
        subst hit
        have ident := valid 0 id l rfl rfl h
        simp [fromNode, lookupLink, h, same, ident]
      simp only [h, same, ite_false, Option.map_eq_some_iff] at run
      obtain ⟨index, tail, rfl⟩ := run
      have no : fromNode im source id = false := by
        simp only [fromNode, lookupLink, h, Option.filter]
        split <;> simp [same]
      have rest : canonical im xs index := by
        intro j key desc atIdx slot found
        apply valid (j + 1) key desc (by rw [atIdx]; rfl) _ found
        simpa using slot
      simp [no, ih index tail rest]

/-- No conditions on unread links or on IDs of earlier nonmatching
    descriptors. In particular, a missed producer search needs no ID check. -/
theorem witness_hop_refines (im : SimulationImage) (packet : PacketDescriptor) (p : Packet)
    (source : U64) (f : FlowDescriptor) (path : Slice U64)
    (width : System.Platform.numBits = 64)
    (named : p.kind = label packet.kind) (traffic : LeanGuard.Days.LinkReplay.physical p)
    (flow : RustQueueHop.validate.flow im packet.flow = ok (some f))
    (direction : RustQueueHop.validate.packet_route f packet.kind = ok path)
    (hit : Option Usize) (valid : canonical im path.val (hit.map (·.val)))
    (run : RustQueueHop.certificate_capture.witnesses.hop im packet source = ok hit) :
    RustQueueHop.validate.route_outgoing_index im path source = ok hit := by
  rw [flow_refines im packet.flow width, Result.ok.injEq] at flow
  have read := (Option.filter_eq_some_iff.mp flow).1
  have active (k : PacketKind) (hk : p.kind = label k) :
      suppressed k = false ∧ RustQueueHop.validate.packet_route f k = ok (witnessPath f k) := by
    cases k <;> first
      | exact ⟨rfl, rfl⟩
      | simp [LeanGuard.Days.LinkReplay.physical, LeanGuard.Days.LinkReplay.isControl,
          LeanGuard.Days.LinkReplay.isData, hk, label] at traffic
  obtain ⟨keep, route⟩ := active packet.kind named
  rw [direction, Result.ok.injEq] at route
  have raw := witness_refines im packet source width
  simp only [recorded, keep, Bool.false_eq_true, ite_false, read, Option.bind_some, ← route, run] at raw
  have done : rawPosition im source path.val = some (hit.map (·.val)) := by
    cases h : rawPosition im source path.val <;> simp [h, observed] at raw
    exact congrArg some raw.symm
  have exactIndex := validated im source path.val _ done valid
  obtain ⟨j, found, index⟩ := outgoing_index_refines im path source width
  have same : j = hit := Option.map_injective
    (f := fun x : Usize => x.val) (fun _ _ h => (UScalar.eq_equiv _ _).mpr h)
    (index.trans exactIndex)
  rw [found, same]

end QueueHopProof
