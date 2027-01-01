import Proof.Dispatch.PathChange
import Proof.Dispatch.HostReady

/-! # A committed hop has the same destination on the path of the run

The dispatcher sends over the egress link. For the target it reads
the source of the next link, or the terminal of the flow at the end.
Both are determined before another switch chooses an outgoing link. -/

namespace DispatchProof.Wiring

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model Completion SwitchArm Route HostArm

/-- The links that a packet of flow `f` takes, and the LP where it ends. -/
def trip (via : Option spray.DecodedPath) (f : image.FlowDescriptor) (data : Bool) :
    List event.LinkId × event.NodeId :=
  (match via with
    | some path => path.links.val.take path.len.val
    | none => if data then f.route.val else f.reverse_route.val,
   if data then f.target else f.source)

theorem link_known {net : image.SimulationImage} {id : event.LinkId} {l : image.LinkDescriptor}
    (found : linkOf net id = some l) : l ∈ net.links.deref.val ∧ l.id = id := by
  unfold linkOf at found
  split at found
  · rename_i r look
    cases found
    have run : scalar.indexed_lookup
        scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
        net.links.deref id id = ok (some l) := Result.match.isOk.mp look
    obtain ⟨mem, eq⟩ := indexed _ _ _ _ _ run
    exact ⟨mem, of_decide_eq_true (same eq)⟩
  · cases found

/-- `pathVia` reads the link, the flow and the LP behind the link on the trip. -/
theorem path_trip {net : image.SimulationImage} {via : Option spray.DecodedPath}
    {egress : event.LinkId} {d : image.PacketDescriptor} {l : image.LinkDescriptor} {t : U64}
    (path : pathVia net via egress d = some (l, t)) :
    linkOf net egress = some l ∧ ∃ f, flowOf net d.flow = some f ∧
      let w := trip via f (forward d.kind)
      w.1.idxOf l.id < w.1.length ∧
        (match w.1[w.1.idxOf l.id + 1]? with
          | some next => (linkOf net next).map (·.source)
          | none => some w.2) = some t := by
  have here := via_link path
  refine ⟨here, ?_⟩
  cases via with
  | none =>
    simp only [pathVia, pathOf, here, Option.map_eq_some_iff] at path
    obtain ⟨u, run, eq⟩ := path
    cases eq
    unfold onward at run
    split at run
    · cases run
    · rename_i f found
      refine ⟨f, found, ?_⟩
      change (if (trip none f (forward d.kind)).1.idxOf l.id < (trip none f (forward d.kind)).1.length then
        (match (trip none f (forward d.kind)).1[(trip none f (forward d.kind)).1.idxOf l.id + 1]? with
          | some next => (linkOf net next).map (·.source)
          | none => some (trip none f (forward d.kind)).2) else none) = some t at run
      split at run
      · rename_i inside
        exact ⟨inside, run⟩
      · cases run
  | some decoded =>
    simp only [pathVia, here] at path
    split at path
    · rename_i l' f first found
      cases first
      refine ⟨f, found, ?_⟩
      split at path
      · rename_i inside
        obtain ⟨u, run, eq⟩ := Option.map_eq_some_iff.mp path
        cases eq
        exact ⟨inside, run⟩
      · cases path
    · cases path

end DispatchProof.Wiring

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model Completion SwitchArm Route HostArm SprayProof

namespace Start

/-- The engine finds a link that stands at its id. -/
theorem link_found {im : image.SimulationImage} {id : event.LinkId} {l : image.LinkDescriptor} (at' : im.links.val[id.val]? = some l) (named : l.id = id) :
    HostArm.linkOf im id = some l := by
  obtain ⟨low, eq⟩ := List.getElem?_eq_some_iff.mp at'
  have run : scalar.indexed_lookup
      scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
      (alloc.vec.Vec.deref im.links) id id = ok (some l) := by
    have whole : (alloc.vec.Vec.deref im.links).val = im.links.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have back : (UScalar.cast .Usize id).val = id.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := (Slice.len (alloc.vec.Vec.deref im.links)).hBounds
      simp only [UScalarTy.Usize_numBits_eq, Slice.len_val, Slice.length, whole] at this ⊢
      omega
    have inside : UScalar.cast .Usize id < Slice.len (alloc.vec.Vec.deref im.links) := by
      simp only [UScalar.lt_equiv, back, Slice.len_val, Slice.length, whole]; exact low
    have read : Slice.index_usize (alloc.vec.Vec.deref im.links) (UScalar.cast .Usize id) = ok l := by
      unfold Slice.index_usize
      have : (alloc.vec.Vec.deref im.links)[UScalar.cast .Usize id]? = some l := by
        change (alloc.vec.Vec.deref im.links).val[(UScalar.cast .Usize id).val]? = some l
        rw [back, whole]; exact at'
      simp only [this]
    unfold scalar.indexed_lookup
    simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok, ↓reduceIte,
      inside, read, scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool,
      scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool.call,
      event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, named, decide_true]
  simp only [HostArm.linkOf, run, Result.match.ok]

end Start

namespace Trip

variable {net : Network} {x y : Path} {u v : Option Path} {i : Nat} {egress : event.LinkId}
  {l : image.LinkDescriptor} {d : image.PacketDescriptor} {t : U64}

theorem Simple.link (simple : Simple net x) {id : event.LinkId} (mem : id ∈ decodedLinks x) :
    (linkOf net id).map (·.source) = some (sourceOf net.links.deref id) := by
  obtain ⟨a, pos, named⟩ := simple.linked id mem
  rw [Start.link_found pos named]
  have whole : net.links.deref.val = net.links.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  simp only [sourceOf, whole, pos, Option.map_some, Option.getD_some]

theorem Simple.next (simple : Simple net x) (terminal : U64) :
    (match (decodedLinks x)[i]? with
      | some id => (linkOf net id).map (·.source)
      | none => some terminal) = some (((sources net x)[i]?.map (fun n => (⟨BitVec.ofNat _ n⟩ : U64))).getD terminal) := by
  unfold sources
  rw [List.getElem?_map]
  cases pos : (decodedLinks x)[i]? with
  | none => rfl
  | some id =>
    simp only [Option.map_some, Option.getD_some]
    rw [simple.link (List.mem_of_getElem? pos)]
    apply congrArg some
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem Simple.index (simple : Simple net x) (found : linkOf net egress = some l)
    (at' : (decodedLinks x)[i]? = some l.id) :
    (sources net x)[i]? = some l.source.val := by
  have here := simple.link (List.mem_of_getElem? at')
  rw [(Wiring.link_known found).2, found, Option.map_some] at here
  simp only [sources, List.getElem?_map, at', Option.map_some, (Wiring.link_known found).2, ← Option.some.inj here]

/-- Once the egress link and the next LP have been committed, no
    subsequent decision can change this transmission. -/
theorem Common.via {scope : Scope} (share : Common net scope x y)
    (path : pathVia net (some x) egress d = some (l, t))
    (covers : ∀ i, (sources net x)[i]? = some l.source.val → i < span net x scope) :
    pathVia net (some y) egress d = some (l, t) := by
  obtain ⟨found, f, flow, inside, target⟩ := Wiring.path_trip path
  let j := (decodedLinks x).idxOf l.id
  let last := if forward d.kind then f.target else f.source
  change j < (decodedLinks x).length at inside
  change (match (decodedLinks x)[j + 1]? with
    | some id => (linkOf net id).map (·.source)
    | none => some last) = some t at target
  have at' : (decodedLinks x)[j]? = some l.id := by
    rw [List.getElem?_eq_getElem inside, List.getElem_idxOf]
  have lt := covers j (share.left.index found at')
  have eq := congrArg (·[j]?) share.same.links
  rw [List.getElem?_take_of_lt lt, List.getElem?_take_of_lt lt, at'] at eq
  have there := eq.symm
  have idx := index_at (List.Nodup.of_map _ share.right.distinct) there
  have next := congrArg (·[j+1]?) share.same.targets
  rw [List.getElem?_take_of_lt (Nat.succ_lt_succ lt), List.getElem?_take_of_lt (Nat.succ_lt_succ lt)] at next
  rw [share.left.next, next, ← share.right.next] at target
  unfold decodedLinks at idx there target
  simp only [pathVia, found, flow, idx,
    (List.getElem?_eq_some_iff.mp there).1, ↓reduceIte, show (if forward d.kind then f.target else f.source) = last from rfl,
    Option.map_some]
  exact congrArg (Option.map fun t => (l, t)) target

theorem forwarded (same : Matches (Shares net) (.outgoing l.source.val) u v)
    (path : pathVia net u egress d = some (l, t)) :
    pathVia net v egress d = some (l, t) := by
  rcases same with rfl | ⟨_, x, y, rfl, rfl, share⟩
  · exact path
  apply share.via path
  intro i at'
  simp only [span, index_at share.left.distinct at', Nat.lt_succ_self]

theorem launched {m : NodeDescriptor} (host : m.kind = .host) (mem : m ∈ net.nodes.val.map descriptor)
    (source : l.source.val = m.id) (same : Matches (Shares net) .origin u v)
    (path : pathVia net u egress d = some (l, t)) :
    pathVia net v egress d = some (l, t) := by
  rcases same with rfl | ⟨_, x, y, rfl, rfl, share⟩
  · exact path
  obtain ⟨n, here, rfl⟩ := List.mem_map.mp mem
  have kind : n.kind = .Host := by
    cases eq : n.kind <;> simp [descriptor, role, eq] at host ⊢
  apply share.via path
  intro i at'
  rw [source] at at'
  have first := share.left.host n here kind (List.mem_of_getElem? at')
  change (sources net x)[i]? = some n.id.val at at'
  rw [index_at share.left.distinct at'] at first
  rw [first]; exact Nat.zero_lt_one

end Trip
end DispatchProof
