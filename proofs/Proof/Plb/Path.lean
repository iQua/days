import Proof.Plb.Label
import Proof.Spray.Channels

/-!
# `path_of_label` is the path of the specification, in both directions

`FabricWired` is the check of the link tables at admission (`Proof/Spray/ASSUMPTIONS.md`). `covered` says that the channels
of a flow, which the compiler takes from `collect_pair_forward_hops` for each direction, have every hop of every label.
-/

namespace PlbProof

open Aeneas Aeneas.Std Result Protocols RustTime
open SprayProof (FabricWired fabricOf decodedLinks pathHops)

/-- The link tables are indexed by dense slots. The keys and the host
endpoints of the specification use the identities of the hosts. -/
structure PairMatch (fabric : spray.SprayFabric) (hostId : Nat → Nat)
    (pair : plb.PlbPair) (p : PlbSpec.Pair) : Prop where
  seed : pair.seed.val = p.seed
  data_key : pair.data_key.val = p.dataKey
  feedback_key : pair.feedback_key.val = p.feedbackKey
  src_host : hostId pair.src_slot.val = p.srcHost
  dst_host : hostId pair.dst_slot.val = p.dstHost
  src_slot : pair.src_slot.val < fabric.host_switch.length
  dst_slot : pair.dst_slot.val < fabric.host_switch.length
  src_sw : (fabric.host_switch.val[pair.src_slot.val]'src_slot).val = p.srcSw
  dst_sw : (fabric.host_switch.val[pair.dst_slot.val]'dst_slot).val = p.dstSw

def nameNode (hostId : Nat → Nat) : RailSpec.Node → RailSpec.Node
  | .host slot => .host (hostId slot)
  | .switch sw => .switch sw

def nameLink (hostId : Nat → Nat) (link : RailSpec.Node × RailSpec.Node) :=
  (nameNode hostId link.1, nameNode hostId link.2)

private theorem name_hops (hostId : Nat → Nat) (path : List Nat) :
    (RailSpec.hops path).map (nameLink hostId) = RailSpec.hops path := by
  induction path with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => rfl
    | cons second rest => rw [RailSpec.hops, List.map_cons, ih]; rfl

private theorem name_links (hostId : Nat → Nat) (src dst : Nat) (path : List Nat) :
    (RailSpec.links src dst path).map (nameLink hostId) = RailSpec.links (hostId src) (hostId dst) path := by
  unfold RailSpec.links
  cases path.head? <;> cases path.getLast? <;>
    simp only [List.map_append, List.map_cons, List.map_nil, name_hops]
  rfl

private theorem name_route (hostId : Nat → Nat) (f : SpraySpec.Fabric) (seed key src dst i j label : Nat) :
    (f.ecmpRouteLinks seed key src dst i j label).map (List.map (nameLink hostId)) =
      f.ecmpRouteLinks seed key (hostId src) (hostId dst) i j label := by
  unfold SpraySpec.Fabric.ecmpRouteLinks
  cases f.ecmpSwitchPath seed key i j label <;> simp [name_links]

/-- Every labelled row uses the immutable packet label in the requested
direction, independently of the spray policy of its neighbors. -/
def pairOf (seed : U64) (flow : spray.SprayFlowState) (row : plb.PlbFlow) : plb.PlbPair :=
  { seed, data_key := flow.flow_key, feedback_key := row.feedback_key,
    src_slot := flow.src_slot, dst_slot := flow.dst_slot }

theorem labelled_path (fabric : spray.SprayFabric) (flow : spray.SprayFlowState)
    (row : plb.PlbFlow) (labelled : flow.plb = some row) (mode : spray.SprayMode)
    (seed : U64) (reply : Bool) (label : U32) :
    flow.path fabric mode seed reply label = plb.path_of_label fabric (pairOf seed flow row) reply label := by
  simp only [spray.SprayFlowState.path, labelled, pairOf]

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : (m >>= f) = ok r) :
    ∃ x, m = ok x ∧ f x = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis => simp at h
  | div => simp at h

/-- One direction of `path_of_label`. -/
def route (fabric : spray.SprayFabric) (seed key : U64) (src dst label : U32) :
    Result (Option spray.DecodedPath) := do
  if UScalar.cast .Usize src ≥ alloc.vec.Vec.len fabric.host_switch then ok none
  else if UScalar.cast .Usize dst ≥ alloc.vec.Vec.len fabric.host_switch then ok none
  else
    let i ← alloc.vec.Vec.index_usize fabric.host_switch (UScalar.cast .Usize src)
    let j ← alloc.vec.Vec.index_usize fabric.host_switch (UScalar.cast .Usize dst)
    let o ← spray.ecmp_rank fabric.kind fabric.param_a fabric.param_b seed key i j label
    match o with
    | none => ok none
    | some rank => spray.decode_path_links fabric (UScalar.cast .Usize src) (UScalar.cast .Usize dst) rank

theorem path_of_label_eq (fabric : spray.SprayFabric) (pair : plb.PlbPair) (feedback : Bool) (label : U32) :
    plb.path_of_label fabric pair feedback label =
      if feedback then route fabric pair.seed pair.feedback_key pair.dst_slot pair.src_slot label
      else route fabric pair.seed pair.data_key pair.src_slot pair.dst_slot label := by
  cases feedback <;>
    simp only [plb.path_of_label, route, alloc.vec.Vec.index_slice_index, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] <;> rfl

theorem route_refines (fabric : spray.SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
    (hw : FabricWired fabric ep) (seed key : U64) (src dst label : U32)
    (hs : src.val < fabric.host_switch.length) (hd : dst.val < fabric.host_switch.length) :
    ∃ res, route fabric seed key src dst label = ok res ∧
      res.map (fun dp => (decodedLinks dp).map ep) =
        (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).ecmpRouteLinks seed.val key.val src.val dst.val
          (fabric.host_switch.val[src.val]'hs).val (fabric.host_switch.val[dst.val]'hd).val label.val := by
  have vs := SprayProof.u32_to_usize_val src
  have vd := SprayProof.u32_to_usize_val dst
  obtain ⟨i, hi, vi⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_switch (UScalar.cast .Usize src)
    (by rw [vs]; exact hs))
  obtain ⟨j, hj, vj⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_switch (UScalar.cast .Usize dst)
    (by rw [vd]; exact hd))
  simp only [vs] at vi
  simp only [vd] at vj
  have hs' := SprayProof.vec_not_ge_len fabric.host_switch (UScalar.cast .Usize src) (by rw [vs]; exact hs)
  have hd' := SprayProof.vec_not_ge_len fabric.host_switch (UScalar.cast .Usize dst) (by rw [vd]; exact hd)
  obtain ⟨rank, hrank, vrank⟩ := SprayProof.ecmp_rank_refines fabric.kind fabric.param_a fabric.param_b seed key i j label
    hw.params_match
  rw [vi, vj] at vrank
  unfold route
  simp only [hs', hd', ↓reduceIte, hi, hj, hrank, bind_ok]
  cases rank with
  | none =>
    refine ⟨none, rfl, ?_⟩
    simp only [SpraySpec.Fabric.ecmpRouteLinks, SpraySpec.Fabric.ecmpSwitchPath, ← vrank, Option.map_none, Option.bind_none]
  | some rank =>
    obtain ⟨res, hres, vres⟩ := SprayProof.decode_path_links_refines fabric ep hw (UScalar.cast .Usize src)
      (UScalar.cast .Usize dst) rank (by rw [vs]; exact hs) (by rw [vd]; exact hd)
    refine ⟨res, hres, ?_⟩
    rw [vres]
    simp only [SpraySpec.Fabric.ecmpRouteLinks, SpraySpec.Fabric.ecmpSwitchPath, SpraySpec.Fabric.routeLinks, ← vrank,
      Option.map_some, Option.bind_some, vs, vd]

/-- **The path of a label.** Data goes from the sender to the receiver, feedback with the same label from the receiver to the
sender, with its own key. -/
theorem path_of_label_refines (fabric : spray.SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
    (hw : FabricWired fabric ep) (hostId : Nat → Nat) (pair : plb.PlbPair) (p : PlbSpec.Pair)
    (hp : PairMatch fabric hostId pair p)
    (feedback : Bool) (label : U32) :
    ∃ res, plb.path_of_label fabric pair feedback label = ok res ∧
      (res.map (fun dp => (decodedLinks dp).map ep)).map (List.map (nameLink hostId)) =
        if feedback then p.feedbackLinks (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val) label.val
        else p.dataLinks (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val) label.val := by
  have hs := hp.src_slot
  have hd := hp.dst_slot
  rw [path_of_label_eq]
  cases feedback with
  | false =>
    obtain ⟨res, hres, vres⟩ :=
      route_refines fabric ep hw pair.seed pair.data_key pair.src_slot pair.dst_slot label hs hd
    refine ⟨res, hres, ?_⟩
    rw [vres, name_route]
    simp only [hp.seed, hp.data_key, hp.src_host, hp.dst_host, hp.src_sw, hp.dst_sw, PlbSpec.Pair.dataLinks,
      Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨res, hres, vres⟩ :=
      route_refines fabric ep hw pair.seed pair.feedback_key pair.dst_slot pair.src_slot label hd hs
    refine ⟨res, hres, ?_⟩
    rw [vres, name_route]
    simp only [hp.seed, hp.feedback_key, hp.src_host, hp.dst_host, hp.src_sw, hp.dst_sw, PlbSpec.Pair.feedbackLinks,
      ↓reduceIte]

/-- Each path is one of the canonical paths of its direction. -/
theorem path_is_decoded {fabric : spray.SprayFabric} {pair : plb.PlbPair} {feedback : Bool} {label : U32}
    {dp : spray.DecodedPath} (h : plb.path_of_label fabric pair feedback label = ok (some dp)) :
    ∃ rank, spray.decode_path_links fabric
      (UScalar.cast .Usize (if feedback then pair.dst_slot else pair.src_slot))
      (UScalar.cast .Usize (if feedback then pair.src_slot else pair.dst_slot)) rank = ok (some dp) := by
  rw [path_of_label_eq] at h
  cases feedback <;>
    simp only [Bool.false_eq_true, ↓reduceIte, route] at h ⊢ <;>
    (split at h
     · simp at h
     · split at h
       · simp at h
       · obtain ⟨i, _, h⟩ := bind_eq_ok h
         obtain ⟨j, _, h⟩ := bind_eq_ok h
         obtain ⟨o, _, h⟩ := bind_eq_ok h
         cases o with
         | none => simp at h
         | some rank => exact ⟨rank, h⟩)

/-- **The channels of a flow with PLB.** Whatever label a packet has, each of its hops is among those of
`collect_pair_forward_hops` for its direction: data from the source slot, feedback from the destination slot. -/
theorem covered (fabric : spray.SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
    (hw : FabricWired fabric ep) (pair : plb.PlbPair) (feedback : Bool)
    (hs : pair.src_slot.val < fabric.host_switch.length) (hd : pair.dst_slot.val < fabric.host_switch.length)
    (out : alloc.vec.Vec (event.LinkId × Option event.LinkId))
    (hroom : out.length + 3 * fabric.param_b.val * fabric.param_b.val + 2 * fabric.param_b.val + 3 ≤ Usize.max) :
    ∃ out', spray.collect_pair_forward_hops fabric
        (UScalar.cast .Usize (if feedback then pair.dst_slot else pair.src_slot))
        (UScalar.cast .Usize (if feedback then pair.src_slot else pair.dst_slot)) out = ok (true, out') ∧
      ∀ label dp, plb.path_of_label fabric pair feedback label = ok (some dp) →
        ∀ hop ∈ pathHops (decodedLinks dp), hop ∈ out'.val := by
  obtain ⟨out', hrun, _, hall⟩ := SprayProof.collect_pair_forward_hops_covers_all_ranks fabric ep hw
    (UScalar.cast .Usize (if feedback then pair.dst_slot else pair.src_slot))
    (UScalar.cast .Usize (if feedback then pair.src_slot else pair.dst_slot))
    (by rw [SprayProof.u32_to_usize_val]; cases feedback <;> assumption)
    (by rw [SprayProof.u32_to_usize_val]; cases feedback <;> assumption) out hroom
  refine ⟨out', hrun, fun label dp h => ?_⟩
  obtain ⟨rank, hrank⟩ := path_is_decoded h
  exact hall rank dp hrank

end PlbProof
