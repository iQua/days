import Proof.Dcqcn.ImageScan

/-! The image interface exposes one lookup at a time. The route,
eligibility test and queue scan are all in the extracted program. -/

namespace DcqcnProof.Scan

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open PfcControl.Validated (at_index increment bound)
open alloc.vec (Vec)

abbrev Queue := Option LinkId × model.DropMarkPolicy

structure Snapshot where
  flow : FlowId → Option FlowDescriptor
  generator : NodeId → FlowId → Option FlowGeneratorState
  queues : LinkId → Option (Slice Queue)
  first : PayloadId → Usize

def imageOps : inventory.Image Snapshot Queue where
  flow v id := ok (v.flow id)
  generator v node id := ok (v.generator node id)
  queues v link := ok (v.queues link)
  policy q := ok q
  first_selection v id := ok (v.first id)

def policies (link : LinkId) (qs : List Queue) :=
  (qs.filter fun q => q.1 == some link).map Prod.snd

def Snapshot.lookup (v : Snapshot) (link : LinkId) : List model.DropMarkPolicy :=
  (v.queues link).elim [] fun qs => policies link qs.val

def Snapshot.inventory (v : Snapshot) (ps : List PacketDescriptor) : Inventory :=
  ⟨ps, fun id => (v.first id).val, v.lookup⟩

private theorem queue_scan (link : LinkId) (qs : Slice Queue) (i : Usize) :
    inventory.can_mark_loop imageOps link qs i =
      ok ((policies link (qs.val.drop i.val)).any mayMark) := by
  rw [inventory.can_mark_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases hi : i.val < qs.val.length
  case neg => simp [hi, List.drop_eq_nil_of_le (le_of_not_gt hi), policies]
  have get := at_index (xs := qs) (i := i) (List.getElem?_eq_getElem hi)
  obtain ⟨j, inc, val⟩ := increment i (hi.trans_le qs.length_ineq)
  have ih := queue_scan link qs j
  rw [val] at ih
  rw [ite_eq_left hi, get, bind_ok, List.drop_eq_getElem_cons hi]
  have polEq (q : Queue) : imageOps.policy q = ok q := rfl
  rcases h : qs.val[i.val] with ⟨(_ | id), pol⟩
  · simp [polEq, inc, ih, policies]
  · by_cases same : id = link <;> cases pol <;>
      simp [polEq, LinkId.Insts.CoreCmpPartialEqLinkId.eq, same, inc, ih, policies, mayMark]
termination_by qs.val.length - i.val
decreasing_by omega

theorem markable (v : Snapshot) (link : LinkId) :
    inventory.can_mark imageOps v link = ok ((v.lookup link).any mayMark) := by
  have q : imageOps.queues v link = ok (v.queues link) := rfl
  cases h : v.queues link <;> simp [inventory.can_mark, q, h, Snapshot.lookup, queue_scan]

private theorem route_scan (v : Snapshot) (id : PayloadId) (path : Vec LinkId) (i : Usize) :
    inventory.dcqcn_data_can_still_emit_cnp_loop imageOps v id path i =
      ok ((path.val.drop (max i.val (v.first id).val)).any
        fun l => (v.lookup l).any mayMark) := by
  rw [inventory.dcqcn_data_can_still_emit_cnp_loop.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val, Vec.length]
  by_cases hi : i.val < path.val.length
  case neg =>
    simp [hi, List.drop_eq_nil_of_le ((le_of_not_gt hi).trans (le_max_left ..))]
  have get : Vec.index (core.slice.index.SliceIndexUsizeSlice LinkId) path i =
      ok path.val[i.val] := by
    simp [Vec.index_slice_index, Vec.index_usize, Vec.getElem?_Nat_eq, List.getElem?_eq_getElem hi]
  obtain ⟨j, inc, val⟩ := increment i (by scalar_tac)
  have ih := route_scan v id path j
  rw [val] at ih
  simp only [hi, ↓reduceIte, get, bind_ok, markable, inc, ih]
  by_cases now : (v.first id).val ≤ i.val
  · rw [max_eq_left now, List.drop_eq_getElem_cons hi, List.any_cons]
    cases h : (v.lookup path.val[i.val]).any mayMark <;>
      simp [imageOps, UScalar.le_equiv, now,
        max_eq_left (show (v.first id).val ≤ i.val + 1 by omega)]
  · cases h : (v.lookup path.val[i.val]).any mayMark <;>
      simp [imageOps, UScalar.le_equiv, now, max_eq_right (le_of_not_ge now),
        max_eq_right (show i.val + 1 ≤ (v.first id).val by omega)]
termination_by path.val.length - i.val
decreasing_by omega

structure Source (v : Snapshot) (f : FlowDescriptor) (g : FlowGeneratorState)
    (d : DcqcnGenerator) : Prop where
  flow : v.flow f.id = some f
  generator : v.generator f.source f.id = some g
  owner : g.flow = f.id
  kind : g.kind = .Dcqcn d

variable {v : Snapshot} {f : FlowDescriptor} {g : FlowGeneratorState} {d : DcqcnGenerator}

def opportunity (v : Snapshot) (f : FlowDescriptor) (p : PacketDescriptor) : Bool :=
  p.flow == f.id && SourceProof.isData p.kind &&
    (p.ecn_marked || (f.route.val.drop (v.first p.id).val).any fun l => (v.lookup l).any mayMark)

theorem possible (h : Source v f g d) (p : PacketDescriptor) (flow : p.flow = f.id) :
    inventory.dcqcn_data_can_still_emit_cnp imageOps v p = ok (opportunity v f p) := by
  have flowRead : imageOps.flow v f.id = ok (some f) := congrArg ok h.flow
  have genRead : imageOps.generator v f.source f.id = ok (some g) := congrArg ok h.generator
  cases hk : p.kind <;>
    simp [inventory.dcqcn_data_can_still_emit_cnp, hk, opportunity, SourceProof.isData,
      flow, flowRead, genRead, h.kind, route_scan]
  cases p.ecn_marked <;> simp

end DcqcnProof.Scan
