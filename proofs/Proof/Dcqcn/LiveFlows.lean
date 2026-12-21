import Proof.Dcqcn.Marking

namespace DcqcnProof.Scan

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open PfcControl.Validated (at_index increment bound)

abbrev Live := FlowId → Bool

def insert : core.ops.function.FnMut Live FlowId Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun seen id => ok ((), fun f => seen f || id == f)⟩

variable {v : Snapshot} {f : FlowDescriptor} {g : FlowGeneratorState} {d : DcqcnGenerator}

private theorem live_tail (src : Source v f g d) (ps : Table) (seen final : Live) (i : Usize)
    (run : inventory.live_dcqcn_cnp_flows_loop imageOps read insert v ps.len ps seen i = ok final) :
    final f.id = (seen f.id || (ps.val.drop i.val).any (opportunity v f)) := by
  rw [inventory.live_dcqcn_cnp_flows_loop.eq_def] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop =>
    simp [← ok.injEq.mp run, List.drop_eq_nil_of_le (le_of_not_gt stop)]
  case isTrue hi =>
    have get : read.call ps i = ok ps.val[i.val] := at_index (List.getElem?_eq_getElem hi)
    obtain ⟨j, inc, val⟩ := increment i (hi.trans_le ps.length_ineq)
    rw [get, bind_ok] at run
    obtain ⟨b, test, run⟩ := bound run
    let p := ps.val[i.val]
    let next : Live := fun id => seen id || (b && p.flow == id)
    have step : inventory.live_dcqcn_cnp_flows_loop imageOps read insert v ps.len ps next j =
        ok final := by
      cases b <;> simpa [inc, insert, next, p] using run
    have h := live_tail src ps next final j step
    rw [List.drop_eq_getElem_cons hi, List.any_cons, h, val, ← Bool.or_assoc]
    have same : (b && p.flow == f.id) = opportunity v f p := by
      by_cases own : p.flow = f.id
      · have eq : b = opportunity v f p := ok.injEq.mp (test.symm.trans (possible src p own))
        simp [eq, own]
      · have off : (p.flow == f.id) = false := Bool.eq_false_iff.mpr (fun h => own (beq_iff_eq.mp h))
        simp [opportunity, off]
    exact congrArg (fun x => (seen f.id || x) || _) same
termination_by ps.val.length - i.val
decreasing_by omega

/-- Both reverse-delay and frame validation build this same set. Its
membership at a DCQCN flow is exactly the H2b predicate. -/
theorem live_flows (src : Source v f g d) (ps : Table) (final : Live)
    (run : inventory.live_dcqcn_cnp_flows imageOps read insert v ps.len ps
      (fun _ => false) = ok final) :
    final f.id = (v.inventory ps.val).live f := by
  change final f.id = ps.val.any (opportunity v f)
  simpa using
    live_tail src ps (fun _ => false) final 0#usize run

/-- With no more sends, a resident which can arrive marked still
activates the reverse path and reserves a full CNP frame. -/
theorem reverse_frame {T : Type} (ops : validate.pfc.forecast.Transport T) (t : T)
    (src : Source v f g d) (ps : Table) (final : Live)
    (run : inventory.live_dcqcn_cnp_flows imageOps read insert v ps.len ps
      (fun _ => false) = ok final)
    (lookup : ops.can_mark t g.flow = ok (final g.flow))
    {p : PacketDescriptor} (member : p ∈ ps.val) (flow : p.flow = f.id)
    (data : p.kind = .Data) (ce : Marked (v.inventory ps.val) f p) :
    final f.id = true ∧
    validate.pfc.forecast.sizes ops t f g 0#u64 = ok (0#u64, d.cnp_size_bytes) ∧
      validate.packet_route f (.DcqcnCnp ⟨p.id⟩) = ok (alloc.vec.Vec.deref f.reverse_route) := by
  have live := live_flows src ps final run
  have field : final g.flow = (v.inventory ps.val).live f := src.owner ▸ live
  rw [field] at lookup
  exact ⟨live.trans (live_of_marked member flow data ce),
    resident_reply ops t src.kind src.owner lookup member flow data ce⟩

end DcqcnProof.Scan
