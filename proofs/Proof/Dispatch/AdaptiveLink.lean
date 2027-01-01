import Proof.Dispatch.AdaptiveEgress
import Proof.Dispatch.AdaptiveCourse

/-! # Locating the chosen link in the packet's current path

The queue search starts with the link on which the packet will
leave this LP. The end of either route is a host. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime Completion
open SprayProof (decodedLinks)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {n : image.NodeDescriptor}
    {x : Rust} {d : image.PacketDescriptor} {out : Option event.LinkId}

private theorem leaves {path : Slice event.LinkId} {n dest : event.NodeId} {id : event.FlowId}
    (ids : Numbered im) (other : dest ≠ n)
    (run : (do
      let r ← scalar.route_position im.links.deref path n
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue j =>
        if j < Slice.len path then
          let l ← Slice.index_usize path j
          ok (.Ok (some l))
        else
          let same ← event.NodeId.Insts.CoreCmpPartialEqNodeId.eq dest n
          if same then ok (.Ok none) else ok (.Err (.FlowRouteMiss id n))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option event.LinkId) (core.convert.FromSame scalar.ExecutionError) residual) =
      ok (core.result.Result.Ok (E := scalar.ExecutionError) out)) :
    ∃ l, ∃ i : Nat, out = some l ∧ path.val[i]? = some l ∧ Route.sourceOf im.links.deref l = n := by
  obtain ⟨r, found, run⟩ := bound run
  cases r with
  | Err _ => stopped run
  | Ok j =>
  kept run
  dsimp only at run
  split at run
  · rename_i inside
    obtain ⟨l, at', run⟩ := bound run
    cases same run
    obtain ⟨k, here, named⟩ := source ids found inside
    cases (Route.slice_at at').symm.trans here
    exact ⟨_, j.val, rfl, here, named⟩
  · obtain ⟨b, cmp, run⟩ := bound run
    cases b
    · cases same run
    · exact (other (of_decide_eq_true (same cmp))).elim

def road (d : image.PacketDescriptor) (f : image.FlowDescriptor) : Option spray.DecodedPath → List event.LinkId
  | some p => decodedLinks p
  | none => if HostArm.forward d.kind then f.route.val else f.reverse_route.val

theorem Point.link (p : Point im plan n) (joining : Start.Joining im) (ids : Numbered im)
    (net : x.image = im) (run : x.packet_egress_link d n.id = ok (.Ok out)) :
    ∃ f way l, ∃ i : Nat, f ∈ im.flows.val ∧ f.id = d.flow ∧ HostArm.decodes true x d = ok way ∧
      out = some l ∧ (road d f way)[i]? = some l ∧ Route.sourceOf im.links.deref l = n.id := by
  subst im
  unfold scalar.TransitionState.packet_egress_link at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err _ => stopped run
  | Ok f =>
  kept run
  obtain ⟨mem, named⟩ := Wiring.flow_known (HostArm.flow_found look)
  rw [AdaptiveProof.viewVec] at mem
  obtain ⟨src, dst⟩ := joining.hosts f mem
  have off {id : event.NodeId} (host : ∃ m ∈ x.image.nodes.val, m.id = id ∧ m.kind = .Host) : id ≠ n.id := by
    obtain ⟨m, mem, rfl, kind⟩ := host
    intro eq
    have same := p.placing.at' mem
    rw [eq, p.placing.at' p.member] at same
    cases same
    cases kind.symm.trans p.switch
  simp only [p.checked.present] at run
  obtain ⟨way, decoded, run⟩ := bound run
  suffices result : ∃ l, ∃ i : Nat, out = some l ∧ (road d f way)[i]? = some l ∧ Route.sourceOf x.image.links.deref l = n.id by
    obtain ⟨l, i, facts⟩ := result
    exact ⟨_, _, l, i, mem, named, decoded, facts⟩
  have whole : ∀ {path : alloc.vec.Vec event.LinkId} {route : Slice event.LinkId},
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice event.LinkId) path () = ok route →
      route.val = path.val := by
    intro path route read
    simp [alloc.vec.Vec.index] at read
    rw [← read]; rfl
  cases way with
  | none =>
    simp only [HostArm.travels_forward, bind_ok, road] at run ⊢
    cases forward : HostArm.forward d.kind <;> simp only [forward, Bool.false_eq_true, ↓reduceIte] at run ⊢
    · obtain ⟨route, cut, run⟩ := bound run
      rw [← whole cut]
      exact leaves ids (off src) run
    · obtain ⟨route, cut, run⟩ := bound run
      rw [← whole cut]
      exact leaves ids (off dst) run
  | some path =>
    have part : ∀ {route : Slice event.LinkId},
        core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice event.LinkId))
          path.links { «end» := UScalar.cast .Usize path.len } = ok route → route.val = decodedLinks path := by
      intro route cut
      change (if (UScalar.cast .Usize path.len).val ≤ path.links.to_slice.length then
        ok (Slice.from (path.links.to_slice.val.slice 0 (UScalar.cast .Usize path.len).val) _) else fail .panic) =
          ok route at cut
      split at cut
      · cases same cut; simp [List.slice, Array.to_slice, Slice.from_val, decodedLinks]
      · simp at cut
    simp only [HostArm.travels_forward, bind_ok, road, lift] at run ⊢
    split at run
    · obtain ⟨route, cut, run⟩ := bound run
      rw [← part cut]
      exact leaves ids (off dst) run
    · obtain ⟨route, cut, run⟩ := bound run
      rw [← part cut]
      exact leaves ids (off src) run

end DispatchProof.AdaptiveArm
