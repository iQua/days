import Proof.Endpoints.StructuralTypes
import Proof.Endpoints.SortModel

/-! A single mathematical witness for the two grid ordering contracts. -/
namespace EndpointProof.Model

open Aeneas Aeneas.Std Result alloc.vec
open RustEndpoints.topos.build RustEndpoints.topos.build.grid

private theorem switches (entries : Slice HostAttachment) :
    ∃ grid : Vec HostAttachment, ((attachments entries.val).map Prod.snd).Nodup →
      GridSpec.Ranked (attachments entries.val) (attachments grid.val) := by
  obtain ⟨xs, perm, order⟩ := SortModel.slice entries
    (fun a b => a.switch_id.val < b.switch_id.val ∨
      a.switch_id.val = b.switch_id.val ∧ a.host_id.val ≤ b.host_id.val)
    (by intros; omega) (by intros; omega)
  refine ⟨⟨xs⟩, fun unique => ?_⟩
  have ranked : (attachments xs.val).Perm (attachments entries.val) :=
    perm.map fun (a : HostAttachment) => (a.switch_id.val, a.host_id.val)
  have distinct := (ranked.map Prod.snd).nodup_iff.mpr unique
  simp only [attachments, List.nodup_iff_pairwise_ne, List.pairwise_map] at distinct
  refine ⟨ranked, List.pairwise_map.mpr ?_⟩
  apply (order.and distinct).imp
  intro a b h
  dsimp
  omega

private theorem positions (grid : Slice HostAttachment) :
    ∃ out : Vec Usize, ((attachments grid.val).map Prod.snd).Nodup →
      (names out.val).Perm (List.range grid.length) ∧
      ((names out.val).map (hostAt (attachments grid.val))).Pairwise (· < ·) := by
  let host := hostAt (attachments grid.val)
  obtain ⟨indices, perm, order⟩ := SortModel.ordered (List.range grid.length)
    (fun a b => host a ≤ host b) (fun _ _ _ => Nat.le_trans) (fun _ _ => Nat.le_total _ _)
  let index (i : {n // n ∈ indices}) := Usize.ofNatCore i.val (by
    have lt := List.mem_range.mp (perm.mem_iff.mp i.property)
    scalar_tac)
  have bound : (indices.attach.map index).length ≤ Usize.max := by
    rw [List.length_map, List.length_attach, perm.length_eq, List.length_range]
    scalar_tac
  have values : names (indices.attach.map index) = indices := by
    rw [names, List.map_map]
    exact List.attach_map_subtype_val indices
  refine ⟨Vec.from _ bound, fun unique => ?_⟩
  rw [Vec.from_val, values]
  have all : (List.range grid.length).map host = (attachments grid.val).map Prod.snd := by
    apply List.ext_getElem (by simp [attachments])
    intro i _ hj
    unfold host
    rw [List.getElem_map, List.getElem_range, hostAt, List.getElem?_eq_getElem hj]
    rfl
  have distinct := (perm.map host).nodup_iff.mpr (all ▸ unique)
  refine ⟨perm, ?_⟩
  have weak : (indices.map host).Pairwise (· ≤ ·) := List.pairwise_map.mpr order
  exact (weak.and (List.nodup_iff_pairwise_ne.mp distinct)).imp
    fun h => Nat.lt_of_le_of_ne h.1 h.2

noncomputable def sort : GridSort Unit where
  by_switch _ entries := ok (switches entries).choose
  by_host _ grid := ok (positions grid).choose

theorem valid : GridOrder sort () where
  switches entries unique := ⟨_, rfl, (switches entries).choose_spec unique⟩
  hosts grid unique := ⟨_, rfl, (positions grid).choose_spec unique⟩

end EndpointProof.Model
