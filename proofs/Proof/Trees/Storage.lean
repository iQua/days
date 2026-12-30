import Proof.Trees.Records
import Proof.Trees.Import

/-! The dense join-table cursor traverses precisely the runs emitted by
the compiler. Local and inbound cursors compose in flow order. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof

/-- Inline predecessors have no backing run. The validator advances its
cursor only for a join, using the extracted check on the two stored words. -/
def Scanned (p : days_executor.image.StagePredecessors) (start stop : Nat) : Prop :=
  match p with
  | .Join first count => ∃ cursor next : U64, cursor.val = start ∧ next.val = stop ∧
      RustTrees.validate.trees.advance first count cursor = ok (some next)
  | _ => start = stop

theorem scanned_iff (first count : U32) (start stop : Nat) :
    Scanned (.Join first count) start stop ↔
      first.val = start ∧ 2 ≤ count.val ∧ stop = start + count.val := by
  constructor
  · rintro ⟨cur, next, rfl, rfl, h⟩
    exact (advance_iff ..).mp h
  · rintro ⟨rfl,h,rfl⟩
    refine ⟨UScalar.ofNatCore first.val (by scalar_tac),
      UScalar.ofNatCore (first.val + count.val) (by scalar_tac), rfl, rfl, ?_⟩
    exact (advance_iff ..).mpr ⟨rfl,h,rfl⟩

theorem stored_scans {ids xs ys : List Nat} {dep : days_executor.image.StagePredecessors}
    (h : FlowSpec.Stored ids xs (predOf dep) ys) :
    Scanned dep xs.length ys.length := by
  obtain ⟨s,_,hh⟩ := h
  match s with
  | [] | [_] =>
    cases dep <;> simp [predOf] at hh
    simp [Scanned, hh]
  | a :: b :: rest =>
    cases dep <;> simp [predOf] at hh
    rw [scanned_iff]
    simp_all [List.length_append]

theorem stored_cursors {idf : SKey → Nat} {p : TreeSpec.Profile} {stamp : Stamp}
    {e : TreeSpec.Edge} {w : Waits} {j out : JoinTable}
    {ident : days_executor.image.CollectiveStageIdentity}
    {deps : days_executor.image.StageDependencies}
    (h : Stored idf p stamp e w j out ident deps) :
    ∃ mid, Scanned deps.local j.val.length mid ∧
      Scanned deps.inbound mid out.val.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mid,ha,hb⟩ := h
  exact ⟨mid.length, by simpa [fvals] using stored_scans ha,
    by simpa [fvals] using stored_scans hb⟩

/-- The two extractions see one Rust stage identity. Each enum below is
shared by the checked type linker, and the integer fields are copied exactly. -/
def forImport (s : days_executor.image.CollectiveStageIdentity) :
    RustTrees.image.CollectiveStageIdentity :=
  { collective_id := s.collective_id, algorithm := s.algorithm, channel := s.channel
    group_size := s.group_size, declared_total_bytes := s.declared_total_bytes
    rank := s.rank, phase := s.phase, step := s.step
    chunk_policy := s.chunk_policy, channel_policy := s.channel_policy
    chunk_offset_bytes := s.chunk_offset_bytes, chunk_bytes := s.chunk_bytes
    rendezvous := s.rendezvous.map fun tag =>
      { task := tag.task, slots := tag.slots, consumes := tag.consumes
        connection := tag.connection, chunk := tag.chunk } }

open TreeSpec RustTrees
variable {idf : SKey → Nat} {p : Profile} {stamp : Stamp} {e : Edge} {w : Waits}
    {j out : JoinTable} {ident : days_executor.image.CollectiveStageIdentity}
    {deps : days_executor.image.StageDependencies} {channels : U32}

/-- Every stored identity passes the stage check on the same rank and
locality tables. The importer recovers the originating edge and its
precise join condition without using the original declaration. -/
theorem stored_import (hv : p.Valid) (hf : p.fits = true) (he : e ∈ edges p)
    (h : Stored idf p stamp e w j out ident deps)
    (hc : channels.val = p.channels)
    {pair : alloc.vec.Vec trees.Branch} {hosts : Slice (Option event.NodeId)}
    {mask : Slice Bool} {hostAt : Nat → U64} (idx : ImportIndex p pair hosts mask hostAt) :
    let s := forImport ident
    RowBounds p s channels ∧ importedEdge p s = e ∧
      ∃ row, validate.trees.row s channels pair.slice hosts mask (hostAt (e.target p))
        (decide (e.child ∉ p.heads)) = ok (some row) ∧ ImportedRow p e row ∧
        ∀ count external, validate.trees.join row.branch s.rank row.down count external =
          ok (decide (count.val = (e.waits p).length ∧ (e.entry p = true ∨ external = false))) := by
  obtain ⟨_,_,k,n,t,r,ph,st,_,_,off,bts,_⟩ := h
  let s := forImport ident
  have b : RowBounds p s channels := ⟨n,t,hc, k.symm ▸ (mem_edges.mp he).1,
    r.symm ▸ (endpoints hv he).1, st.symm ▸ (step_bounds hv he).1,
    st.symm ▸ (step_bounds hv he).2.1⟩
  have hm : RowMatches p hostAt s (hostAt (e.target p)) (decide (e.child ∉ p.heads)) e := by
    refine ⟨he, ?_, k, r, st, rfl, rfl, Prod.ext off bts⟩
    change ident.phase = phaseFor e.down
    rw [ph, DependencySpec.treePosition]
    cases e.down <;> rfl
  have hd := hm.decoded hv
  obtain ⟨x, hx, no, _⟩ := row_refines hv hf b idx (hostAt (e.target p)) (decide (e.child ∉ p.heads))
  refine ⟨b, hd, ?_⟩
  cases x with
  | none => exact False.elim (no.mp rfl ⟨e,hm⟩)
  | some row =>
    have hr := (imported_row hv hf b idx hx).2
    rw [hd] at hr
    refine ⟨row, hx, hr, fun count external => ?_⟩
    rw [hr.down]
    exact join_refines hv hf e row.branch s.rank count external hm.rank hr.parent hr.children

end TreeProof
