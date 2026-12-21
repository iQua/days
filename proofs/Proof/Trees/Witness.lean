import Proof.Trees.Inputs
import Proof.Trees.Timers
import Proof.Trees.Ids

/-! The compiler calls for the two declarations and the two compute groups,
threading the actual growing flow vector. The check in CheckTrees.lean compares
the whole independent ordered observation, including the entry and exit joins. -/

namespace TreeWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof TreeProof TreeGroups
open CollectiveWitness (w32 w64 usize_ge)

def captured : Capture :=
  observe odd even named.hosts anon.hosts finish.hosts start.hosts

def Compiled : Prop :=
  ∃ f g t u,
    Built ids (fun k => (idOf k).val) named odd oddKey (w64 2001) (w64 0)
      (alloc.vec.Vec.new Flow) f ∧
    Built ids (fun k => (idOf k).val) anon even evenKey (w64 4007) (w64 1) f g ∧
    Computed finish 1000 g t ∧ Computed start 2000 t u ∧
    f.val.length = 16 ∧ g.val.length = 40 ∧ t.val.length = 45 ∧ u.val.length = 50

theorem compiled : Compiled := by
  have a : (edges odd).length = 16 := by rw [edges_length odd_shape.valid]; rfl
  have b : (edges even).length = 24 := by rw [edges_length even_shape.valid]; rfl
  let empty := alloc.vec.Vec.new Flow
  have zero : empty.val.length = 0 := rfl
  have := usize_ge
  obtain ⟨f, hf, nf⟩ := build (by simp) named_follows (by decide) rfl odd_ok odd_shape
    rfl rfl (by decide +kernel) odd_room (w64 0) named_lookup ids_ok
    named_entries_known odd_known empty (by omega)
  obtain ⟨g, hg, ng⟩ := build (by simp) anon_follows (by decide) rfl even_ok even_shape
    rfl rfl (by decide +kernel) even_room (w64 1) anon_lookup ids_ok
    anon_entries_known even_known f (by omega)
  obtain ⟨t, ht, nt⟩ := compute (q := finish) (by simp) 1000 g (by omega)
  obtain ⟨u, hu, nu⟩ := compute (q := start) (by simp) 2000 t (by omega)
  exact ⟨f,g,t,u,hf,hg,ht,hu,by omega,by omega,by omega,by omega⟩

structure Realized (x : Capture) : Prop where
  exactRows : x = observe odd even named.hosts anon.hosts finish.hosts start.hosts
  size : x.rows.length = 50
  declaredFirst : Declared oddKey (w32 2) (w64 2001)
  declaredSecond : Declared evenKey (w32 4) (w64 4007)
  first : Placed odd oddKey oddBranches
  second : Placed even evenKey evenBranches
  groups : GroupsOk table P P ordOf
  order : canonical.map (fun k => (idOf k).val) = List.range 50
  runs : Compiled

theorem applies : Realized captured := by
  refine ⟨rfl, ?_, odd_declared, even_declared, odd_placed, even_placed, groups_ok, ids_order, compiled⟩
  rw [captured, observe_length, edges_length odd_shape.valid, edges_length even_shape.valid]
  rfl

end TreeWitness
