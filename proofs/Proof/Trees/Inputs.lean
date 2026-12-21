import Proof.Trees.Groups
import Proof.Trees.Declaration

/-! Admission uses the host set of the five-host star. Check the word limits,
endpoint and traffic constructors, and the exact lists sent to placement. -/

namespace TreeWitness
open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof TreeProof TreeGroups
open CollectiveWitness (vec w64 w32)

private def ordered (s : Slice U64) : alloc.vec.Vec U64 :=
  alloc.vec.Vec.from (s.val.mergeSort (fun a b => decide (a.val ≤ b.val)))
    (by rw [List.length_mergeSort]; exact s.property)

def tools : scenario.compile.admission.Tools Unit where
  sorted _ s := ok (ordered s)
  seeded _ sd n total := ok (match SeededSpec.admission (paramsOf sd) n.val total.val with
    | some .experts => .Err .Experts
    | some .choices => .Err .Choices
    | some .size => .Err .Size
    | none => .Ok ())
  host_count _ := ok (w64 5)
  hosts _ := ok (vec (start.hosts.map w64))
  is_host _ x := ok (decide (x.val ∈ start.hosts))
  distinct _ s := ok (decide (ulist s.val).Nodup)

private theorem ordered_perm (s : Slice U64) : (ulist (ordered s).val).Perm (ulist s.val) := by
  simpa [ordered,ulist] using (List.mergeSort_perm s.val
    (fun a b => decide (a.val ≤ b.val))).map (fun x => x.val)

theorem tools_ok : ToolsOk tools () start.hosts := by
  constructor
  · intro s v hv
    cases Result.ok_injective hv; exact ordered_perm s
  · intro sd n t h
    cases eq : SeededSpec.admission (paramsOf sd) n.val t.val with
    | none => rfl
    | some x => cases x <;> simp [tools,eq] at h
  · intro c hc; cases Result.ok_injective hc; rfl
  · intro v hv; cases Result.ok_injective hv; rfl
  · intro x b hb; cases Result.ok_injective hb; exact decide_eq_true_eq.to_iff
  · intro s b hb; cases Result.ok_injective hb; exact decide_eq_true_eq.to_iff
  · decide

theorem answers : ToolsAnswer tools () start.hosts := by
  constructor
  · intro s
    refine ⟨ordered s,rfl,ordered_perm s,?_⟩
    unfold ulist
    rw [List.pairwise_map]
    simpa [ordered] using List.pairwise_mergeSort
      (le := fun a b : U64 => decide (a.val ≤ b.val))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) s.val
  · intro sd n t h; simp [tools,h]
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩
  · intro _; exact ⟨_, rfl, decide_eq_true_eq.to_iff⟩
  · intro _; exact ⟨_, rfl, decide_eq_true_eq.to_iff⟩

def Declared (key : Key) (c : U32) (S : U64) : Prop :=
  let raw := { key with shape := some (.Trees c (alloc.vec.Vec.new _)) }
  scenario.compile.admission.endpoints .TreeAllReduce key.flow_count
    (some key.sources.slice) none false = ok (.Ok ()) ∧
  scenario.compile.admission.key (.TreeAllReduce, key.flow_count) (key.sources, key.sinks)
    key.priority key.traffic = ok (.Ok ⟨0#u32,.TreeAllReduce,key.flow_count,key.sources,
      key.sinks,key.priority,key.traffic,none,none,none,.EqualRemainderLast⟩) ∧
  RustTrees.trees.fits key.flow_count c S = ok true ∧
  scenario.compile.admission.participants tools raw () = ok (.Ok (),raw)

private theorem declaration {p : Profile} {key : Key} {c : U32} {bs : alloc.vec.Vec Branch}
    (h : Shape p key c bs) {S : U64} (hs : key.traffic.termination = .Bytes S)
    (ht : S.val = p.total) (snk : key.sinks.val = [])
    (legal : Legal start.hosts key.flow_count.val (some (ulist key.sources.val)) none) :
    Declared key c S := by
  let raw := { key with shape := some (.Trees c (alloc.vec.Vec.new _)) }
  have fits : RustTrees.trees.fits key.flow_count c S = ok true := by
    rw [fits_refines _ _ _ p.heads, h.ranks, h.channels, ht]
    exact congrArg ok h.fits
  obtain ⟨endpoints, x, run, _⟩ := (participants_iff tools_ok answers raw c S fits
    (some key.sources.slice) none rfl (by simp [raw,ulist,snk,listOf])).mpr legal
  have pos : 1 ≤ raw.flow_count.val := by
    change 1 ≤ key.flow_count.val
    rw [h.ranks]; exact Nat.le_trans (by decide) (bounds h.fits).1
  have ne : raw.sources.val ≠ [] := by
    intro empty
    have len : (ulist raw.sources.val).length = raw.flow_count.val := legal.2.1
    simp [empty,ulist] at len; omega
  have eq := ((participants_inv tools () _ tools_ok raw x pos run).2 ne).1
  exact ⟨endpoints,(key_iff _ _ _ _ _ _).mpr ⟨S,hs,rfl⟩,fits,by rwa [eq] at run⟩

theorem odd_declared : Declared oddKey (w32 2) (w64 2001) :=
  declaration odd_shape rfl rfl rfl (by unfold Legal Sources.Legal; decide +kernel)

theorem even_declared : Declared evenKey (w32 4) (w64 4007) :=
  declaration even_shape rfl rfl rfl (by unfold Legal Sources.Legal; decide +kernel)

end TreeWitness
