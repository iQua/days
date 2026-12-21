import Proof.Recursive.Groups

/-!
Admission on the eight-host star, including the raw unfilled layout, and
the three intervening timer expansions on the actual host permutations.
-/

namespace RecursiveGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec RecursiveCompiler CollectiveProof
open DependencySpec (Group EntryWaits)
open CollectiveWitness (vec w64 w32 usize_ge)
open RecursiveWitness (xs globalProfile shardProfile gatherProfile)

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
  host_count _ := ok (w64 8)
  hosts _ := ok (vec (xs.map w64))
  is_host _ x := ok (decide (x.val ∈ xs))
  distinct _ s := ok (decide (ulist s.val).Nodup)

private theorem ordered_perm (s : Slice U64) : (ulist (ordered s).val).Perm (ulist s.val) := by
  simpa [ordered,ulist] using (List.mergeSort_perm s.val
    (fun a b => decide (a.val ≤ b.val))).map (fun x => x.val)

theorem tools_ok : ToolsOk tools () xs := by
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

theorem answers : ToolsAnswer tools () xs := by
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

def Declared (p : Profile) (key : Key) (k : U32) (v : RecursiveProof.Slots) (S : U64) : Prop :=
  let raw := { key with shape := some (.Recursive k (alloc.vec.Vec.new _)) }
  scenario.compile.admission.endpoints key.algorithm key.flow_count
    (some key.sources.slice) none false = ok (.Ok ()) ∧
  scenario.compile.admission.key (key.algorithm, key.flow_count) (key.sources, key.sinks)
    key.priority key.traffic = ok (.Ok ⟨0#u32,key.algorithm,key.flow_count,key.sources,
      key.sinks,key.priority,key.traffic,none,none,none,.EqualRemainderLast⟩) ∧
  RustRecursive.recursive.depth key.flow_count S (p.op == .allReduce) = ok (some k) ∧
  scenario.compile.admission.participants tools raw () = ok (.Ok (),raw) ∧
  RustRecursive.recursive.slots (UScalar.cast .U32 key.flow_count) = ok v

private theorem declaration {p : Profile} {key : Key} {k : U32} {v : RecursiveProof.Slots}
    (h : Shape p key k v) {S : U64} (hs : key.traffic.termination = .Bytes S)
    (ht : S.val = p.total) (snk : key.sinks.val = [])
    (legal : Sources.Legal xs key.flow_count.val (some (ulist key.sources.val)) none) :
    Declared p key k v S := by
  let raw := { key with shape := some (.Recursive k (alloc.vec.Vec.new _)) }
  have other : (algOf key.algorithm).standard = false := by rw [h.op]; exact source_only p.op
  have pos : 1 ≤ raw.flow_count.val := by
    change 1 ≤ key.flow_count.val
    rw [h.ranks]; exact ((fits_iff p).mp h.fits).1
  have bound : raw.flow_count.val ≤ 2^31 := h.ranks.le.trans (rank_limit h.fits)
  obtain ⟨endpoints,x,run,_⟩ := (Sources.participants_iff tools_ok answers raw other pos bound
    (some key.sources.slice) none rfl (by simp [raw,ulist,snk,listOf])).mpr legal
  have ne : raw.sources.val ≠ [] := by
    intro empty
    have len : (ulist raw.sources.val).length = raw.flow_count.val := legal.2.1
    simp [empty,ulist] at len; omega
  have eq := ((participants_inv tools () _ tools_ok raw x pos run).2 ne).1
  obtain ⟨depth,fill⟩ := h.calls ht
  exact ⟨endpoints, (Sources.key_iff other _ _ _ _ _ _).mpr ⟨S,hs,rfl⟩,
    depth, by rwa [eq] at run, fill⟩

theorem global_declared : Declared globalProfile globalKey (w32 3) slots (w64 8000) :=
  declaration global_shape rfl rfl rfl (by unfold Sources.Legal; decide +kernel)

theorem shard_declared : Declared shardProfile shardKey (w32 3) slots (w64 4008) :=
  declaration shard_shape rfl rfl rfl (by unfold Sources.Legal; decide +kernel)

theorem gather_declared : Declared gatherProfile gatherKey (w32 3) slots (w64 4008) :=
  declaration gather_shape rfl rfl rfl (by unfold Sources.Legal; decide +kernel)

def timer (q : Group) (ns : Nat) : scenario.compile.ComputeKey :=
  ⟨q.name, vec (q.hosts.map w64), w64 ns, DependencyWitness.afterOf q.after⟩

def Computed (q : Group) (ns : Nat) (before after : alloc.vec.Vec Flow) : Prop :=
  ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
    (∀ r < q.hosts.length, Out ordOf (entryModel P depth q q.hosts[r]!) (ent r) ∧
      EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
        (entryModel P depth q q.hosts[r]!).2 (isum (entryModel P depth q q.hosts[r]!).2)) ∧
    scenario.compile.entries.compute table before P (timer q ns) (ordOf q.name) = ok (.Ok after) ∧
    ComputeRuns (timer q ns) (ordOf q.name) (u32 q.hosts.length) ent 0 before.val (.Ok after.val)

private theorem complete {ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow}
    {ck : scenario.compile.ComputeKey}
    {id : U64} {n : U32} {i : Nat} {xs : List Flow} {res}
    (run : ComputeRuns ck id n ent i xs res)
    (succ : ∀ r < ck.hosts.val.length, ∃ w, ent r = .Ok w) :
    ∃ ys, res = .Ok ys ∧ ys.length = xs.length + (ck.hosts.val.length - i) := by
  induction run with
  | done h => exact ⟨_, rfl, by omega⟩
  | err hr he =>
    obtain ⟨w, hw⟩ := succ _ hr
    rw [he] at hw; cases hw
  | step hr _ _ ih =>
    obtain ⟨ys, hy, len⟩ := ih
    exact ⟨ys, hy, by simp only [List.length_append, List.length_singleton] at len; omega⟩

theorem compute {q : Group} (mem : q ∈ [beginGroup,middleGroup,outGroup]) (ns : Nat)
    (before : alloc.vec.Vec Flow) (cap : before.val.length ≤ 112) :
    ∃ after, Computed q ns before after ∧ after.val.length = before.val.length + 8 := by
  have hp : q ∈ P := by simp [P] at mem ⊢; grind
  have eq : ulist (timer q ns).hosts.val = q.hosts ∧ afterNamesOf (timer q ns).after = q.after ∧
      q.hosts.Nodup ∧ q.hosts.length = 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide,rfl⟩
  obtain ⟨hostEq, afterEq, nd, len⟩ := eq
  have hq : q ∈ P ++ [gatherGroup] := List.mem_append_left _ hp
  have := usize_ge
  obtain ⟨ent,out,res,run,h⟩ := compute_spec groups_ok plan_ok inj q (follows _ hp) nd
    (by omega) (timer q ns) hostEq afterEq (ordOf q.name) before (by omega)
    (fun r hr => ⟨(bounds hq r hr).1,(bounds hq r hr).2.1⟩)
  have nh : (timer q ns).hosts.val.length = q.hosts.length := by rw [← hostEq]; simp [ulist]
  obtain ⟨ys,hy,yn⟩ := complete h (by
    intro r hr
    rw [nh] at hr
    have := (bounds hq r hr).2.2
    obtain ⟨w,hw,_⟩ := (out _ hr).1.1 (by scalar_tac)
    exact ⟨w,hw⟩)
  cases res with
  | Err => cases hy
  | Ok after =>
    cases core.result.Result.Ok.inj hy
    exact ⟨after, ⟨ent,out,run,h⟩, by simpa [nh,len] using yn⟩

end RecursiveGroups
