import Proof.Endpoints.FlowInput
import Proof.Endpoints.Explicit
import Proof.Endpoints.FlowStream

namespace FlowProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets RustEndpoints.topos.build
  EndpointProof KeyProof FlowSpec

open RustEndpoints.topos.build.endpoints RustEndpoints.topos.build.grid

variable {T A State : Type} {ops : Tables T} {tables : T} {sort : GridSort A} {order : A}
  {draws : Draws State} {rs : List RoceTrafficKey}

/-- Errors in declaration order. The first two checks leave the initial
generator untouched. A later failure certifies the exact completed prefix. -/
def Refusal (ops : Tables T) (tables : T) (c : Calls State) (p : Population)
    (es : List ExplicitKey) (ks : List SetKey) (s t : State) (err : FlowError) : Prop :=
  (s = t ∧ (Unavailable ops tables err ∨ Missing p.hosts es err)) ∨
  ((∀ k ∈ es, Attached p.hosts k) ∧ ks ≠ [] ∧
    ((s = t ∧ p.hosts.length < 2 ∧ err = .Sample .TooFewHosts) ∨
      (2 ≤ p.hosts.length ∧ Stopped ops tables c p (numbered [] ks) s t err)))

def Verdict (ops : Tables T) (tables : T) (rs : List RoceTrafficKey)
    (c : Calls State) (p : Population) (explicit : List ExplicitKey) (sets : List SetKey)
    (s t : State) : core.result.Result (Vec FlowInput) FlowError → Prop
  | .Ok flows => ∃ rows, Assembly c p explicit sets s rows t ∧
      List.Forall₂ (Represents rs) flows.val rows
  | .Err err => ∃ es ks, Ordered ExplicitKey.words explicit es ∧ Ordered SetKey.words sets ks ∧
      Refusal ops tables c p es ks s t err

private theorem publish {p : Population} {c : Calls State} {es explicit : List ExplicitKey}
    {ks sets : List SetKey} {base out : Vec FlowInput} {rows : List Row} {s t : State}
    (ready : Configured p) (ex : Ordered ExplicitKey.words explicit es)
    (setsOrder : Ordered SetKey.words sets ks) (attached : ∀ k ∈ es, Attached p.hosts k)
    (two : sets ≠ [] → 2 ≤ p.hosts.length)
    (prefixRows : Writes rs (Vec.new FlowInput) base (explicitRows es))
    (stream : FlowSpec.Stream c p (numbered [] ks) s rows t) (suffixRows : Writes rs base out rows) :
    Verdict ops tables rs c p explicit sets s t (.Ok out) := by
  obtain ⟨all, eq, rel⟩ := prefixRows.append suffixRows
  have eq' : out.val = all := by
    simpa only [Vec.new, Vec.from_val, List.nil_append] using eq
  refine ⟨explicitRows es ++ rows, ⟨ready, ?_, two,
    ⟨es, ks, rows, ex, setsOrder, stream, rfl⟩⟩, eq'.symm ▸ rel⟩
  exact fun k h => attached k (ex.1.mem_iff.mpr h)

/-- Sort the declaration tables by the native comparisons, validate and publish
the explicit prefix, then expand all sets against one sorted population. -/
theorem assemble_refines (lib : Library ops tables) (sorting : GridOrder sort order)
    (vendor : DrawContract draws) (canon : Canonical rs)
    (a : HostAttachments) (valid : Admitted a)
    (explicit : Slice ExplicitFlowKey) (sets : Slice FlowSetKey)
    (es : List ExplicitKey) (ks : List SetKey)
    (readE : Decoded (explicitKey rs) explicit.val es)
    (readS : Decoded (setKey rs) sets.val ks) (s : State) :
    ∃ result ex sorted t ids, assemble ops sort draws tables order a explicit sets s =
        ok (result, ex, sorted, t) ∧ Configured (population a ids) ∧
      Verdict ops tables rs (calls draws) (population a ids) es ks s t result := by
  obtain ⟨ex, sortE, sameE, orderE⟩ := lib.explicit explicit
  obtain ⟨sorted, sortS, sameS, orderS⟩ := lib.sets sets
  obtain ⟨decls, exOrder, exCur⟩ := ordered_explicit canon readE sameE orderE
  obtain ⟨requests, reqOrder, reqCur⟩ := ordered_sets canon readS sameS orderS
  obtain ⟨copy, copied, same⟩ := Protocols.success
    (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize a.host_ids.deref (by intros; rfl))
  obtain ⟨ids, sortIds, perm, sortedIds⟩ := lib.hosts a.host_ids.deref
  rw [Vec.deref, Slice.from_val] at perm
  let hosts : Vec Usize := ⟨ids⟩
  have dh : hosts.deref = ids := by rw [Slice.eq_iff, Vec.deref, Slice.from_val]; rfl
  have ready : Configured (population a hosts.deref) := by
    rw [dh]
    exact configured valid ids perm sortedIds
  have length : sorted.length = ks.length := by
    have l := congrArg List.length (show sets.val.map (setKey rs) = ks.map some from readS)
    simp only [List.length_map] at l
    exact sameS.length_eq.trans l
  have pop : (population a hosts.deref).hosts.length = hosts.length := by
    simp only [population, names, List.length_map, Vec.deref, Slice.from_val, Vec.length]
  obtain ⟨cap, capacity, _⟩ := initial_capacity_refines ex.len sorted
  simp only [assemble, sortE, sortS, HostAttachments.impl.host_ids, bind_ok, copied,
    Vec.deref_mut, lift, uncurry, ← same, sortIds, capacity]
  rw [show (⟨ids⟩ : Vec Usize) = hosts by rfl]
  rcases explicit_refines lib canon hosts.deref ready.ordered ex decls exCur cap with
    ⟨base, run, attached, writes⟩ | ⟨err, run, why⟩
  · simp only [run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.slice.Slice.is_empty, decide_eq_true_eq]
    by_cases nil : sorted.length = 0
    · have empty := List.length_eq_zero_iff.mp (length.symm.trans nil)
      have r : requests = [] := List.length_eq_zero_iff.mp (reqOrder.1.length_eq.trans
        (length.symm.trans nil))
      subst requests
      exact ⟨.Ok base, ex, sorted, s, hosts.deref, by simp [nil], ready,
        publish ready exOrder reqOrder attached (fun h => (h empty).elim) writes .empty .empty⟩
    have nonempty : requests ≠ [] := by
      intro empty
      apply nil
      exact length.trans (reqOrder.1.length_eq.symm.trans (by simp [empty]))
    rw [ite_eq_right nil]
    by_cases few : hosts.len < 2#usize
    · exact ⟨.Err (.Sample .TooFewHosts), ex, sorted, s, hosts.deref, by simp [few], ready,
        decls, requests, exOrder, reqOrder, .inr ⟨attached, nonempty, .inl
          ⟨rfl, by rw [pop, ← Vec.len_val]; exact (UScalar.lt_equiv _ _).mp few, rfl⟩⟩⟩
    have two : 2 ≤ (population a hosts.deref).hosts.length := by
      rw [pop, ← Vec.len_val]
      exact Nat.ge_of_not_lt fun h => few ((UScalar.lt_equiv _ _).mpr h)
    obtain ⟨result, t, stream, outcome⟩ := stream_refines lib sorting vendor canon a hosts ready
      sorted (numbered [] requests) base s 0#usize 0#u64 reqCur
    refine ⟨result, ex, sorted, t, hosts.deref, ?_, ready, ?_⟩
    · simp only [few, ↓reduceIte, stream, bind_ok, uncurry]
    · cases result with
      | Ok out =>
        obtain ⟨rows, link, suffix⟩ := outcome
        exact publish ready exOrder reqOrder attached (fun _ => two) writes link suffix
      | Err err =>
        exact ⟨decls, requests, exOrder, reqOrder,
          .inr ⟨attached, nonempty, .inr ⟨two, outcome⟩⟩⟩
  · refine ⟨.Err err, ex, sorted, s, hosts.deref, ?_, ready, decls, requests,
      exOrder, reqOrder, .inl ⟨rfl, why⟩⟩
    simp only [run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

end FlowProof
