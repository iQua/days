import Proof.Endpoints.FlowTables

namespace FlowProof

open Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets EndpointProof KeyProof FlowSpec

variable {T : Type} {ops : Tables T} {tables : T} {rs : List RoceTrafficKey}

private theorem numbered_keys (history keys : List ExplicitKey) :
    (numbered history keys).map Prod.fst = keys := by
  induction keys generalizing history <;> simp [numbered, *]

private theorem Missing.after_attached {ids : List Nat} {k : ExplicitKey} {ks : List ExplicitKey}
    {e : FlowError} (tail : Missing ids ks e) (ok : Attached ids k) : Missing ids (k :: ks) e := by
  obtain ⟨before, bad, after, x, y, rfl, attached, missing, error⟩ := tail
  exact ⟨k :: before, bad, after, x, y, rfl, List.forall_mem_cons.mpr ⟨ok, attached⟩,
    missing, error⟩

private def Outcome (rs : List RoceTrafficKey) (ids : List Nat) (start : Vec FlowInput)
    (todo : List (ExplicitKey × Nat)) : core.result.Result (Vec FlowInput) FlowError → Prop
  | .Ok finish => (∀ k ∈ todo.map Prod.fst, Attached ids k) ∧
      Writes rs start finish (todo.map fun (k, d) => .explicit k d)
  | .Err e => Missing ids (todo.map Prod.fst) e

/-- The vector length indexes the next declaration. Every successful push
advances that index once, regardless of the requested initial capacity. -/
private theorem explicit_loop (lib : Library ops tables) (canon : Canonical rs)
    (hosts : Slice Usize) (sorted : (names hosts.val).Pairwise (· < ·))
    (keys : Slice ExplicitFlowKey) (flows : Vec FlowInput) (prev : U64)
    {todo : List (ExplicitKey × Nat)}
    (cur : Cursor (explicitKey rs) keys.val flows.length prev todo) :
    ∃ result, explicit_flows_loop ops tables hosts keys flows prev = ok result ∧
      Outcome rs (names hosts.val) flows todo result := by
  rw [explicit_flows_loop.eq_def]
  simp only [UScalar.eq_equiv, Vec.len_val, Slice.len_val]
  by_cases done : flows.length = keys.length
  · rw [ite_eq_left done, cur.finished done]
    exact ⟨.Ok flows, rfl, by simp, Writes.empty⟩
  have idx : flows.length < keys.length := Nat.lt_of_le_of_ne cur.bound done
  have bound : flows.len.val < keys.length := by rw [Vec.len_val]; exact idx
  have read := read_at keys flows.len bound
  obtain ⟨k, d, rest, hit, ordinal, rfl, next⟩ :=
    explicit_next (keys := keys) (i := flows.len) canon cur bound
  let x := keys.val[flows.len.val]
  have resolved : explicitKey rs x = some k := hit
  have fields : x.source.val = k.source ∧ x.target.val = k.target := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact ⟨rfl, rfl⟩
  simp only [done, ↓reduceIte, read, bind_ok, lib.contains hosts sorted, decide_eq_true_eq]
  by_cases valid : Attached (names hosts.val) k
  · let row : FlowInput := ⟨.Explicit x d, x.source, x.target, x.priority, x.traffic, none, none⟩
    have space : flows.length < Usize.max := idx.trans_le keys.length_ineq
    obtain ⟨after, push, pa⟩ := Protocols.success (Vec.push_spec flows row space)
    have len : after.length = flows.length + 1 := by simp [pa]
    have step : Cursor (explicitKey rs) keys.val after.length d rest := by
      rw [len]
      exact next
    obtain ⟨result, run, tail⟩ := explicit_loop lib canon hosts sorted keys after d step
    refine ⟨result, ?_, ?_⟩
    · have src : x.source.val ∈ names hosts.val := fields.1.symm ▸ valid.1
      have dst : x.target.val ∈ names hosts.val := fields.2.symm ▸ valid.2
      rw [ite_eq_left src, ite_eq_left dst, ordinal, bind_ok, push, bind_ok]
      exact run
    · cases result with
      | Ok out =>
        obtain ⟨attached, written⟩ := tail
        have first : Writes rs flows after [.explicit k d.val] :=
          .single pa (.explicit d resolved)
        exact ⟨List.forall_mem_cons.mpr ⟨valid, attached⟩, first.append written⟩
      | Err e => exact Missing.after_attached tail valid
  · refine ⟨.Err (.MissingHost x.source x.target), ?_, [], k, rest.map Prod.fst,
      x.source, x.target, rfl, by simp, valid, rfl, fields⟩
    split
    · rename_i src
      split
      · rename_i dst
        exact (valid ⟨fields.1 ▸ src, fields.2 ▸ dst⟩).elim
      · rfl
    · rfl
termination_by keys.length - flows.length
decreasing_by omega

/-- All explicit rows in declaration order, or a failed reservation or the
first declaration with an endpoint outside the configured host set. -/
theorem explicit_refines (lib : Library ops tables) (canon : Canonical rs)
    (hosts : Slice Usize) (sorted : (names hosts.val).Pairwise (· < ·))
    (keys : Slice ExplicitFlowKey) (es : List ExplicitKey)
    (cur : Cursor (explicitKey rs) keys.val 0 0#u64 (numbered [] es)) (capacity : Usize) :
    (∃ flows, explicit_flows ops tables hosts keys capacity = ok (.Ok flows) ∧
      (∀ k ∈ es, Attached (names hosts.val) k) ∧
      Writes rs (Vec.new FlowInput) flows (explicitRows es)) ∨
    ∃ e, explicit_flows ops tables hosts keys capacity = ok (.Err e) ∧
      (Unavailable ops tables e ∨ Missing (names hosts.val) es e) := by
  rw [explicit_flows]
  rcases lib.reserve (Vec.new FlowInput) capacity with ⟨reserved, _⟩ | ⟨e, failed⟩
  · obtain ⟨result, run, done⟩ :=
      explicit_loop lib canon hosts sorted keys (Vec.new FlowInput) 0#u64 cur
    simp only [reserved, bind_ok]
    cases result with
    | Ok out =>
      simp only [Outcome, numbered_keys] at done
      exact .inl ⟨out, run, done⟩
    | Err e =>
      simp only [Outcome, numbered_keys] at done
      exact .inr ⟨e, run, .inr done⟩
  · exact .inr ⟨.Table e, by simp [failed], .inl (.table failed)⟩

end FlowProof
