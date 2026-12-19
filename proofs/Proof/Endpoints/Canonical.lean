import Proof.Endpoints.Assembly
import Proof.Endpoints.Rank

namespace FlowProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets RustEndpoints.topos.build
  EndpointProof KeyProof FlowSpec

open RustEndpoints.topos.build.endpoints RustEndpoints.topos.build.grid

variable {T R A State : Type} {ops : Tables T} {tables : T} {sort : GridSort A} {order : A}
  {draws : Draws State} {ranks : roce_keys.TableOps R} {r : R}

private theorem resolved {α β : Type} {f : α → Option β} {xs : List α} {ks : List β}
    (h : Decoded f xs ks) : ∀ x ∈ xs, (f x).isSome := by
  intro x hx
  have mem : f x ∈ ks.map some := h ▸ List.mem_map_of_mem hx
  obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
  rw [← eq]
  rfl

/-- The actual rank construction and assembly compose on the declarations
before rewriting. This statement does not assume a sorted table, already
ordered keys, duplicate ordinals, sampled batches or an outcome. -/
theorem flow_sets_refine (ranking : RankProof.Library ranks r)
    (lib : Library ops tables) (sorting : GridOrder sort order) (vendor : DrawContract draws)
    (a : HostAttachments) (valid : Admitted a)
    (recorded : Vec RoceTrafficKey) (explicit : Slice ExplicitFlowKey)
    (sets : Slice FlowSetKey) (groups : Slice CollectiveKey)
    (es : List ExplicitKey) (ks : List SetKey)
    (readE : Decoded (explicitKey recorded.val) explicit.val es)
    (readS : Decoded (setKey recorded.val) sets.val ks)
    (readG : ∀ g ∈ groups.val, (traffic recorded.val g.traffic).isSome) (s : State) :
    ∃ table ex ss cs positions result ex' ss' t ids,
      roce_keys.canonical ranks r recorded explicit sets groups = ok (table, ex, ss, cs) ∧
      RankSpec.Ranking roceWords recorded.val table.val positions ∧
      Decoded (explicitKey table.val) ex.val es ∧ Decoded (setKey table.val) ss.val ks ∧
      cs.val.map (fun g => traffic table.val g.traffic) =
        groups.val.map (fun g => traffic recorded.val g.traffic) ∧
      assemble ops sort draws tables order a ex ss s = ok (result, ex', ss', t) ∧
      Configured (population a ids) ∧
      Verdict ops tables table.val (calls draws) (population a ids) es ks s t result := by
  obtain ⟨table, ex, ss, cs, canon, sorted, sameE, sameS, sameG, pos, ranked, _⟩ :=
    RankProof.canonical_refines ranking recorded explicit sets groups
      (resolved readE) (resolved readS) readG
  have e : Decoded (explicitKey table.val) ex.val es := sameE.trans readE
  have k : Decoded (setKey table.val) ss.val ks := sameS.trans readS
  obtain ⟨result, ex', ss', t, ids, run, configured, verdict⟩ :=
    assemble_refines lib sorting vendor sorted a valid ex ss es ks e k s
  exact ⟨table, ex, ss, cs, pos, result, ex', ss', t, ids,
    canon, ranked, e, k, sameG, run, configured, verdict⟩

/-- Dense IDs are positions. Any continuation consisting of stage rows
appended after the explicit and member rows preserves these IDs, including
after sorting or otherwise rearranging that suffix. -/
theorem published_id {table : List RoceTrafficKey} {rows : List Row} {flows : List FlowInput}
    (matching : List.Forall₂ (Represents table) flows rows) (stages : List FlowInput)
    (i : Nat) (row : Row) (atRow : rows[i]? = some row) :
    ∃ flow, (flows ++ stages)[i]? = some flow ∧ Represents table flow row := by
  induction matching generalizing i with
  | nil => simp at atRow
  | cons head _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atRow
      exact ⟨_, rfl, atRow ▸ head⟩
    | succ i => exact ih i (by simpa using atRow)

end FlowProof
