import Proof.Pfc.OrderTable

/-! Activation follows the physical payload ring once. A malformed
lookup cannot publish a partial order. On a resident queue every
lookup succeeds and keys start at zero. -/

namespace PfcControl.Switch.Storage

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open RustTime.scalar.pfc.order (Lane PfcClassOrder)

variable {K T : Type} {ops : Lane K} {contents : K → List U64}
  {read : ClassRead T} {ctx : T} {left right : Slice PayloadId} {xs : List Waiting}

private theorem construct (rings : Rings ops contents)
    (rows : Rows read ctx left right xs) (deque : xs.length < 2 ^ 63)
    {cursor : U64} (o : PfcClassOrder K) (es : List Entry) (i : Usize)
    (table : Table contents o es cursor) (built : es.map Prod.snd = xs.take i.val)
    (index : o.next_seq.val = i.val) (bound : i.val ≤ xs.length) :
    ∃ o' es', PfcClassOrder.build_loop ops read left right ctx o i = ok (.Ok o') ∧
      Table contents o' es' cursor ∧ es'.map Prod.snd = xs ∧ o'.next_seq.val = xs.length := by
  rw [PfcClassOrder.build_loop.eq_def]
  have len : left.len.val + right.len.val = xs.length := by
    simpa only [Slice.len_val, Slice.length, List.length_append] using rows.length
  obtain ⟨n, add, eq⟩ :=
    Protocols.success (Usize.add_spec (x := left.len) (y := right.len) (len ▸ rows.fits))
  rw [len] at eq
  simp only [add, bind_ok, UScalar.lt_equiv, eq]
  split
  case isFalse =>
    have stop : i.val = xs.length := by omega
    exact ⟨_, _, rfl, table, by simpa only [stop, List.take_length] using built, index.trans stop⟩
  case isTrue =>
    rename_i hi
    have mem := List.getElem_mem hi
    obtain ⟨id, get, payload⟩ := rows.payload i hi
    obtain ⟨p, lookup, same⟩ := rows.read _ mem _ payload
    have count : es.length = i.val := by
      simpa [List.length_take, Nat.min_eq_left bound] using congrArg List.length built
    obtain ⟨o', pushed, next, valid⟩ :=
      table.push rings (by omega) (by have := rows.fits; omega) _ _ same (rows.priority _ mem)
    obtain ⟨j, inc, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at step
    have appended : (es ++ [(o.next_seq, xs[i.val])]).map Prod.snd = xs.take j.val := by
      rw [step, List.take_succ_eq_append_getElem hi, List.map_append, built]
      rfl
    simp only [get, lookup, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, pushed, inc]
    exact construct rings rows deque o' _ j valid appended (by omega) (by omega)
termination_by xs.length - i.val
decreasing_by omega

/-- The empty class rings supplied by `Default` are the only assumption
on the newly allocated index. Every descriptor is read in queue order. -/
theorem build_table (rings : Rings ops contents)
    (rows : Rows read ctx left right xs) (deque : xs.length < 2 ^ 63)
    (cursor : U64) (emptyRings : Aeneas.Std.Array K 8#usize)
    (initial : ∀ p : Nat, p < 8 → ∃ k, emptyRings.val[p]? = some k ∧ contents k = []) :
    ∃ o es, PfcClassOrder.build ops read emptyRings left right ctx = ok (.Ok o) ∧
      Table contents o es cursor ∧ es.map Prod.snd = xs ∧ o.next_seq.val = xs.length :=
  construct rings rows deque ⟨0#u64, emptyRings⟩ [] 0#usize ⟨empty cursor, initial⟩
    (by simp) rfl (by simp)

end PfcControl.Switch.Storage
