import Proof.Pfc.ValidatedOrigin

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.pfc.reserve

private theorem disjoint {next last : U64} {owned : Slice (U64 × PayloadId)} (i : Usize)
    (run : payload_loop next owned last i = ok (.Ok ())) :
    ∀ entry ∈ owned.val.drop i.val, entry.1.val < next.val ∨ last.val ≤ entry.1.val := by
  rw [payload_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop => simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt stop)]
  case isTrue more =>
    obtain ⟨⟨sequence, id⟩, index, run⟩ := bound run
    obtain ⟨j, inc, succ⟩ := increment i (by scalar_tac)
    simp only [uncurry, ge_iff_le, UScalar.le_equiv, inc, bind_ok] at run
    have step : (sequence.val < next.val ∨ last.val ≤ sequence.val) ∧
        payload_loop next owned last j = ok (.Ok ()) := by
      split at run
      · split at run
        · simp at run
        · exact ⟨by omega, run⟩
      · exact ⟨by omega, run⟩
    have rest := disjoint j step.2
    rw [List.drop_eq_getElem_cons more, ← succ,
      (List.getElem?_eq_some_iff.mp (read index)).choose_spec]
    intro entry member
    rcases List.mem_cons.mp member with rfl | later
    · exact step.1
    · exact rest _ later
termination_by owned.val.length - i.val
decreasing_by omega

/-- The host's payload cursor is independent of its event origins.
The checked bucket contains imported descriptors and reserved timeout
identities. Every possible allocation advances and misses that bucket. -/
theorem payload_valid {source : NodeId} {nodes next consumed allocations : U64}
    {owned : Slice (U64 × PayloadId)}
    (run : payload source nodes next consumed allocations owned = ok (.Ok ())) :
    consumed.val ≤ next.val ∧ ∀ i, i < allocations.val →
      next.val + i + 1 < 2^64 ∧ (next.val + i) * nodes.val + source.val < 2^64 ∧
      ∀ entry ∈ owned.val, entry.1.val ≠ next.val + i := by
  simp only [payload, UScalar.lt_equiv, lift, bind_ok] at run
  split at run
  · simp at run
  refine ⟨by omega, ?_⟩
  intro i inside
  have any : allocations ≠ 0#u64 := by simp [UScalar.eq_equiv]; omega
  rw [ite_eq_right any] at run
  cases upper : U64.checked_add next allocations with
  | none =>
    simp [upper, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | some endSeq =>
    have limit := added upper
    simp only [upper, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok] at run
    obtain ⟨last, sub, run⟩ := bound run
    have top := minus_one sub
    obtain ⟨id, create, run⟩ := bound run
    cases id with
    | none => simp [core.option.Option.is_none] at run
    | some id =>
      simp only [core.option.Option.is_none] at run
      have bounds := earlier create (next.val + i) (by omega)
      refine ⟨bounds.1, bounds.2, ?_⟩
      intro entry member
      have outside := disjoint 0#usize run entry (by simpa using member)
      omega

private theorem slot {source : NodeId} {nodes : U64} {sequence : Nat}
    (valid : source.val < nodes.val)
    (cursor : sequence + 1 < 2^64) (fits : sequence * nodes.val + source.val < 2^64) :
    ∃ seq id, seq.val = sequence ∧ PayloadId.from_node_sequence source nodes seq = ok (some id) ∧
      id.val % nodes.val = source.val ∧ id.val / nodes.val = sequence := by
  have lt : sequence < 2^UScalarTy.U64.numBits := by rw [UScalarTy.U64_numBits_eq]; omega
  let seq : U64 := UScalar.ofNatCore sequence lt
  have eq : seq.val = sequence := UScalar.ofNatCore_val_eq lt
  have check := EventProof.from_node_sequence_refines source nodes seq
  dsimp only at check
  split at check
  case isFalse no =>
    rw [U64.max_eq, eq, Nat.mul_comm nodes.val] at no
    omega
  case isTrue =>
    obtain ⟨id, created, _⟩ := check
    obtain ⟨owner, decoded⟩ := EventProof.cursor_refines source nodes seq id created valid
    exact ⟨seq, id, eq, created, owner, decoded.trans eq⟩

/-- Every prospective switch slot can supply the actual allocator. Its
result is outside the imported store, whose ordinary decoded sequences
were bucketed by owner before the origin check. -/
theorem switch_fresh {node : NodeDescriptor} {nodes next controls : U64}
    {maximum : Option U64} {owned : Slice U64} {transmissions emissions : U128}
    (run : origin node nodes next maximum owned (transmissions, emissions) controls =
      ok (.Ok ()))
    (switch : node.kind = .Switch) (valid : node.id.val < nodes.val) (issues : controls.val ≠ 0)
    (i : Nat) (inside : i < 3 * transmissions.val + emissions.val + controls.val) :
    ∃ seq id, seq.val = next.val + i ∧
      PayloadId.from_node_sequence node.id nodes seq = ok (some id) ∧
      id.val % nodes.val = node.id.val ∧ id.val / nodes.val = seq.val ∧
      ∀ old ∈ owned.val, old.val ≠ seq.val := by
  obtain ⟨_, initial, domain⟩ := origin_valid run
  obtain ⟨cursor, payloadSpace⟩ := domain i (by omega)
  obtain ⟨seq, id, index, new, owner, decoded⟩ := slot valid cursor (payloadSpace (by simpa))
  refine ⟨seq, id, index, new, owner, decoded.trans index.symm, ?_⟩
  intro old member
  have prior := initial switch old member
  omega

theorem host_fresh {source : NodeId} {nodes next consumed allocations : U64}
    {owned : Slice (U64 × PayloadId)}
    (run : payload source nodes next consumed allocations owned = ok (.Ok ()))
    (valid : source.val < nodes.val) (i : Nat) (inside : i < allocations.val) :
    ∃ seq id, seq.val = next.val + i ∧ PayloadId.from_node_sequence source nodes seq = ok (some id) ∧
      id.val % nodes.val = source.val ∧ id.val / nodes.val = seq.val ∧
      ∀ old ∈ owned.val, old.1.val ≠ seq.val := by
  obtain ⟨cursor, room, vacant⟩ := (payload_valid run).2 i inside
  obtain ⟨seq, id, index, new, owner, decoded⟩ := slot valid cursor room
  exact ⟨seq, id, index, new, owner, decoded.trans index.symm, by rwa [index]⟩

end PfcControl.Validated
