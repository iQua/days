import Proof.Roce.Spec
import Proof.Card.Call
import Proof.Time.Key

/-! Fresh payload allocation for a first transmission, a replay or a reply.
The allocator increments the local sequence before charging the host counter. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event LeanGuard.Days.Roce

theorem word_max : U64.max = maxU64 := by rw [U64.max_eq]; rfl

theorem check_add (x y : U64) :
    if x.val + y.val ≤ maxU64 then
      ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val
    else U64.checked_add x y = none := by
  have hv := U64.checked_add_bv_spec x y
  rw [word_max] at hv
  cases he : U64.checked_add x y <;> rw [he] at hv
  · have late : maxU64 < x.val + y.val := hv
    rw [ite_eq_right (Nat.not_le.mpr late)]
  · have fit : x.val + y.val ≤ maxU64 := hv.1
    rw [ite_eq_left fit]
    exact ⟨_, rfl, hv.2.1⟩

theorem increment (x : U64) :
    if x.val < maxU64 then ∃ z, U64.checked_add x 1#u64 = some z ∧ z.val = x.val + 1
    else U64.checked_add x 1#u64 = none := check_add x 1#u64

def space (node : NodeId) (count next sourced : U64) : Prop :=
  next.val < maxU64 ∧ node.val + count.val * next.val ≤ maxU64 ∧ sourced.val < maxU64

def freshPayload (node : NodeId) (count next sourced : U64) (id : PayloadId)
    (next' sourced' : U64) : Prop :=
  id.val = node.val + count.val * next.val ∧ next'.val = next.val + 1 ∧
    sourced'.val = sourced.val + 1

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

theorem allocate_refines (node : NodeId) (count next sourced : U64)
    (room : space node count next sourced) :
    ∃ id next' sourced', qp.allocate node count next sourced = ok (.Ok id, next', sourced') ∧
      freshPayload node count next sourced id next' sourced' := by
  obtain ⟨seq, bound, sent⟩ := room
  have payload := EventProof.from_node_sequence_refines node count next
  simp only [word_max] at payload
  rw [ite_eq_left (show next.val < maxU64 ∧ node.val + count.val * next.val ≤ maxU64
    from ⟨seq, bound⟩)] at payload
  obtain ⟨id, hi, vi⟩ := payload
  have hn := increment next
  have hs := increment sourced
  rw [ite_eq_left seq] at hn
  rw [ite_eq_left sent] at hs
  obtain ⟨n, hn, vn⟩ := hn
  obtain ⟨s, hs, vs⟩ := hs
  exact ⟨id, n, s, by simp [qp.allocate, allocate_payload_id, hi, hn, hs], vi, vn, vs⟩

theorem allocate_exhausted (node : NodeId) (count next sourced : U64)
    (noRoom : ¬space node count next sourced) :
    if next.val < maxU64 ∧ node.val + count.val * next.val ≤ maxU64 then
      ∃ n, qp.allocate node count next sourced = ok (.Err (.CounterOverflow node), n, sourced) ∧
        n.val = next.val + 1
    else qp.allocate node count next sourced =
      ok (.Err (.PayloadSequenceOverflow node), next, sourced) := by
  have payload := EventProof.from_node_sequence_refines node count next
  simp only [word_max] at payload
  split
  · rename_i room
    rw [ite_eq_left room] at payload
    obtain ⟨id, hi, _⟩ := payload
    have hn := increment next
    have hs := increment sourced
    rw [ite_eq_left room.1] at hn
    rw [ite_eq_right (fun h => noRoom ⟨room.1, room.2, h⟩)] at hs
    obtain ⟨n, hn, vn⟩ := hn
    exact ⟨n, by simp [qp.allocate, allocate_payload_id, hi, hn, hs], vn⟩
  · rename_i no
    rw [ite_eq_right no] at payload
    simp [qp.allocate, allocate_payload_id, payload]

/-- An allocation that has returned a payload. -/
theorem allocated {node : NodeId} {count next sourced next' sourced' : U64} {id : PayloadId}
    (run : qp.allocate node count next sourced = ok (.Ok id, next', sourced')) :
    freshPayload node count next sourced id next' sourced' := by
  by_cases room : space node count next sourced
  · obtain ⟨id₁, n, s, again, fresh⟩ := allocate_refines node count next sourced room
    cases CardProof.same (run.symm.trans again)
    exact fresh
  · have none := allocate_exhausted node count next sourced room
    split at none
    · obtain ⟨n, again, _⟩ := none
      cases CardProof.same (run.symm.trans again)
    · cases CardProof.same (run.symm.trans none)

end RoceProof
