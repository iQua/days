import Proof.Dcqcn.ImageScan
import Proof.Pfc.ForecastContribution

/-! Per-flow multiplicity in the validator's dense arrays. Every update
uses the actual word cast, checked addition and slice writeback. -/

namespace DcqcnProof.Scan

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open PfcControl.Validated (at_index increment bound widen_link)
open PfcControl.Validated.Forecast (packet_add)

abbrev Counts := Slice U64

def units (s : Counts) (key : ℕ) : ℕ := (s.val[key]?.getD 0#u64).val

def data : PacketKind → Bool
  | .Data | .TcpData _ | .RoceData _ | .SwiftData _ | .HpccData _ | .FalconData _ | .RoceTrimmed _ => true
  | _ => false

theorem data_eq (k : PacketKind) : k.travels_forward = ok (data k) := by
  cases k <;> simp [PacketKind.travels_forward, PacketKind.is_data, data]

def ids (ps : List PacketDescriptor) (key : ℕ) (forward : Bool) :=
  (ps.filter fun p => p.flow.val == key && data p.kind == forward).map (·.id)

def cut (ps : List PacketDescriptor) (key : ℕ) : DcqcnHostSpec.Cut :=
  ⟨(ids ps key true).map (·.val), (ids ps key false).map (·.val)⟩

/-- The effect of the actual mutable slice borrow, including its
frame property at all other flow identifiers. -/
theorem update {s : Counts} {i : Usize} {old amount new : U64} {back : U64 → Counts}
    (index : s.index_mut_usize i = ok (old, back))
    (add : add_packet_count old amount = ok (.Ok (), new)) :
    s.val[i.val]? = some old ∧ (back new).val[i.val]? = some new ∧
      ∀ k, units (back new) k = units s k + if i.val = k then amount.val else 0 := by
  rw [Slice.index_mut_usize] at index
  obtain ⟨x, get, index⟩ := bound index
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp index
  have found := PfcControl.Validated.read get
  have written : (s.set i new).val[i.val]? = some new := by
    rw [Slice.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).choose
  refine ⟨found, written, fun k => ?_⟩
  by_cases h : i.val = k
  · subst k
    unfold units
    rw [written, found, ite_eq_left rfl]
    exact packet_add add
  · simp [units, Slice.set_val_eq, List.getElem?_set_ne h, h]

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch

private theorem count_tail (ps : Table) (a b x y : Counts) (i : Usize)
    (dense : ∀ p ∈ ps.val, p.flow.val ≤ Usize.max)
    (run : inventory.resident_counts_loop read ps.len ps a b i = ok (.Ok (), x, y))
    (key : ℕ) :
    units x key = units a key + (ids (ps.val.drop i.val) key true).length ∧
    units y key = units b key + (ids (ps.val.drop i.val) key false).length := by
  rw [inventory.resident_counts_loop.eq_def] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop =>
    simp at run
    obtain ⟨rfl, rfl⟩ := run
    simp [List.drop_eq_nil_of_le (le_of_not_gt stop), ids]
  case isTrue hi =>
    have get : read.call ps i = ok ps.val[i.val] := at_index (List.getElem?_eq_getElem hi)
    obtain ⟨j, inc, val⟩ := increment i (hi.trans_le ps.length_ineq)
    have cast := widen_link ps.val[i.val].flow (dense _ (List.getElem_mem hi))
    simp only [get, lift, bind_ok, data_eq] at run
    rw [List.drop_eq_getElem_cons hi]
    simp only [ids, List.filter_cons]
    split at run
    · rename_i yes
      obtain ⟨⟨old, back⟩, index, run⟩ := bound run
      simp only [uncurry] at run
      obtain ⟨⟨result, new⟩, add, run⟩ := bound run
      cases result with
      | Err _ => simp at run
      | Ok u =>
        cases u
        simp [inc] at run
        obtain ⟨fwd, rev⟩ := count_tail ps (back new) b x y j dense run key
        rw [(update index add).2.2 key, cast, val] at fwd
        rw [val] at rev
        by_cases same : ps.val[i.val].flow.val = key <;>
          simp [ids, yes, same] at fwd rev ⊢ <;> omega
    · rename_i no
      obtain ⟨⟨old, back⟩, index, run⟩ := bound run
      simp only [uncurry] at run
      obtain ⟨⟨result, new⟩, add, run⟩ := bound run
      cases result with
      | Err _ => simp at run
      | Ok u =>
        cases u
        simp [inc] at run
        obtain ⟨fwd, rev⟩ := count_tail ps a (back new) x y j dense run key
        rw [(update index add).2.2 key, cast, val] at rev
        rw [val] at fwd
        by_cases same : ps.val[i.val].flow.val = key <;>
          simp [ids, Bool.eq_false_iff.mpr no, same] at fwd rev ⊢ <;> omega
termination_by ps.val.length - i.val
decreasing_by all_goals omega

theorem resident_counts (ps : Table) (a b x y : Counts)
    (dense : ∀ p ∈ ps.val, p.flow.val ≤ Usize.max)
    (empty : ∀ k, units a k = 0 ∧ units b k = 0)
    (run : inventory.resident_counts read ps.len ps a b = ok (.Ok (), x, y)) (key : ℕ) :
    units x key = (cut ps.val key).data.length ∧
    units y key = (cut ps.val key).feedback.length := by
  simpa [cut, (empty key).1, (empty key).2] using count_tail ps a b x y 0#usize dense run key

end DcqcnProof.Scan
