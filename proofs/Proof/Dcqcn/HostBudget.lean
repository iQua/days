import Proof.Dcqcn.Dense

/-! The receiver's charge in the host payload reservation. The checked
additions are read in execution order. We regroup the resulting natural
numbers only after the additions have all succeeded. -/

namespace DcqcnProof.Scan

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open PfcControl.Validated (at_index increment bound widen_link added)
open PfcControl.Validated.Forecast (packet_add)
open DcqcnHostSpec (Cut hostBudget)

variable {f : FlowId} {generated : U64} {a b x y : Counts}

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch

/-- The actual data and feedback cells, and the untouched cells on both
sides of a DCQCN or RoCE call. -/
theorem replies (dense : f.val ≤ Usize.max)
    (run : inventory.replies f generated a b = ok (.Ok (), x, y)) :
    ∃ resident feedback total reply,
      a.val[f.val]? = some resident ∧ b.val[f.val]? = some feedback ∧
      x.val[f.val]? = some total ∧ y.val[f.val]? = some reply ∧
      add_packet_count resident generated = ok (.Ok (), total) ∧
      add_packet_count feedback total = ok (.Ok (), reply) ∧
      ∀ k, k ≠ f.val → units x k = units a k ∧ units y k = units b k := by
  simp only [inventory.replies, lift, bind_ok] at run
  obtain ⟨⟨resident, put⟩, first, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨⟨result, total⟩, dataRun, run⟩ := bound run
  cases result with
  | Err _ => simp at run
  | Ok u =>
    cases u
    obtain ⟨a0, x0, left⟩ := update first dataRun
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨feedback, store⟩, second, run⟩ := bound run
    simp only [uncurry, at_index x0, bind_ok] at run
    obtain ⟨⟨result, reply⟩, feedbackRun, run⟩ := bound run
    simp at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    obtain ⟨b0, y0, right⟩ := update second feedbackRun
    rw [widen_link f dense] at a0 b0 x0 y0 left right
    refine ⟨_, _, _, _, a0, b0, x0, y0, dataRun, feedbackRun, fun k other => ?_⟩
    simp [left k, right k, Ne.symm other]

/-- For the receiver, every data occurrence matters. For a later link
forecast, the CNPs already on the wire count as well. -/
theorem future_work (c : Cut) (dense : f.val ≤ Usize.max)
    (initial : units a f.val = c.data.length ∧ units b f.val = c.feedback.length)
    (run : inventory.replies f generated a b = ok (.Ok (), x, y)) :
    units x f.val = c.replies generated.val ∧ units y f.val = c.reverse generated.val := by
  obtain ⟨r, old, total, reply, a0, b0, x0, y0, dataRun, feedbackRun, -⟩ := replies dense run
  have hr := future_replies dataRun feedbackRun
  simp only [units, a0, b0, x0, y0, Option.getD_some] at initial ⊢
  rw [packet_add dataRun, hr, initial.1, initial.2]
  exact ⟨rfl, rfl⟩

abbrev Receivers := Slice DcqcnReceiverState
def flows (rs : List DcqcnReceiverState) := rs.map fun r => r.flow.val

private theorem host_tail (rs : Receivers) (xs : Counts) (before after : U64) (i : Usize)
    (dense : ∀ r ∈ rs.val, r.flow.val ≤ Usize.max)
    (run : inventory.cnp_allocations_loop before rs xs i = ok (some after)) :
    after.val = hostBudget before.val (flows (rs.val.drop i.val)) (units xs) := by
  rw [inventory.cnp_allocations_loop.eq_def] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop =>
    simp at run
    simp [run, hostBudget, flows, List.drop_eq_nil_of_le (le_of_not_gt stop)]
  case isTrue hi =>
    have get := at_index (xs := rs) (i := i) (List.getElem?_eq_getElem hi)
    obtain ⟨j, inc, val⟩ := increment i (hi.trans_le rs.length_ineq)
    simp only [get, bind_ok, lift] at run
    obtain ⟨amount, access, run⟩ := bound run
    have count := PfcControl.Validated.read access
    rw [widen_link _ (dense _ (List.getElem_mem hi))] at count
    cases add : U64.checked_add before amount with
    | none => simp [add] at run
    | some next =>
      simp only [add, inc, bind_ok] at run
      have more := host_tail rs xs next after j dense run
      rw [val] at more
      rw [more, List.drop_eq_getElem_cons hi]
      simp only [hostBudget, flows, List.map_cons, List.sum_cons, added add, Nat.add_assoc]
      have same : units xs rs.val[i.val].flow.val = amount.val := by simp [units, count]
      rw [same]
termination_by rs.val.length - i.val
decreasing_by omega

theorem host_sum {rs : Receivers} {xs : Counts} {before after : U64}
    (dense : ∀ r ∈ rs.val, r.flow.val ≤ Usize.max)
    (run : inventory.cnp_allocations before rs xs = ok (some after)) :
    after.val = hostBudget before.val (flows rs.val) (units xs) := by
  simpa using host_tail rs xs before after 0#usize dense run

private theorem contribution (xs : List ℕ) (i : ℕ) (f : ℕ → ℕ) (mem : i ∈ xs) :
    f i ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

/-- The sequence sum used by the actual reservation may also include
later successful charges for RoCE. The isolated receiver charge and
the complement still add as words without overflow. -/
theorem host_slot {rs : Receivers} {xs : Counts} {before after allocations total : U64}
    (dense : ∀ r ∈ rs.val, r.flow.val ≤ Usize.max)
    (run : inventory.cnp_allocations before rs xs = ok (some after))
    (receiver : f.val ∈ flows rs.val) (amount : xs.val[f.val]? = some total)
    (later : after.val ≤ allocations.val) :
    ∃ others, U64.checked_add others total = some allocations ∧
      others.val = allocations.val - total.val := by
  have paid := host_sum dense run
  have h := contribution _ _ (units xs) receiver
  have eq : units xs f.val = total.val := by simp [units, amount]
  rw [eq] at h
  unfold hostBudget at paid
  obtain ⟨others, -, sub, -⟩ := Protocols.success
    (U64.sub_spec (x := allocations) (y := total) (by omega))
  have fit := U64.le_max allocations
  have add := U64.checked_add_bv_spec others total
  rw [U64.max_eq] at add
  cases code : U64.checked_add others total <;> rw [code] at add
  · simp only at add
    omega
  · have sum := add.2.1
    exact ⟨others, code.trans (congrArg some (UScalar.eq_of_val_eq (by omega))), sub⟩

end DcqcnProof.Scan
