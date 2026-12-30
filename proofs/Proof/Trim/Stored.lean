import Proof.Trim.Switch

/-!
# The class `high` in a checkpoint

`validate::trim::high` accepts the class `high` of a port exactly if it holds packets that belong there, with the bytes that the
state names, within the limit.
-/

namespace TrimProof

open Aeneas Aeneas.Std Result Protocols RustTime validate.trim

/-- A packet may wait in `high`: it is known, and at most `size` bytes long if it was trimmed. -/
def Belongs (found : event.PayloadId → Option HighPacket) (size : Nat) (id : event.PayloadId) : Prop :=
  ∃ h, found id = some h ∧ (h.trimmed = true → h.size_bytes.val ≤ size)

def bytesIn (found : event.PayloadId → Option HighPacket) (ids : List event.PayloadId) : Nat :=
  (ids.map fun id => ((found id).map (·.size_bytes.val)).getD 0).sum

theorem count_spec {T : Type} (F : core.ops.function.Fn T event.PayloadId (Option HighPacket)) (look : T)
    (found : event.PayloadId → Option HighPacket) (looks : ∀ id, F.call look id = ok (found id)) (ids : Slice event.PayloadId)
    (size : U64) (k : Nat) : ∀ (i : Usize) (bytes : U64), i.val + k = ids.length →
    ∃ r, count_loop F ids bytes size look i = ok r ∧
      ∀ n, r = .Ok n ↔ (∀ id ∈ ids.val.drop i.val, Belongs found size.val id) ∧
        n.val = bytes.val + bytesIn found (ids.val.drop i.val) := by
  induction k with
  | zero =>
    intro i bytes done
    have over : ¬ i.val < ids.length := by omega
    refine ⟨.Ok bytes, by rw [count_loop.eq_def]; simp [UScalar.lt_equiv, over], fun n => ?_⟩
    have none_ : ids.val.drop i.val = [] := List.drop_eq_nil_of_le (by have : ids.length = ids.val.length := rfl; omega)
    simp only [none_, List.not_mem_nil, false_implies, implies_true, bytesIn, List.map_nil, List.sum_nil, Nat.add_zero, true_and,
      core.result.Result.Ok.injEq]
    exact ⟨fun h => by rw [h], fun h => (UScalar.eq_equiv _ _).mpr h.symm⟩
  | succ k step =>
    intro i bytes more
    have inside : i.val < ids.length := by omega
    obtain ⟨id, hid, vid⟩ := success (Slice.index_usize_spec ids i inside)
    have most := ids.property
    obtain ⟨next, hnext, vnext⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have : ids.length = ids.val.length := rfl; simp only [UScalar.ofNatCore_val_eq]; omega))
    have cons : ids.val.drop i.val = id :: ids.val.drop next.val := by
      rw [vnext, vid]; exact List.drop_eq_getElem_cons inside
    rw [count_loop.eq_def]
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, inside, ite_true, hid, bind_ok, looks, cons,
      List.forall_mem_cons, bytesIn, List.map_cons, List.sum_cons]
    cases known : found id with
    | none =>
      exact ⟨_, rfl, fun n => ⟨fun h => (by cases h), fun h => by obtain ⟨⟨⟨_, some_, _⟩, _⟩, _⟩ := h; rw [known] at some_; cases some_⟩⟩
    | some h =>
      have belongs : Belongs found size.val id ↔ (h.trimmed = true → h.size_bytes.val ≤ size.val) := by
        simp [Belongs, known]
      by_cases large : h.trimmed = true ∧ size.val < h.size_bytes.val
      · refine ⟨.Err _, by simp only [large.1, large.2, ite_true]; rfl,
          fun n => ⟨fun e => (by cases e), fun e => ?_⟩⟩
        exact absurd (belongs.mp e.1.1 large.1) (by omega)
      -- The packet is counted.
      have fits : h.trimmed = true → ¬ size.val < h.size_bytes.val := fun t l => large ⟨t, l⟩
      have good := belongs.mpr fun t => Nat.le_of_not_lt (fits t)
      have add := U64.checked_add_bv_spec bytes h.size_bytes
      cases sum : bytes.checked_add h.size_bytes with
      | none =>
        rw [sum] at add
        refine ⟨.Err (toStr "holds more than 2^64 - 1 bytes"), ?_, fun n => ⟨fun e => (by cases e), fun ⟨_, e⟩ => ?_⟩⟩
        · cases trimmed : h.trimmed <;>
            simp [trimmed, fits, lift, sum]
        · have := U64.le_max n
          have add : U64.max < bytes.val + h.size_bytes.val := add
          rw [U64.max_eq] at add
          simp only [Option.map_some, Option.getD_some] at e
          omega
      | some total =>
        rw [sum] at add
        obtain ⟨r, run, spec⟩ := step next total (by rw [vnext]; simp only [UScalar.ofNatCore_val_eq]; omega)
        refine ⟨r, ?_, fun n => ?_⟩
        · cases trimmed : h.trimmed <;>
            simp [trimmed, fits, lift, sum, hnext, run]
        · rw [spec n, add.2.1, Nat.add_assoc]
          simp [good, bytesIn]

/-- **What the check accepts.** `found` is what the image knows of a packet. -/
theorem high_refines {T : Type} (F : core.ops.function.Fn T event.PayloadId (Option HighPacket)) (look : T)
    (found : event.PayloadId → Option HighPacket) (looks : ∀ id, F.call look id = ok (found id)) (q : trim.TrimQueueState)
    (short : q.high.contents.length ≤ Usize.max) :
    ∃ r, validate.trim.high F q look = ok r ∧
      (r = .Ok () ↔ (∀ id ∈ q.high.contents, Belongs found q.config.size_bytes.val id) ∧
        q.high_bytes.val = bytesIn found q.high.contents ∧ q.high_bytes.val ≤ q.config.control_capacity_bytes.val) := by
  -- Two slices hold the queue, in its order.
  obtain ⟨a, b, cut, whole⟩ : ∃ a b, q.high.as_slices = ok (a, b) ∧ q.high.contents = a.val ++ b.val := by
    refine ⟨_, _, by rw [alloc.collections.vec_deque.VecDeque.as_slices, dite_eq_left short], ?_⟩
    simp only [Slice.from_val, List.take_append_drop]
  have sums : bytesIn found q.high.contents = bytesIn found a.val + bytesIn found b.val := by simp [bytesIn, whole]
  obtain ⟨r₁, run₁, spec₁⟩ := count_spec F look found looks a q.config.size_bytes a.length 0#usize 0#u64 (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] at spec₁
  unfold validate.trim.high
  rw [sums, whole]
  simp only [cut, bind_ok, uncurry_apply_pair, count, run₁, List.forall_mem_append]
  cases r₁ with
  | Err e =>
    refine ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], ⟨fun h => (by cases h), fun ⟨all, same, _⟩ => ?_⟩⟩
    obtain ⟨n, value⟩ : ∃ n : U64, n.val = bytesIn found a.val :=
      ⟨U64.ofNatCore (bytesIn found a.val) (by have := q.high_bytes.hBounds; omega), UScalar.ofNatCore_val_eq ..⟩
    exact absurd ((spec₁ n).mpr ⟨all.1, value⟩) (by simp)
  | Ok n₁ =>
    obtain ⟨good₁, sum₁⟩ := (spec₁ n₁).mp rfl
    obtain ⟨r₂, run₂, spec₂⟩ := count_spec F look found looks b q.config.size_bytes b.length 0#usize n₁ (by simp)
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at spec₂
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, run₂]
    cases r₂ with
    | Err e =>
      refine ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        ⟨fun h => (by cases h), fun ⟨all, same, _⟩ => ?_⟩⟩
      exact absurd ((spec₂ q.high_bytes).mpr ⟨all.2, by omega⟩) (by simp)
    | Ok n₂ =>
      obtain ⟨good₂, sum₂⟩ := (spec₂ n₂).mp rfl
      simp only [bind_ok, bne_iff_ne, ne_eq, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv]
      by_cases same : n₂.val = q.high_bytes.val
      swap
      · exact ⟨.Err _, by simp only [same, not_false_eq_true, ite_true]; rfl, ⟨fun h => (by cases h), fun h => absurd h.2.1 (by omega)⟩⟩
      by_cases large : q.config.control_capacity_bytes.val < n₂.val
      · exact ⟨.Err _, by simp only [same, not_true_eq_false, ite_false]; rw [← same, ite_eq_left large],
          ⟨fun h => (by cases h), fun h => absurd h.2.2 (by omega)⟩⟩
      · exact ⟨.Ok (), by simp only [same, not_true_eq_false, ite_false]; rw [← same, ite_eq_right large],
          ⟨fun _ => ⟨⟨good₁, good₂⟩, by omega, by omega⟩, fun _ => rfl⟩⟩

end TrimProof
