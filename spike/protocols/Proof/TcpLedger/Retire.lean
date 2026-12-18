import LeanGuard.Days.TcpWitness
import Batteries.Tactic.OpenPrivate
import Std.Data.DTreeMap.Internal.WF.Lemmas
import Std.Data.Internal.List.Associative
import Init.Data.Range.Lemmas

namespace TcpLedgerProof

open Std Std.DTreeMap.Internal LeanGuard.Shared.Witness
open private Ledger retire from LeanGuard.Days.TcpWitness

abbrev Entries := List (Nat × Packet)

def Aligned (ack : Nat) (xs : Entries) : Prop :=
  ∀ x ∈ xs, x.1 < ack → x.1 + x.2.bytes ≤ ack

def remaining (ack : Nat) (xs : Entries) :=
  xs.filter fun x => decide (ack ≤ x.1)

private theorem minimum (w : Ledger) : w.minEntry? = w.toList.head? := by
  change Impl.Const.minEntry? w.inner.inner = (Impl.Const.toList w.inner.inner).head?
  have ho := w.inner.wf.ordered
  rw [Impl.Const.minEntry?_eq_minEntry?, Impl.minEntry?_eq_minEntry? ho,
    Std.Internal.List.minEntry?_eq_head? ho, Impl.Const.toList_eq_toListModel_map, List.head?_map]

theorem keys_ordered (w : Ledger) : w.toList.Pairwise (fun x y => x.1 < y.1) := by
  exact (TreeMap.ordered_keys_toList (t := w)).imp (fun h => Nat.compare_eq_lt.mp h)

private theorem distinct {xs : Entries} (h : xs.Pairwise (fun x y => x.1 < y.1)) :
    xs.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact h.imp (fun {x y} hlt he => (Nat.ne_of_lt hlt) (congrArg Prod.fst he))

private theorem erase_head {w : Ledger} {k : Nat} {p : Packet} {xs : Entries}
    (he : w.toList = (k, p) :: xs) : (w.erase k).toList = xs := by
  have h := keys_ordered w
  rw [he, List.pairwise_cons] at h
  have h' := keys_ordered (w.erase k)
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim) h' h.2
  apply (List.perm_ext_iff_of_nodup (distinct h') (distinct h.2)).mpr
  rintro ⟨a, b⟩
  simp only [TreeMap.mem_toList_iff_getElem?_eq_some, TreeMap.getElem?_erase,
    compare_eq_iff_eq]
  by_cases hk : k = a
  · rw [ite_eq_left hk]
    have hn : (a, b) ∉ xs := fun hm => (Nat.ne_of_lt (h.1 (a, b) hm)) hk
    simp [hn]
  · rw [ite_eq_right hk, ← TreeMap.mem_toList_iff_getElem?_eq_some, he, List.mem_cons]
    simp [Ne.symm hk]

/-- This is the body of the reference for-loop after reducing pure and
    throw in the Except monad. It does not use the loop index. -/
private def advance (ack : Nat) (_ : Nat) (w : Ledger) : Except String (ForInStep Ledger) :=
  match w.minEntry? with
  | some (key, p) =>
    if key ≥ ack then .ok (.done w)
    else if key + p.bytes ≤ ack then .ok (.yield (w.erase key))
    else .error "ACK inside a transmitted segment"
  | _ => .ok (.done w)

private def Outcome (ack : Nat) (xs : Entries) (m : Except String Ledger) : Prop :=
  (Aligned ack xs ∧ ∃ out, m = .ok out ∧ out.toList = remaining ack xs) ∨
  (¬Aligned ack xs ∧ m = .error "ACK inside a transmitted segment")

private theorem advance_loop (ack : Nat) (ticks : List Nat) (w : Ledger)
    (hlen : ticks.length = w.toList.length) :
    Outcome ack w.toList (forIn ticks w (advance ack)) := by
  induction ticks generalizing w with
  | nil =>
    have he : w.toList = [] := List.eq_nil_of_length_eq_zero hlen.symm
    left
    exact ⟨by simp [he, Aligned], w, rfl, by simp [he, remaining]⟩
  | cons t ts ih =>
    cases he : w.toList with
    | nil => simp [he] at hlen
    | cons x xs =>
      rcases x with ⟨k, p⟩
      have hm : w.minEntry? = some (k, p) := by rw [minimum, he]; rfl
      simp only [he, List.length_cons, Nat.succ.injEq] at hlen
      rw [List.forIn_cons]
      by_cases hkeep : k ≥ ack
      · have hall : ∀ x ∈ (k, p) :: xs, ack ≤ x.1 := by
          have h := keys_ordered w
          rw [he, List.pairwise_cons] at h
          exact List.forall_mem_cons.mpr ⟨hkeep, fun x hx => Nat.le_trans hkeep (Nat.le_of_lt (h.1 x hx))⟩
        have ha : Aligned ack ((k, p) :: xs) :=
          fun x hx hlt => (Nat.not_lt_of_le (hall x hx) hlt).elim
        left
        refine ⟨ha, w, ?_, ?_⟩
        · simp only [advance, hm, hkeep, ite_true]
          rfl
        · rw [he, remaining, List.filter_eq_self.mpr (fun x hx => decide_eq_true (hall x hx))]
      · by_cases hend : k + p.bytes ≤ ack
        · have htail := erase_head he
          have step := ih (w.erase k) (by rw [htail, hlen])
          rw [htail] at step
          have hal : Aligned ack ((k, p) :: xs) ↔ Aligned ack xs := by
            simp only [Aligned, List.forall_mem_cons, hend, implies_true, true_and]
          have hrem : remaining ack ((k, p) :: xs) = remaining ack xs :=
            List.filter_cons_of_neg (by simpa using hkeep)
          simp only [advance, hm, hkeep, ite_false, hend, ite_true, Outcome, hal, hrem]
          exact step
        · right
          refine ⟨fun ha => hend (ha (k, p) (by simp) (by omega)), ?_⟩
          simp only [advance, hm, hkeep, hend, ite_false]
          rfl

private theorem retire_outcome (w : Ledger) (ack : Nat) :
    Outcome ack w.toList (retire w ack) := by
  simp only [retire, Legacy.Range.forIn_eq_forIn_range', bind_pure]
  apply advance_loop
  simp [Legacy.Range.size, TreeMap.length_toList]

theorem retire_boundary (w : Ledger) (ack : Nat) (h : Aligned ack w.toList) :
    ∃ out, retire w ack = .ok out ∧ out.toList = remaining ack w.toList := by
  rcases retire_outcome w ack with ⟨_, h'⟩ | ⟨hn, _⟩
  · exact h'
  · exact (hn h).elim

theorem retire_partial (w : Ledger) (ack : Nat) (h : ¬Aligned ack w.toList) :
    retire w ack = .error "ACK inside a transmitted segment" := by
  rcases retire_outcome w ack with ⟨ha, _⟩ | ⟨_, h'⟩
  · exact (h ha).elim
  · exact h'

end TcpLedgerProof
