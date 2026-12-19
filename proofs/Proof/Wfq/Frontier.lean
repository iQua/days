import Proof.Wfq.Fluid
import Proof.Wfq.Model
import Proof.Words

/-! A fluid scan traverses the class arrays, independently of the
physical counts. Its minimum is an actual, in-bounds finish. -/

namespace WfqProof

open Aeneas Aeneas.Std Result RustTime.scalar

variable {A : Type} {a : wfq.Arithmetic A}

def records (ws : Slice U64) (fs : Slice Q) : List Class :=
  (fs.val.map rat).zip (ws.val.map UScalar.val)

def Minimum (fs : Slice Q) (xs : List Class) : Option Usize → Prop
  | none => xs = []
  | some i => ∃ f, fs.val[i.val]? = some f ∧ Good f ∧
      (∃ w, (rat f, w) ∈ xs) ∧ ∀ x ∈ xs, rat f ≤ x.1

theorem read_slice {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

theorem increment {α : Type} {s : Slice α} {i : Usize} (h : i.val < s.val.length) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, add, eq⟩ := Protocols.success
    (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j, add, eq⟩

private theorem choose (ex : Exact a) {fs : Slice Q} {xs : List Class} {j : Option Usize}
    (old : Minimum fs xs j) {i : Usize} {f : Q}
    (found : fs.val[i.val]? = some f) (good : Good f) (w : Nat) :
    ∃ k, (match j with
      | none => ok i
      | some p => do
        let r ← Slice.index_usize fs p
        let b ← a.less f r
        if b then ok i else ok p) = ok k ∧ Minimum fs (xs ++ [(rat f,w)]) (some k) := by
  cases j with
  | none =>
    change xs = [] at old
    subst xs
    exact ⟨i, rfl, f, found, good, ⟨w, by simp⟩, by simp⟩
  | some p =>
    obtain ⟨r, entry, gr, ⟨v, mem⟩, least⟩ := old
    simp only [read_slice entry, bind_ok, ex.less good gr, decide_eq_true_eq]
    by_cases smaller : rat f < rat r
    · refine ⟨i, by simp [smaller], f, found, good, ⟨w, by simp⟩, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact smaller.le.trans (least x h)
      · rw [List.mem_singleton.mp h]
    · refine ⟨p, by simp [smaller], r, entry, gr, ⟨v, List.mem_append_left _ mem⟩, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact least x h
      · rw [List.mem_singleton.mp h]
        exact le_of_not_gt smaller

private theorem total_append (xs ys : List Class) : total (xs ++ ys) = total xs + total ys := by
  simp [total]

private theorem scan (ex : Exact a) (ws : Slice U64) (fs : Slice Q)
    (same : fs.val.length = ws.val.length) (good : ∀ x ∈ fs.val, Good x)
    {v : Q} (time : Good v) (i : Usize) (xs : List Class) (n : Big) (j : Option Usize)
    (sum : nat n = total xs) (least : Minimum fs xs j) :
    ∃ m k, wfq.frontier_loop a ws fs v n j i = ok (m, k) ∧
      let all := xs ++ active (rat v) ((records ws fs).drop i.val)
      nat m = total all ∧ Minimum fs all k := by
  rw [wfq.frontier_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rename_i past
    have ended : (records ws fs).drop i.val = [] := List.drop_eq_nil_of_le (by
      simp [records, ← same, le_of_not_gt past])
    exact ⟨n, j, rfl, by simpa [ended, active] using And.intro sum least⟩
  case isTrue =>
    rename_i h
    have hw : i.val < ws.val.length := h.trans_eq same
    let f := fs.val[i.val]
    let w := ws.val[i.val]
    have gf : Good f := good _ (List.getElem_mem h)
    have entry : fs.val[i.val]? = some f := List.getElem?_eq_getElem h
    have weight : ws.val[i.val]? = some w := List.getElem?_eq_getElem hw
    have record : (records ws fs)[i.val]? = some (rat f, w.val) := by
      simp [records, List.getElem?_zip_eq_some, entry, weight]
    obtain ⟨p, add, inc⟩ := increment h
    have rows : (records ws fs).drop i.val =
        (rat f, w.val) :: (records ws fs).drop p.val := by
      obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp record
      rw [List.drop_eq_getElem_cons bound, value, inc]
    simp only [read_slice entry, bind_ok, ex.less time gf, decide_eq_true_eq, rows]
    by_cases live : rat v < rat f
    · obtain ⟨b, incw, bw⟩ := ex.increase n w
      obtain ⟨k, chooseK, minK⟩ := choose ex least entry gf w.val
      have sumK : nat b = total (xs ++ [(rat f,w.val)]) := by
        rw [bw, sum, total_append]; simp [total]
      obtain ⟨m, l, run, rest⟩ := scan ex ws fs same good time p _ b _ sumK minK
      refine ⟨m, l, ?_, ?_⟩
      · simp only [ite_eq_left live, read_slice weight, bind_ok, incw, add]
        cases j with
        | none =>
          have eq : i = k := by simpa only [ok.injEq] using chooseK
          rw [← eq] at run
          simpa only [bind_ok, uncurry] using run
        | some j =>
          simp only at chooseK
          simpa only [chooseK, bind_ok, uncurry] using run
      · simpa [active, live] using rest
    · obtain ⟨m, l, run, rest⟩ := scan ex ws fs same good time p xs n j sum least
      exact ⟨m, l, by simpa [live, add] using run, by simpa [active, live] using rest⟩
termination_by fs.val.length - i.val
decreasing_by all_goals omega

theorem frontier_refines (ex : Exact a) (ws : Slice U64) (fs : Slice Q)
    (same : fs.val.length = ws.val.length) (good : ∀ x ∈ fs.val, Good x)
    {v : Q} (time : Good v) :
    ∃ m k, wfq.frontier a ws fs v = ok (m, k) ∧
      nat m = total (active (rat v) (records ws fs)) ∧
      Minimum fs (active (rat v) (records ws fs)) k := by
  obtain ⟨z, init, zero⟩ := ex.natural 0#u64
  obtain ⟨m, k, run, spec⟩ := scan ex ws fs same good time 0#usize [] z none zero rfl
  exact ⟨m, k, by simpa [wfq.frontier, init] using run, by simpa using spec⟩

end WfqProof
