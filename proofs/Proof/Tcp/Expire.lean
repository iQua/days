import Proof.Tcp.Timeout

/-! First matching flow in the host generator table. A stale expiry
leaves the entire table unchanged. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime

set_option maxHeartbeats 700000

abbrev Table := Slice Gen

def Skipped (gs : Table) (e : Expiry) (n : ℕ) : Prop :=
  ∀ j, j < n → ∀ g, gs.val[j]? = some g → fires e g = false

def First (gs : Table) (node : Node) (e : Expiry) (gs' : Table) : Option Hit → Prop
  | none => gs' = gs ∧ Skipped gs e gs.val.length
  | some r => ∃ (j : Usize), ∃ g g', Skipped gs e j.val ∧ gs.val[j.val]? = some g ∧
      fires e g = true ∧ LossResult g node e r g' ∧ gs' = gs.set j g'

theorem expire_loop (gs : Table) (node : Node) (e : Expiry)
    (good : ∀ g ∈ gs.val, Good g) (i : Usize) (le : i.val ≤ gs.val.length)
    (done : Skipped gs e i.val) :
    ∃ r gs', scalar.tcp.expire_loop gs node e i = ok (r, gs') ∧ First gs node e gs' r := by
  rw [scalar.tcp.expire_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    have eq : i.val = gs.val.length := by omega
    exact ⟨none, gs, rfl, rfl, eq ▸ done⟩
  case isTrue =>
    rename_i lt
    let g := gs.val[i.val]
    have slot : gs.val[i.val]? = some g := List.getElem?_eq_getElem lt
    have get : gs.index_mut_usize i = ok (g, gs.set i) := by
      simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq, slot]
    simp only [get, bind_ok, uncurry]
    cases hit : fires e g with
    | true =>
      obtain ⟨r, g', hit', prop⟩ := timeout g node e (good g (List.getElem_mem lt)) hit
      exact ⟨some r, gs.set i g', by
        simp only [hit', bind_ok, uncurry, core.option.Option.is_some, Option.isSome, ↓reduceIte],
        i, g, g', done, slot, hit, prop, rfl⟩
    | false =>
      obtain ⟨j, add, step⟩ :=
        Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at step
      have same : gs.set i g = gs := by
        rw [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]
      have skip : Skipped gs e j.val := by
        intro k hk x hx
        by_cases h : k = i.val
        · subst k
          rw [slot, Option.some.injEq] at hx
          exact hx ▸ hit
        exact done k (by omega) x hx
      simp only [timeout_miss _ _ _ hit, bind_ok, uncurry, core.option.Option.is_some, Option.isSome,
        Bool.false_eq_true, ↓reduceIte, add, same]
      exact expire_loop gs node e good j (by omega) skip
termination_by gs.val.length - i.val
decreasing_by omega

theorem expire (gs : Table) (node : Node) (e : Expiry) (good : ∀ g ∈ gs.val, Good g) :
    ∃ r gs', scalar.tcp.expire gs node e = ok (r, gs') ∧ First gs node e gs' r :=
  expire_loop gs node e good 0#usize (by simp) (by intro j h; simp at h)

end TcpProof.Host
