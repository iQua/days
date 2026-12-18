import Proof.TcpLedger.Funs

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger

abbrev Rows (V : Type) := List (U64 × V)

variable {V : Type}

def Ordered (xs : Rows V) : Prop :=
  xs.Pairwise (fun a b => a.1.val < b.1.val)

def lower (k : U64) (xs : Rows V) := xs.filter fun x => decide (x.1.val < k.val)
def upper (k : U64) (xs : Rows V) := xs.filter fun x => decide (k.val < x.1.val)
def retain (k : U64) (xs : Rows V) := xs.filter fun x => decide (k.val ≤ x.1.val)
def lookup (k : U64) (xs : Rows V) :=
  (xs.find? fun x => decide (x.1.val = k.val)).map Prod.snd

def update (k : U64) (v : Option V) (xs : Rows V) : Rows V :=
  lower k xs ++ (v.map (k, ·)).toList ++ upper k xs

def KeyOrder (o : core.cmp.Ord U64) : Prop :=
  ∀ a b, o.cmp a b = ok (compare a.val b.val)

theorem flow_order : KeyOrder event.FlowId.Insts.CoreCmpOrd := by
  exact fun _ _ => rfl

theorem sequence_order : KeyOrder core.cmp.OrdU64 := by
  exact fun _ _ => rfl

private theorem above {k : U64} {xs : Rows V} (h : ∀ x ∈ xs, k.val < x.1.val) :
    lower k xs = [] ∧ upper k xs = xs ∧ retain k xs = xs ∧
    (xs.find? fun x => decide (x.1.val = k.val)) = none := by
  refine ⟨List.filter_eq_nil_iff.mpr ?_, List.filter_eq_self.mpr ?_,
    List.filter_eq_self.mpr ?_, List.find?_eq_none.mpr ?_⟩
  all_goals intro x hx; have := h x hx; simp only [decide_eq_true_eq]; omega

private theorem below {k : U64} {xs : Rows V} (h : ∀ x ∈ xs, x.1.val < k.val) :
    lower k xs = xs ∧ upper k xs = [] ∧
    (xs.find? fun x => decide (x.1.val = k.val)) = none := by
  refine ⟨List.filter_eq_self.mpr ?_, List.filter_eq_nil_iff.mpr ?_, List.find?_eq_none.mpr ?_⟩
  all_goals intro x hx; have := h x hx; simp only [decide_eq_true_eq]; omega

/-- For both extracted key types the search has an exact three-way
    decomposition, with equality retained by the right side of split_off. -/
theorem locate_spec {o : core.cmp.Ord U64} (ho : KeyOrder o)
    (k : U64) (xs : Rows V) (hs : Ordered xs) :
    locate (core.borrow.Borrow.Blanket U64) o k xs =
      ok ⟨lower k xs, (lookup k xs).map (k, ·), upper k xs⟩ ∧
    xs = lower k xs ++ retain k xs ∧
    retain k xs = ((lookup k xs).map (k, ·)).toList ++ upper k xs := by
  induction xs with
  | nil => simp [locate, lower, upper, retain, lookup]
  | cons x xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨he, h₁, h₂⟩ := ih ht
    rcases x with ⟨a, v⟩
    simp only [locate, core.borrow.Borrow.Blanket.borrow, bind_ok, ho a k]
    rcases Nat.lt_trichotomy a.val k.val with h | h | h
    · rw [compare_lt_iff_lt.mpr h]
      unfold lower upper retain lookup at *
      simp [he, h, h.ne, Nat.not_le.mpr h, Nat.not_lt.mpr h.le]
      simpa only [Option.map_map] using And.intro h₁ h₂
    · have heq := (UScalar.eq_equiv _ _).mpr h
      subst a
      obtain ⟨hl, hu, hr, _⟩ := above (k := k) ha
      unfold lower upper retain lookup at *
      simp [hl, hu, hr]
    · rw [compare_gt_iff_gt.mpr h]
      have hall : ∀ x ∈ (a, v) :: xs, k.val < x.1.val := by
        exact List.forall_mem_cons.mpr ⟨h, fun x hx => h.trans (ha x hx)⟩
      obtain ⟨hl, hu, hr, hn⟩ := above hall
      simp only [hl, hu, hr, lookup, hn, Option.map_none, Option.toList_none, List.nil_append]
      exact ⟨trivial, trivial, trivial⟩

theorem update_same (k : U64) (xs : Rows V) (hs : Ordered xs) :
    update k (lookup k xs) xs = xs := by
  obtain ⟨_, he, h⟩ := locate_spec sequence_order k xs hs
  rw [h] at he
  exact (List.append_assoc _ _ _).trans he.symm

theorem update_spec (k : U64) (v : Option V) (xs : Rows V) :
    lower k (update k v xs) = lower k xs ∧
    lookup k (update k v xs) = v ∧
    upper k (update k v xs) = upper k xs := by
  have hl : ∀ x ∈ lower k xs, x.1.val < k.val :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hu : ∀ x ∈ upper k xs, k.val < x.1.val :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨h₁, h₂, h₃⟩ := below hl
  obtain ⟨h₄, h₅, _, h₆⟩ := above hu
  simp only [lower, upper] at h₁ h₂ h₃ h₄ h₅ h₆
  cases v <;> simp [update, lower, upper, lookup, List.find?_append, h₁, h₂, h₃, h₄, h₅, h₆]

theorem update_twice (k : U64) (v w : Option V) (xs : Rows V) :
    update k w (update k v xs) = update k w xs := by
  obtain ⟨hl, _, hu⟩ := update_spec k v xs
  unfold update at *
  rw [hl, hu]

theorem update_ordered (k : U64) (v : Option V) (xs : Rows V) (hs : Ordered xs) :
    Ordered (update k v xs) := by
  have hl : ∀ x ∈ lower k xs, x.1.val < k.val :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hu : ∀ x ∈ upper k xs, k.val < x.1.val :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have h₁ : Ordered (lower k xs) := hs.filter _
  have h₂ : Ordered (upper k xs) := hs.filter _
  unfold update Ordered
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨h₁, ?_, ?_⟩
  · cases v with
    | none => exact h₂
    | some v => exact List.pairwise_cons.mpr ⟨hu, h₂⟩
  · intro x hx y hy
    have hx' := hl x hx
    rcases List.mem_append.mp hy with hy | hy
    · cases v with
      | none => simp at hy
      | some v =>
        have he : y = (k, v) := List.mem_singleton.mp hy
        exact he ▸ hx'
    · exact hx'.trans (hu y hy)

theorem lookup_other (k q : U64) (v : Option V) (xs : Rows V) (hs : Ordered xs)
    (hne : q ≠ k) : lookup q (update k v xs) = lookup q xs := by
  have hn : k.val ≠ q.val := mt (UScalar.eq_equiv _ _).mpr (Ne.symm hne)
  conv => rhs; rw [← update_same k xs hs]
  generalize lookup k xs = w
  cases v <;> cases w <;> simp [update, lookup, List.find?_append, hn]

end TcpLedgerProof
