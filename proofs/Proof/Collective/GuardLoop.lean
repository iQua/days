/-! Loops of the declaration reader that append derived stages, as a `mapM` over a list. -/

namespace CollectiveGuard

/-- A loop whose body appends the records that `out` returns. -/
theorem gather {α γ : Type} (xs : List α) (step : α → Array γ → Except String (ForInStep (Array γ)))
    (out : α → Except String (List γ))
    (agrees : ∀ x ∈ xs, ∀ a, step x a = (fun v => .yield (a ++ v.toArray)) <$> out x)
    (prior : Array γ) :
    forIn xs prior step = (fun ys => prior ++ ys.flatten.toArray) <$> xs.mapM out := by
  induction xs generalizing prior with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons, List.mapM_cons, agrees x (by simp)]
    have rest := fun a => ih (fun y hy => agrees y (List.mem_cons_of_mem x hy)) a
    cases hv : out x with
    | error _ => rfl
    | ok v =>
      change forIn xs (prior ++ v.toArray) step = _
      rw [rest]
      cases hm : xs.mapM out with
      | error _ => rfl
      | ok ys =>
        change Except.ok (ε := String) (prior ++ v.toArray ++ ys.flatten.toArray) =
          .ok (prior ++ (v :: ys).flatten.toArray)
        simp

theorem gather_range {γ : Type} (n : Nat) (step : Nat → Array γ → Except String (ForInStep (Array γ)))
    (out : Nat → Except String (List γ))
    (agrees : ∀ x < n, ∀ a, step x a = (fun v => .yield (a ++ v.toArray)) <$> out x)
    (prior : Array γ) :
    forIn [0:n] prior step = (fun ys => prior ++ ys.flatten.toArray) <$> (List.range n).mapM out := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  exact gather _ step out (fun x hx => agrees x (List.mem_range.mp hx)) prior

theorem mapM_flatMap {α β γ : Type} (xs : List α) (f : α → List β) (g : β → Except String γ) :
    (xs.flatMap f).mapM g = List.flatten <$> xs.mapM fun x => (f x).mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.mapM_append, List.mapM_cons, ih]
    cases (f x).mapM g with
    | error _ => rfl
    | ok _ => cases xs.mapM fun x => (f x).mapM g <;> rfl

theorem mapM_flatten {α γ : Type} (xs : List α) (f : α → Except String (List (List γ))) :
    (xs.mapM fun x => List.flatten <$> f x) = (fun ys => ys.map List.flatten) <$> xs.mapM f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, ih]
    cases f x with
    | error _ => rfl
    | ok _ => cases xs.mapM f <;> rfl

theorem range_list {σ : Type} (a n : Nat) (s : σ) (step : Nat → σ → Except String (ForInStep σ)) :
    forIn [a:n] s step = forIn (List.range' a (n - a)) s step := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

/-- The body handles the items `items x` in order. -/
theorem gather_flat {α β γ : Type} (xs : List α) (items : α → List β) (out : β → Except String γ)
    (step : α → Array γ → Except String (ForInStep (Array γ)))
    (agrees : ∀ x ∈ xs, ∀ a, step x a = (fun v => .yield (a ++ v.toArray)) <$> (items x).mapM out)
    (prior : Array γ) :
    forIn xs prior step = (fun ys => prior ++ ys.toArray) <$> (xs.flatMap items).mapM out := by
  rw [gather xs step (fun x => (items x).mapM out) agrees, mapM_flatMap]
  cases xs.mapM fun x => (items x).mapM out <;> rfl

theorem gather_one {α β γ : Type} (xs : List α) (item : α → β) (out : β → Except String γ)
    (step : α → Array γ → Except String (ForInStep (Array γ)))
    (agrees : ∀ x ∈ xs, ∀ a, step x a = (fun v => .yield (a.push v)) <$> out (item x))
    (prior : Array γ) :
    forIn xs prior step = (fun ys => prior ++ ys.toArray) <$> (xs.map item).mapM out := by
  rw [gather_flat xs (fun x => [item x]) out step (fun x hx a => ?_) prior, ← List.map_eq_flatMap]
  · rw [agrees x hx a, List.mapM_cons]
    cases out (item x) with
    | error _ => rfl
    | ok v => simp

end CollectiveGuard
