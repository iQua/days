import Lean

/-!
# Stepping a checker's `do` block

The checkers' `do` blocks bind each continuation once and use it in every branch. These rules
run one action at a time and keep a continuation as a variable, so no proof copies it. Expanding
the continuations instead makes the terms grow with the number of paths through the block.
-/

namespace GuardStep

variable {α β : Type} {P : β → Prop}

/-- Name a bound value or continuation. -/
theorem named {γ : Type} {v : γ} {b : γ → β} (h : ∀ x, x = v → P (b x)) :
    P (have x := v; b x) := h v rfl

theorem bound {γ δ : Type} {Q : Except String δ → Prop} {e : Except String γ}
    {k : γ → Except String δ} {a : γ} (he : e = .ok a) (h : Q (k a)) : Q (e >>= k) := by
  subst he; exact h

theorem yes {c : Prop} [Decidable c] {a b : β} (hc : c) (h : P a) : P (if c then a else b) := by
  rw [ite_eq_left hc]; exact h

theorem no {c : Prop} [Decidable c] {a b : β} (hc : ¬ c) (h : P b) : P (if c then a else b) := by
  rw [ite_eq_right hc]; exact h

/-- The block ends in an error. -/
def Fails (e : Except String α) : Prop := ∃ x, e = .error x

theorem fails (x : String) : Fails (.error x : Except String α) := ⟨x, rfl⟩

open Lean Elab Tactic Meta in
/-- The goal as a motive applied to a block whose first binding is `(name, type, value, body)`.
The block is the goal's last argument, or its left side when the goal is an equation. -/
private meta def binding (goal : MVarId) :
    MetaM (Expr × Name × Expr × Expr × Expr) := do
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  let (motive, block) ← match type.eq? with
    | some (_, lhs, rhs) =>
      pure (← withLocalDeclD `y (← inferType lhs) fun y => do mkLambdaFVars #[y] (← mkEq y rhs), lhs)
    | none => match type with
      | .app motive block => pure (motive, block)
      | _ => throwError "no block"
  let .letE n t v b _ := block.consumeMData | throwError "the block has no binding"
  return (motive, n, t, v, b)

open Lean Elab Tactic Meta in
/-- `step_let x h` names the block's first binding `x`, with `h : x = value`. Unification alone may
reduce the binding instead. -/
elab "step_let " x:ident h:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let (motive, n, t, v, b) ← binding goal
  let next ← withLocalDeclD x.getId t fun y => do
    withLocalDeclD h.getId (← mkEq y v) fun e =>
      mkForallFVars #[y, e] (motive.beta #[b.instantiate1 y])
  let next ← mkFreshExprSyntheticOpaqueMVar next
  goal.assign (← mkAppOptM ``GuardStep.named
    #[none, some motive, some t, some v, some (.lam n t b .default), some next])
  let (_, goal) ← next.mvarId!.introNP 2
  replaceMainGoal [goal]

open Lean Elab Tactic Meta in
/-- Put the first bound value in its place. -/
elab "step_value" : tactic => withMainContext do
  let goal ← getMainGoal
  let (motive, _, _, v, b) ← binding goal
  replaceMainGoal [← goal.replaceTargetDefEq (motive.beta #[b.instantiate1 v])]

end GuardStep
