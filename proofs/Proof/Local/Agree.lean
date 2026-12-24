import Proof.Dispatch.Local
import Proof.Dispatch.Completion

/-! # Two calls that both return

`Agree R m m'`: if both calls return, `R` relates their results. The rules below walk through two
calls of one function on two states. A call that fails or runs forever makes the statement true. -/

namespace LocalProof

open Aeneas Aeneas.Std Result
open DispatchProof.Completion (bound same)

variable {α β γ δ σ τ E F : Type}

/-- **If both calls return, `R` relates their results.** -/
def Agree (R : α → β → Prop) (m : Result α) (m' : Result β) : Prop := ∀ a b, m = ok a → m' = ok b → R a b

/-- `Q` relates the values of two Rust results, unless one of them is an error. -/
def Both (Q : α → β → Prop) (r : core.result.Result α E) (r' : core.result.Result β F) : Prop :=
  ∀ a b, r = .Ok a → r' = .Ok b → Q a b

/-- The same for functions that also return a state. -/
def Step (Q : α → β → σ → τ → Prop) (x : core.result.Result α E × σ) (y : core.result.Result β F × τ) : Prop :=
  Both (fun a b => Q a b x.2 y.2) x.1 y.1

theorem Both.left {Q : α → β → Prop} {e : E} {r : core.result.Result β F} : Both Q (.Err e) r := fun _ _ h => nomatch h
theorem Both.right {Q : α → β → Prop} {e : F} {r : core.result.Result α E} : Both Q r (.Err e) := fun _ _ _ h => nomatch h
theorem Step.left {Q : α → β → σ → τ → Prop} {e : E} {s : σ} {y : core.result.Result β F × τ} : Step Q (.Err e, s) y := Both.left
theorem Step.right {Q : α → β → σ → τ → Prop} {e : F} {s : τ} {x : core.result.Result α E × σ} : Step Q x (.Err e, s) := Both.right

namespace Agree
variable {R : α → β → Prop} {m : Result α} {m' : Result β}

theorem ret {a : α} {b : β} (h : R a b) : Agree R (ok a) (ok b) := fun _ _ x y => same x ▸ same y ▸ h
theorem left {a : α} (h : ∀ b, R a b) : Agree R (ok a) m' := fun _ b x _ => same x ▸ h b
theorem right {b : β} (h : ∀ a, R a b) : Agree R m (ok b) := fun a _ _ y => same y ▸ h a
theorem failed {e : Error} : Agree R (fail e) m' := fun _ _ x => by simp at x
theorem failed' {e : Error} {k : γ → Result α} : Agree R (Std.bind (fail e) k) m' := fun _ _ x => by
  obtain ⟨_, x, _⟩ := bound x; simp at x

theorem okL {a : γ} {k : γ → Result α} (h : Agree R (k a) m') : Agree R (Std.bind (ok a) k) m' := by
  have eq := bind_tc_ok a k
  exact fun _ _ x => h _ _ (eq.symm.trans x)
theorem okR {a : γ} {k : γ → Result β} (h : Agree R m (k a)) : Agree R m (Std.bind (ok a) k) := by
  have eq := bind_tc_ok a k
  exact fun _ _ x y => h _ _ x (eq.symm.trans y)
theorem assocL {p : Result γ} {f : γ → Result δ} {k : δ → Result α}
    (h : Agree R (Std.bind p fun x => Std.bind (f x) k) m') : Agree R (Std.bind (Std.bind p f) k) m' := fun _ _ x => by
  obtain ⟨_, one, two⟩ := bound x
  obtain ⟨_, three, four⟩ := bound one
  refine h _ _ ?_
  rw [three]
  refine (bind_tc_ok _ _).trans ?_
  rw [four]; exact (bind_tc_ok _ _).trans two
theorem assocR {p : Result γ} {f : γ → Result δ} {k : δ → Result β}
    (h : Agree R m (Std.bind p fun x => Std.bind (f x) k)) : Agree R m (Std.bind (Std.bind p f) k) := fun _ _ x y => by
  obtain ⟨_, one, two⟩ := bound y
  obtain ⟨_, three, four⟩ := bound one
  refine h _ _ x ?_
  rw [three]
  refine (bind_tc_ok _ _).trans ?_
  rw [four]; exact (bind_tc_ok _ _).trans two
theorem tail (h : Agree R (Std.bind m ok) (Std.bind m' ok)) : Agree R m m' := fun _ _ x y => by
  subst x y; exact h _ _ (bind_tc_ok _ _) (bind_tc_ok _ _)

/-- Both calls take the same step. -/
theorem both {p : Result γ} {k : γ → Result α} {k' : γ → Result β} (h : ∀ a, p = ok a → Agree R (k a) (k' a)) :
    Agree R (Std.bind p k) (Std.bind p k') := fun _ _ x y => by
  obtain ⟨_, one, two⟩ := bound x
  obtain ⟨_, one', two'⟩ := bound y
  cases same (one.symm.trans one'); exact h _ one _ _ two two'

/-- One call takes a step alone: it is on its way to an error. -/
theorem skipL {p : Result γ} {k : γ → Result α} (h : ∀ a, Agree R (k a) m') : Agree R (Std.bind p k) m' := fun _ _ x y => by
  obtain ⟨_, _, two⟩ := bound x; exact h _ _ _ two y
theorem skipR {p : Result γ} {k : γ → Result β} (h : ∀ a, Agree R m (k a)) : Agree R m (Std.bind p k) := fun _ _ x y => by
  obtain ⟨_, _, two⟩ := bound y; exact h _ _ _ x two
theorem splitL {c : Prop} [Decidable c] {p q : Result α} (y : Agree R p m') (z : Agree R q m') : Agree R (if c then p else q) m' := by
  split <;> assumption
theorem splitR {c : Prop} [Decidable c] {p q : Result β} (y : Agree R m p) (z : Agree R m q) : Agree R m (if c then p else q) := by
  split <;> assumption

/-- The steps differ, and `S` relates their results. -/
theorem call {S : γ → δ → Prop} {p : Result γ} {p' : Result δ} {k : γ → Result α} {k' : δ → Result β}
    (s : Agree S p p') (h : ∀ a b, S a b → Agree R (k a) (k' b)) : Agree R (Std.bind p k) (Std.bind p' k') := fun _ _ x y => by
  obtain ⟨_, one, two⟩ := bound x
  obtain ⟨_, one', two'⟩ := bound y
  exact h _ _ (s _ _ one one') _ _ two two'

variable {T T' : Type}

/-- The same for calls with a Rust result. An error in one of them is followed on its own. -/
theorem attempt {Q : T → T' → Prop} {p : Result (core.result.Result T E)} {p' : Result (core.result.Result T' F)}
    {k : core.result.Result T E → Result α} {k' : core.result.Result T' F → Result β} (s : Agree (Both Q) p p')
    (h : ∀ a b, Q a b → Agree R (k (.Ok a)) (k' (.Ok b))) (l : ∀ e r, Agree R (k (.Err e)) (k' r))
    (r : ∀ a e, Agree R (k (.Ok a)) (k' (.Err e))) : Agree R (Std.bind p k) (Std.bind p' k') :=
  call s fun a b q => match a, b with
    | .Ok a, .Ok b => h a b (q a b rfl rfl)
    | .Err e, x => l e x
    | .Ok a, .Err e => r a e

theorem step {Q : T → T' → σ → τ → Prop} {p : Result (core.result.Result T E × σ)}
    {p' : Result (core.result.Result T' F × τ)} {k : core.result.Result T E × σ → Result α}
    {k' : core.result.Result T' F × τ → Result β} (s : Agree (Step Q) p p')
    (h : ∀ a b x y, Q a b x y → Agree R (k (.Ok a, x)) (k' (.Ok b, y))) (l : ∀ e x y, Agree R (k (.Err e, x)) (k' y))
    (r : ∀ a x e y, Agree R (k (.Ok a, x)) (k' (.Err e, y))) : Agree R (Std.bind p k) (Std.bind p' k') :=
  call s fun a b q => match a, b with
    | (.Ok a, x), (.Ok b, y) => h a b x y (q a b rfl rfl)
    | (.Err e, x), y => l e x y
    | (.Ok a, x), (.Err e, y) => r a x e y

section choice
variable {c : Prop} [Decidable c] {n : Result α} {n' : Result β}

theorem yes (h : c) (s : Agree R m m') : Agree R (if c then m else n) (if c then m' else n') := by rwa [ite_eq_left h, ite_eq_left h]
theorem no (h : ¬c) (s : Agree R n n') : Agree R (if c then m else n) (if c then m' else n') := by rwa [ite_eq_right h, ite_eq_right h]
theorem choice (y : c → Agree R m m') (z : ¬c → Agree R n n') : Agree R (if c then m else n) (if c then m' else n') :=
  if h : c then yes h (y h) else no h (z h)

variable {p q : Result γ} {p' q' : Result δ} {k : γ → Result α} {k' : δ → Result β}

theorem yes' (h : c) (s : Agree R (Std.bind p k) (Std.bind p' k')) :
    Agree R (Std.bind (if c then p else q) k) (Std.bind (if c then p' else q') k') := by rwa [ite_eq_left h, ite_eq_left h]
theorem no' (h : ¬c) (s : Agree R (Std.bind q k) (Std.bind q' k')) :
    Agree R (Std.bind (if c then p else q) k) (Std.bind (if c then p' else q') k') := by rwa [ite_eq_right h, ite_eq_right h]
theorem choice' (y : c → Agree R (Std.bind p k) (Std.bind p' k')) (z : ¬c → Agree R (Std.bind q k) (Std.bind q' k')) :
    Agree R (Std.bind (if c then p else q) k) (Std.bind (if c then p' else q') k') :=
  if h : c then yes' h (y h) else no' h (z h)

end choice

theorem mono {S : α → β → Prop} (h : Agree S m m') (i : ∀ a b, S a b → R a b) : Agree R m m' :=
  fun _ _ x y => i _ _ (h _ _ x y)

/-! ## Loops

A loop is the limit of its unfoldings, and `Agree` holds of a limit if it holds of each of them.
`any` is the partial-correctness rule of Aeneas for programs whose failures are of no interest. -/

private abbrev any : Data.Coinductive.EffectWP RustEffect := ⟨Unit, fun _ _ _ => True⟩

private instance : any.Monotonic := ⟨fun _ _ _ => trivial⟩
private instance : any.Conjunctive := ⟨fun _ _ _ => trivial⟩

section ends

unseal Result

/-- `p` holds of the result, if there is one. -/
private def Ends (x : Result α) (p : α → Prop) : Prop :=
  Data.Coinductive.DWLP any x (fun a _ => p a) ()

private theorem ends (x : Result α) (p : α → Prop) : Ends x p ↔ ∀ a, x = ok a → p a := by
  cases x with
  | ret a =>
    exact ⟨fun h b eq => same eq ▸ Data.Coinductive.DWLP.ret_iff.mp h, fun h => Data.Coinductive.DWLP.ret_iff.mpr (h a rfl)⟩
  | div => exact ⟨fun _ _ eq => by simp at eq, fun _ => Data.Coinductive.DWLP.div⟩
  | vis e k => exact ⟨fun _ _ eq => by simp at eq, fun _ => Data.Coinductive.DWLP.vis trivial⟩

/-- A statement about the result of a loop holds if it holds of each unfolding. -/
theorem of_result (p : α → Prop) : Lean.Order.admissible fun x : Result α => ∀ a, x = ok a → p a := by
  have eq : (fun x : Result α => ∀ a, x = ok a → p a) = fun x => Ends x p := funext fun x => propext (ends x p).symm
  rw [eq]; exact Data.Coinductive.DWLP.admissible any _ ()

theorem admits (m' : Result β) : Lean.Order.admissible fun x : Result α => Agree R x m' := by
  have eq : (fun x : Result α => Agree R x m') = fun x => Ends x fun a => ∀ b, m' = ok b → R a b :=
    funext fun x => propext ⟨fun h => (ends ..).mpr fun a run b => h a b run, fun h a b run => (ends ..).mp h a run b⟩
  rw [eq]; exact Data.Coinductive.DWLP.admissible any _ ()

end ends

theorem loop₁ {ι : Type} {R : ι → α → β → Prop} {m' : ι → Result β} :
    Lean.Order.admissible fun f : ι → Result α => ∀ i, Agree (R i) (f i) (m' i) :=
  Lean.Order.admissible_pi _ fun i => Lean.Order.admissible_apply (fun _ x => Agree (R i) x (m' i)) i (admits _)

theorem loop₂ {ι κ : Type} {R : ι → κ → α → β → Prop} {m' : ι → κ → Result β} :
    Lean.Order.admissible fun f : ι → κ → Result α => ∀ i j, Agree (R i j) (f i j) (m' i j) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → Result α) => ∀ j, Agree (R i j) (g j) (m' i j)) i loop₁

theorem loop₃ {ι κ υ : Type} {R : ι → κ → υ → α → β → Prop} {m' : ι → κ → υ → Result β} :
    Lean.Order.admissible fun f : ι → κ → υ → Result α => ∀ i j k, Agree (R i j k) (f i j k) (m' i j k) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → υ → Result α) => ∀ j k, Agree (R i j k) (g j k) (m' i j k)) i loop₂

/-- The second program has an argument of its own, related to those of the first. -/
theorem loop₂' {ι κ υ : Type} {q : ι → κ → υ → Prop} {R : ι → κ → υ → α → β → Prop} {m' : ι → κ → υ → Result β} :
    Lean.Order.admissible fun f : ι → κ → Result α => ∀ i j k, q i j k → Agree (R i j k) (f i j) (m' i j k) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → Result α) => ∀ j k, q i j k → Agree (R i j k) (g j) (m' i j k)) i <|
    Lean.Order.admissible_pi _ fun j =>
      Lean.Order.admissible_apply (fun _ x => ∀ k, q i j k → Agree (R i j k) x (m' i j k)) j <|
      Lean.Order.admissible_pi _ fun _ => Lean.Order.admissible_pi _ fun _ => admits _

theorem loop₃' {ι κ υ τ : Type} {q : ι → κ → υ → τ → Prop} {R : α → β → Prop} {m' : ι → κ → υ → τ → Result β} :
    Lean.Order.admissible fun f : ι → κ → υ → Result α => ∀ i j k t, q i j k t → Agree R (f i j k) (m' i j k t) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → υ → Result α) => ∀ j k t, q i j k t → Agree R (g j k) (m' i j k t)) i loop₂'

theorem loop₄' {ι κ υ τ ω : Type} {q : ι → κ → υ → τ → ω → Prop} {R : α → β → Prop} {m' : ι → κ → υ → τ → ω → Result β} :
    Lean.Order.admissible fun f : ι → κ → υ → τ → Result α => ∀ i j k t u, q i j k t u → Agree R (f i j k t) (m' i j k t u) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → υ → τ → Result α) => ∀ j k t u, q i j k t u → Agree R (g j k t) (m' i j k t u)) i loop₃'

end Agree
end LocalProof
