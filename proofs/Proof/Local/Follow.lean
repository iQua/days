import Proof.Local.Agree

/-! # The second call returns when the first one does

`Agree` speaks of two calls that both return. For telemetry a call is needed that no engine runs (`Ahead.lean`), so its
return is part of the statement: `Follow r m m'` says that `m'` returns if `m` returns a result that is no error. The
rules are those of `Agree`; there is none that follows the second call alone. -/

namespace LocalProof

open Aeneas Aeneas.Std Result
open DispatchProof.Completion (bound same)

section follow
variable {α β γ δ σ τ E F : Type}

/-- Which results count, and how two results that count are related. -/
structure Rel (α β : Type) where
  good : α → Prop
  rel : α → β → Prop

def Good (r : core.result.Result α E) : Prop := ∃ a, r = .Ok a
def Calls (R : α → β → Prop) : Rel α β := ⟨fun _ => True, R⟩
def Tries (Q : α → β → Prop) : Rel (core.result.Result α E) (core.result.Result β F) := ⟨Good, fun x y => ∃ a b, x = .Ok a ∧ y = .Ok b ∧ Q a b⟩
def Steps (Q : α → β → σ → τ → Prop) : Rel (core.result.Result α E × σ) (core.result.Result β F × τ) :=
  ⟨fun x => Good x.1, fun x y => ∃ a b, x.1 = .Ok a ∧ y.1 = .Ok b ∧ Q a b x.2 y.2⟩

/-- **If the first call returns a result that is no error, the second one does too, and `r` relates the two.** -/
def Follow (r : Rel α β) (m : Result α) (m' : Result β) : Prop := ∀ a, m = ok a → r.good a → ∃ b, m' = ok b ∧ r.rel a b

namespace Follow
variable {R : Rel α β} {m : Result α} {m' : Result β}

theorem plain {S : α → β → Prop} (h : Agree S m m') (runs : ∀ a, m = ok a → ∃ b, m' = ok b) : Follow (Calls S) m m' := fun a x _ => by
  obtain ⟨b, y⟩ := runs a x; exact ⟨b, y, h _ _ x y⟩
theorem agreeS {T T' : Type} {Q : T → T' → σ → τ → Prop} {p : Result (core.result.Result T E × σ)} {p' : Result (core.result.Result T' F × τ)} (h : Follow (Steps Q) p p') : Agree (Step Q) p p' :=
  fun _ _ x y a b i j => by
    obtain ⟨_, z, a', b', i', j', q⟩ := h _ x ⟨a, i⟩
    cases same (z.symm.trans y); cases i.symm.trans i'; cases j.symm.trans j'; exact q

theorem stopT {Q : γ → δ → Prop} {e : E} {m' : Result (core.result.Result δ F)} : Follow (Tries Q) (ok (.Err e)) m' := fun _ x g => by cases same x; obtain ⟨_, h⟩ := g; cases h
theorem stopS {Q : γ → δ → σ → τ → Prop} {e : E} {s : σ} {m' : Result (core.result.Result δ F × τ)} : Follow (Steps Q) (ok (.Err e, s)) m' := fun _ x g => by cases same x; obtain ⟨_, h⟩ := g; cases h
theorem retP {S : α → β → Prop} {a : α} {b : β} (h : S a b) : Follow (Calls S) (ok a) (ok b) := fun _ x _ => ⟨b, rfl, same x ▸ h⟩
theorem retT {Q : γ → δ → Prop} {a : γ} {b : δ} (h : Q a b) : Follow (Tries (E := E) (F := F) Q) (ok (.Ok a)) (ok (.Ok b)) := fun _ x _ => ⟨_, rfl, by cases same x; exact ⟨a, b, rfl, rfl, h⟩⟩
theorem retS {Q : γ → δ → σ → τ → Prop} {a : γ} {b : δ} {s : σ} {t : τ} (h : Q a b s t) : Follow (Steps (E := E) (F := F) Q) (ok (.Ok a, s)) (ok (.Ok b, t)) :=
  fun _ x _ => ⟨_, rfl, by cases same x; exact ⟨a, b, rfl, rfl, h⟩⟩
theorem failed {e : Error} : Follow R (fail e) m' := fun _ x => by simp at x
theorem failed' {e : Error} {k : γ → Result α} : Follow R (Std.bind (fail e) k) m' := fun _ x => by obtain ⟨_, x, _⟩ := bound x; simp at x
theorem okL {a : γ} {k : γ → Result α} (h : Follow R (k a) m') : Follow R (Std.bind (ok a) k) m' := by
  have eq := bind_tc_ok a k; exact fun _ x => h _ (eq.symm.trans x)
theorem okR {a : γ} {k : γ → Result β} (h : Follow R m (k a)) : Follow R m (Std.bind (ok a) k) := by
  have eq := bind_tc_ok a k; exact fun _ x g => by obtain ⟨b, y, r⟩ := h _ x g; exact ⟨b, eq.trans y, r⟩
theorem assocL {p : Result γ} {f : γ → Result δ} {k : δ → Result α} (h : Follow R (Std.bind p fun x => Std.bind (f x) k) m') : Follow R (Std.bind (Std.bind p f) k) m' := fun _ x => by
  obtain ⟨_, one, two⟩ := bound x
  obtain ⟨_, three, four⟩ := bound one
  refine h _ ?_
  rw [three]
  refine (bind_tc_ok _ _).trans ?_
  rw [four]; exact (bind_tc_ok _ _).trans two
theorem assocR {p : Result γ} {f : γ → Result δ} {k : δ → Result β} (h : Follow R m (Std.bind p fun x => Std.bind (f x) k)) : Follow R m (Std.bind (Std.bind p f) k) := fun _ x g => by
  obtain ⟨b, y, r⟩ := h _ x g
  obtain ⟨c, one, two⟩ := bound y
  obtain ⟨d, three, four⟩ := bound two
  refine ⟨b, ?_, r⟩
  have : Std.bind p f = ok d := by rw [one]; exact (bind_tc_ok _ _).trans three
  rw [this]; exact (bind_tc_ok _ _).trans four
theorem skipL {p : Result γ} {k : γ → Result α} (h : ∀ a, Follow R (k a) m') : Follow R (Std.bind p k) m' := fun _ x => by
  obtain ⟨_, _, two⟩ := bound x; exact h _ _ two
theorem splitL {c : Prop} [Decidable c] {p q : Result α} (y : Follow R p m') (z : Follow R q m') : Follow R (if c then p else q) m' := by
  split <;> assumption
theorem splitR {c : Prop} [Decidable c] {p q : Result β} (y : Follow R m p) (z : Follow R m q) : Follow R m (if c then p else q) := by
  split <;> assumption
theorem call {S : γ → δ → Prop} {p : Result γ} {p' : Result δ} {k : γ → Result α} {k' : δ → Result β}
    (s : Follow (Calls S) p p') (h : ∀ a b, S a b → Follow R (k a) (k' b)) : Follow R (Std.bind p k) (Std.bind p' k') := fun _ x g => by
  obtain ⟨_, one, two⟩ := bound x
  obtain ⟨b, one', rel⟩ := s _ one trivial
  obtain ⟨c, y, r⟩ := h _ _ rel _ two g
  exact ⟨c, by rw [one']; exact (bind_tc_ok _ _).trans y, r⟩
theorem both {p : Result γ} {k : γ → Result α} {k' : γ → Result β} (h : ∀ a, p = ok a → Follow R (k a) (k' a)) : Follow R (Std.bind p k) (Std.bind p k') :=
  call (S := fun a b => a = b ∧ p = ok a) (fun a x _ => ⟨a, x, rfl, x⟩) fun _ _ ⟨e, x⟩ => e ▸ h _ x
theorem tail (h : Follow R (Std.bind m ok) (Std.bind m' ok)) : Follow R m m' := fun _ x g => by
  obtain ⟨b, y, r⟩ := h _ (by rw [x]; exact bind_tc_ok _ _) g
  obtain ⟨_, y, z⟩ := bound y; cases same z; exact ⟨_, y, r⟩
variable {T T' : Type}
theorem attempt {Q : T → T' → Prop} {p : Result (core.result.Result T E)} {p' : Result (core.result.Result T' F)}
    {k : core.result.Result T E → Result α} {k' : core.result.Result T' F → Result β} (s : Follow (Tries Q) p p')
    (h : ∀ a b, Q a b → Follow R (k (.Ok a)) (k' (.Ok b))) (l : ∀ e m', Follow R (k (.Err e)) m') : Follow R (Std.bind p k) (Std.bind p' k') := fun _ x g => by
  obtain ⟨c, one, two⟩ := bound x
  cases c with
  | Err e => exact l e _ _ two g
  | Ok t =>
    obtain ⟨_, one', _, b, i, rfl, q⟩ := s _ one ⟨t, rfl⟩
    cases i
    obtain ⟨c, y, r⟩ := h _ _ q _ two g
    exact ⟨c, by rw [one']; exact (bind_tc_ok _ _).trans y, r⟩
theorem step {Q : T → T' → σ → τ → Prop} {p : Result (core.result.Result T E × σ)}
    {p' : Result (core.result.Result T' F × τ)} {k : core.result.Result T E × σ → Result α}
    {k' : core.result.Result T' F × τ → Result β} (s : Follow (Steps Q) p p')
    (h : ∀ a b x y, Q a b x y → Follow R (k (.Ok a, x)) (k' (.Ok b, y))) (l : ∀ e x m', Follow R (k (.Err e, x)) m') : Follow R (Std.bind p k) (Std.bind p' k') := fun _ x g => by
  obtain ⟨⟨c, z⟩, one, two⟩ := bound x
  cases c with
  | Err e => exact l e _ _ _ two g
  | Ok t =>
    obtain ⟨⟨_, w⟩, one', _, b, i, j, q⟩ := s _ one ⟨t, rfl⟩
    cases i; cases j
    obtain ⟨c, y, r⟩ := h _ _ _ _ q _ two g
    exact ⟨c, by rw [one']; exact (bind_tc_ok _ _).trans y, r⟩
section choice
variable {c : Prop} [Decidable c] {n : Result α} {n' : Result β}
theorem yes (h : c) (s : Follow R m m') : Follow R (if c then m else n) (if c then m' else n') := by rwa [ite_eq_left h, ite_eq_left h]
theorem no (h : ¬c) (s : Follow R n n') : Follow R (if c then m else n) (if c then m' else n') := by rwa [ite_eq_right h, ite_eq_right h]
theorem choice (y : c → Follow R m m') (z : ¬c → Follow R n n') : Follow R (if c then m else n) (if c then m' else n') :=
  if h : c then yes h (y h) else no h (z h)
variable {p q : Result γ} {p' q' : Result δ} {k : γ → Result α} {k' : δ → Result β}
theorem yes' (h : c) (s : Follow R (Std.bind p k) (Std.bind p' k')) : Follow R (Std.bind (if c then p else q) k) (Std.bind (if c then p' else q') k') := by rwa [ite_eq_left h, ite_eq_left h]
theorem no' (h : ¬c) (s : Follow R (Std.bind q k) (Std.bind q' k')) : Follow R (Std.bind (if c then p else q) k) (Std.bind (if c then p' else q') k') := by rwa [ite_eq_right h, ite_eq_right h]
theorem choice' (y : c → Follow R (Std.bind p k) (Std.bind p' k')) (z : ¬c → Follow R (Std.bind q k) (Std.bind q' k')) :
    Follow R (Std.bind (if c then p else q) k) (Std.bind (if c then p' else q') k') :=
  if h : c then yes' h (y h) else no' h (z h)
end choice

/-! ## Loops

The first loop is the limit of its unfoldings. The second one is as it is, and is unfolded once in each step. -/

theorem loop₁ {ι : Type} {R : ι → Rel α β} {m' : ι → Result β} :
    Lean.Order.admissible fun f : ι → Result α => ∀ i, Follow (R i) (f i) (m' i) :=
  Lean.Order.admissible_pi _ fun i => Lean.Order.admissible_apply (fun _ x => Follow (R i) x (m' i)) i (Agree.of_result _)

theorem loop₂ {ι κ : Type} {R : ι → κ → Rel α β} {m' : ι → κ → Result β} :
    Lean.Order.admissible fun f : ι → κ → Result α => ∀ i j, Follow (R i j) (f i j) (m' i j) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → Result α) => ∀ j, Follow (R i j) (g j) (m' i j)) i loop₁

theorem loop₃ {ι κ υ : Type} {R : ι → κ → υ → Rel α β} {m' : ι → κ → υ → Result β} :
    Lean.Order.admissible fun f : ι → κ → υ → Result α => ∀ i j k, Follow (R i j k) (f i j k) (m' i j k) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → υ → Result α) => ∀ j k, Follow (R i j k) (g j k) (m' i j k)) i loop₂

/-- The second program has an argument of its own, related to those of the first. -/
theorem loop₂' {ι κ υ : Type} {q : ι → κ → υ → Prop} {R : ι → κ → υ → Rel α β} {m' : ι → κ → υ → Result β} :
    Lean.Order.admissible fun f : ι → κ → Result α => ∀ i j k, q i j k → Follow (R i j k) (f i j) (m' i j k) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → Result α) => ∀ j k, q i j k → Follow (R i j k) (g j) (m' i j k)) i <|
    Lean.Order.admissible_pi _ fun j =>
      Lean.Order.admissible_apply (fun _ x => ∀ k, q i j k → Follow (R i j k) x (m' i j k)) j <|
      Lean.Order.admissible_pi _ fun _ => Lean.Order.admissible_pi _ fun _ => Agree.of_result _

theorem loop₃' {ι κ υ τ : Type} {q : ι → κ → υ → τ → Prop} {R : Rel α β} {m' : ι → κ → υ → τ → Result β} :
    Lean.Order.admissible fun f : ι → κ → υ → Result α => ∀ i j k t, q i j k t → Follow R (f i j k) (m' i j k t) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → υ → Result α) => ∀ j k t, q i j k t → Follow R (g j k) (m' i j k t)) i loop₂'

theorem loop₄' {ι κ υ τ ω : Type} {q : ι → κ → υ → τ → ω → Prop} {R : Rel α β} {m' : ι → κ → υ → τ → ω → Result β} :
    Lean.Order.admissible fun f : ι → κ → υ → τ → Result α => ∀ i j k t u, q i j k t u → Follow R (f i j k t) (m' i j k t u) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → υ → τ → Result α) => ∀ j k t u, q i j k t u → Follow R (g j k t) (m' i j k t u)) i loop₃'

end Follow
end follow

end LocalProof
