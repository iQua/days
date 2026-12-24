import Proof.Local.Thin

/-! # The call on `k` returns when the call on `g` does -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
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
end Follow
end follow

namespace Track
open Lean Meta Elab Tactic Walk

/-- Follows one of the two calls alone, and closes the goal if it ends in an error on every path. -/
partial def alone (left : Bool) (goal : MVarId) (fuel : Nat := 200) : MetaM Bool := goal.withContext do
  if fuel == 0 then return false
  let type ← target goal
  let (``Follow, #[α, β, r, x, y]) := type.getAppFnArgs | return false
  let m ← norm (if left then x else y)
  let goal ← goal.replaceTargetDefEq (mkAppN type.getAppFn (if left then #[α, β, r, m, y] else #[α, β, r, x, m]))
  let rule := fun (l r : Name) => do
    observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels (if left then l else r))))
  let go := fun (gs : List MVarId) => gs.allM fun g => do alone left (← g.intros).2 (fuel - 1)
  if m.isAppOf ``Result.ok then
    for n in [``Follow.stopT, ``Follow.stopS] do
      if let some [] ← rule n n then return true
    return false
  if let some d ← awaited m then
    let d' ← whnfR d
    if d'.isFVar then
      let goal ← goal.replaceTargetDefEq ((← goal.getType).replace (if · == d then some d' else none))
      return ← go ((← goal.cases d'.fvarId!).toList.map (·.mvarId))
    let (vs, goal) ← goal.generalize #[{expr := d}]
    return ← go ((← goal.cases vs[0]!).toList.map (·.mvarId))
  if m.isAppOf ``Std.bind then
    let i := m.getAppArgs[2]!
    if i.isAppOf ``Result.ok then return ← go (← (← rule ``Follow.okL ``Follow.okR).getDM (throwError "no rule"))
    if i.isAppOf ``Std.bind then return ← go (← (← rule ``Follow.assocL ``Follow.assocR).getDM (throwError "no rule"))
    -- A function that receives the error is followed to where it returns it.
    if ← i.getAppArgs.anyM fun a => return (← whnfR a).isAppOf ``core.result.Result.Err then
      if let some i' ← unfoldDefinition? i then
        let m := mkAppN m.getAppFn (m.getAppArgs.set! 2 i')
        return ← go [← goal.replaceTargetDefEq (mkAppN type.getAppFn (if left then #[α, β, r, m, y] else #[α, β, r, x, m]))]
    let some gs ← rule ``Follow.skipL ``Follow.skipL | return false
    return ← go gs
  if m.isAppOf ``ite then return ← go (← (← rule ``Follow.splitL ``Follow.splitR).getDM (throwError "no rule"))
  return false

/-- `alone`, or nothing happens. -/
def fails (left : Bool) (goal : MVarId) : MetaM Bool := do
  unless left do return false
  return (← observing? do unless ← alone left goal do throwError "no error").isSome

/-- Applies a two-run lemma at the head of both programs. -/
def lemmaAt (goal : MVarId) (fact : Expr) (m m' : Expr) (mode : TransparencyMode := .reducible)
    (strict : Bool := false) : MetaM (Option (List MVarId)) := do
  let (xs, _, type) ← withReducible (forallMetaTelescopeReducing (← instantiateMVars (← inferType fact)))
  let (``Follow, #[_, _, s, p, p']) := (← whnfR type).getAppFnArgs | return none
  unless ← withTransparency mode (isDefEq p m <&&> isDefEq p' m') do return none
  let mut left := []
  for x in xs do
    let x := x.mvarId!
    unless ← x.isAssigned do
      if ← isProp (← x.getType) then left := left ++ (← settle x)
  if strict && !left.isEmpty then return none
  let proof ← instantiateMVars (mkAppN fact xs)
  let s ← whnfR (← instantiateMVars s)
  let rule := match s.getAppFn.constName? with
    | some ``Steps => ``Follow.step
    | some ``Tries => ``Follow.attempt
    | _ => ``Follow.call
  let rule ← mkConstWithFreshMVarLevels rule
  let (ys, _, t) ← forallMetaTelescope (← inferType rule)
  let steps ← ys.filterM fun y => do isProp (← inferType y)
  unless ← isDefEq (← inferType steps[0]!) (← inferType proof) <&&> isDefEq steps[0]! proof do return none
  unless ← isDefEq t (← target goal) do return none
  goal.assign (← instantiateMVars (mkAppN rule ys))
  let mut out := []
  for g in steps[1:], i in [0:3] do
    let (fs, g) ← g.mvarId!.intros
    if i == 1 then if ← fails true g then continue
    out := out ++ (← absorb g fs.toList)
  return some (out ++ left)


/-- One step of the two calls. -/
def advance (goal : MVarId) : MetaM (Option (List MVarId)) := goal.withContext do
  let type ← target goal
  let (``Follow, #[α, β, r, x, y]) := type.getAppFnArgs | return none
  let u := type.getAppFn.constLevels!
  let (x, y) := (← norm x, ← norm y)
  let goal ← goal.replaceTargetDefEq (mkAppN (.const ``Follow u) #[α, β, r, x, y])
  let ruled := fun (n : Name) => do
    observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels n)))
  let ruled' := fun (n : Name) => do
    if let some gs ← ruled n then return some gs
    observing? (goal.apply (← mkConstWithFreshMVarLevels n))
  let isOk := fun (e : Expr) => e.isAppOf ``Result.ok
  let inner := fun (e : Expr) => if e.isAppOf ``Std.bind then some e.getAppArgs[2]! else none
  -- A program that has returned.
  if isOk x && isOk y then
    for n in [``Follow.stopT, ``Follow.stopS] do
      if let some [] ← ruled n then return some []
    for n in [``Follow.retT, ``Follow.retS, ``Follow.retP] do
      if let some [g] ← ruled n then return some (← settle (← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta))
    -- A result that no step has looked at: an error or not.
    let v ← whnfR x.getAppArgs[1]!
    let v ← whnfR (if v.isAppOf ``Prod.mk then v.getAppArgs[2]! else v)
    if v.isFVar && (← whnfR (← inferType v)).isAppOf ``core.result.Result then return some ((← goal.cases v.fvarId!).toList.map (·.mvarId))
    return none
  if isOk x then
    for n in [``Follow.stopT, ``Follow.stopS] do
      if let some [] ← ruled n then return some []
  -- A step that needs no reading.
  if let some m := inner x then
    if isOk m then return ← ruled' ``Follow.okL
    if m.isAppOf ``Std.bind then return ← ruled ``Follow.assocL
    if m.isAppOf ``Result.fail then return ← ruled ``Follow.failed'
  if let some m := inner y then
    if isOk m then return ← ruled' ``Follow.okR
    if m.isAppOf ``Std.bind then return ← ruled ``Follow.assocR
  if x.isAppOf ``Result.fail then return ← ruled ``Follow.failed
  -- A value that the programs read.
  for e in [x, y] do
    if let some d ← awaited e then
      let d' ← whnfR d
      if d'.isFVar then
        let goal ← if d == d' then pure goal else
          goal.replaceTargetDefEq (mkAppN (.const ``Follow u) #[α, β, r, x.replace (if · == d then some d' else none),
            y.replace (if · == d then some d' else none)])
        return some ((← goal.cases d'.fvarId!).toList.map (·.mvarId))
      let f := fun (e : Expr) => do
        let some b ← awaited e | return e
        if ← withReducible (isDefEq b d') then
          return e.replace (if · == b then some d' else none)
        else return e
      let t := mkAppN (.const ``Follow u) #[α, β, r, ← f x, ← f y]
      let (vs, goal) ← (← goal.replaceTargetDefEq t).generalize #[{expr := d'}]
      return some ((← goal.cases vs[0]!).toList.map (·.mvarId))
  -- A condition on what only one of the two states has. Its error branch ends here.
  let apart := fun (left : Bool) => do
    let some gs ← ruled (if left then ``Follow.splitL else ``Follow.splitR) | return none
    return some (← gs.filterMapM fun g => do
      let (_, g) ← g.intros
      return if ← fails left g then none else some g)
  let (c?, c'?) := (isIte x, isIte y)
  if c?.isSome != c'?.isSome then
    if x.isAppOf ``ite then return ← apart true
    if y.isAppOf ``ite then return ← apart false
  if let (some c, some c') := (c?, c'?) then
    unless ← withReducible (isDefEq c c') do
      return ← if x.isAppOf ``ite then apart true else return none
    let bound := x.isAppOf ``Std.bind
    let goal ← goal.replaceTargetDefEq (mkAppN (.const ``Follow u) #[α, β, r, x, y.replace (if · == c' then some c else none)])
    let ruled := fun (n : Name) => do
      observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels n)))
    let w ← whnfR c
    if let some (_, b, t) := w.eq? then
      if t.isConstOf ``Bool.true then
        let b' ← withDefault (whnf b)
        if b'.isConstOf ``Bool.true || b'.isConstOf ``Bool.false then
          let yes := b'.isConstOf ``Bool.true
          let some gs ← ruled (match yes, bound with
            | true, true => ``Follow.yes' | true, false => ``Follow.yes
            | false, true => ``Follow.no' | false, false => ``Follow.no) | return none
          let [p, g] := gs | return none
          let proof ← if yes then mkEqRefl t else pure (mkConst ``Bool.false_ne_true)
          p.assign (← mkExpectedTypeHint proof (← p.getType))
          return some [g]
        let b' ← whnfR b
        if b'.isFVar then return some ((← goal.cases b'.fvarId!).toList.map (·.mvarId))
    for n in (if bound then [``Follow.yes', ``Follow.no'] else [``Follow.yes, ``Follow.no]) do
      let found ← observing? do
        let some [p, g] ← ruled n | failure
        unless ← withReducible p.assumptionCore do failure
        return g
      if let some g := found then return some [g]
    let some gs ← ruled (if bound then ``Follow.choice' else ``Follow.choice) | return none
    return some (← gs.mapM fun g => return (← g.intro1).2)
  -- A call.
  let (some m, some m') := (inner x, inner y) |
    if x.isAppOf ``Std.bind || y.isAppOf ``Std.bind then return none
    return ← ruled ``Follow.tail
  if ← withReducible (isDefEq m m') then
    -- A definition that only names a value is replaced by the value.
    if let some v ← unfoldDefinition? m then
      let v ← norm v
      if isOk v then
        return some [← goal.replaceTargetDefEq (mkAppN (.const ``Follow u) #[α, β, r,
          mkAppN x.getAppFn (x.getAppArgs.set! 2 v), mkAppN y.getAppFn (y.getAppArgs.set! 2 v)])]
    let goal ← goal.replaceTargetDefEq (mkAppN (.const ``Follow u)
      #[α, β, r, x, mkAppN y.getAppFn (y.getAppArgs.set! 2 m)])
    let some [g] ← (observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels ``Follow.both)))) | return none
    let (h, g) ← g.intro1
    let (_, g) ← g.intro1
    return some (← absorb g [h])
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    let (_, _, t) ← withReducible (forallMetaTelescopeReducing (← instantiateMVars decl.type))
    if t.isAppOf ``Follow then
      for mode in [.reducible, .default] do
        if let some gs ← attempt (lemmaAt goal decl.toExpr m m' mode) then return some gs
  let some f ← head m | return none
  -- A row that only one of the two runs adds.
  let push := ``alloc.vec.Vec.push
  if (f == push) != m'.isAppOf push then
    let some gs ← ruled ``Follow.skipL | return none
    return some (← gs.mapM fun g => return (← g.intro1).2)
  let lemmas : List Name := []
  for strict in [true, false] do
    for n in lemmas do
      for mode in [.reducible, .default] do
        if let some gs ← attempt (do lemmaAt goal (← mkConstWithFreshMVarLevels n) m m' mode strict) then return some gs
  -- A function without a lemma is walked through where it is called.
  if m'.getAppFn.constName? == some f then
    let some n ← unfoldDefinition? m | return none
    let some n' ← unfoldDefinition? m' | return none
    return some [← goal.replaceTargetDefEq (mkAppN (.const ``Follow u) #[α, β, r,
      mkAppN x.getAppFn (x.getAppArgs.set! 2 n), mkAppN y.getAppFn (y.getAppArgs.set! 2 n')])]
  return none

partial def run (goal : MVarId) (fuel : Nat := 5000) : MetaM (List MVarId) := do
  if fuel == 0 then return [goal]
  let s ← saveState
  let start ← IO.monoMsNow
  let steps ← advance goal
  let time := (← IO.monoMsNow) - start
  if 0 < time then trace[walk] "{time} ms, {steps.map (·.length)}: {(← target goal).getAppArgs[3]!}"
  let some gs := steps |
    s.restore
    if ← fails true goal <||> fails false goal then return []
    return [goal]
  gs.flatMapM fun g => do
    if (← target g).isAppOf ``Follow then run g (fuel - 1) else return [g]

end Track

/-- Walks through two calls of the same program. -/
elab "track" : tactic => Lean.Elab.Tactic.liftMetaTactic fun goal => do Track.run (← Walk.named goal)



/-! ## The accesses return -/

section facts
variable {W : Way} {g k : State} {n : Node} {hs : scalar.HostStore}

/-- An access to a host returns, and it lends the host if there is one. -/
theorem enters (hs : scalar.HostStore) (i : Usize) :
    ∃ o b, scalar.HostStore.entry_mut hs i = ok (o, b) ∧ (o = none → (HostArm.states hs)[i.val]? = none ∨ (HostArm.indices hs)[i.val]? = none) := by
  have none {α : Type} {v : alloc.vec.Vec α} (h : ¬i < v.len) : v.val[i.val]? = none := List.getElem?_eq_none (by scalar_tac)
  have one {α : Type} {l : List α} {a : α} (h : ¬i = 0#usize) (e : l = [a]) : l[i.val]? = .none := List.getElem?_eq_none (by subst e; simp; scalar_tac)
  have both {S I : Type} {s : alloc.vec.Vec S} {t : alloc.vec.Vec I} (h : i < s.len) (h' : i < t.len) :
      ∃ a b c d, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice S) s i = ok (a, b) ∧ alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice I) t i = ok (c, d) := by
    have h : i.val < s.val.length := by scalar_tac
    have h' : i.val < t.val.length := by scalar_tac
    obtain ⟨_, x⟩ := mut_of (List.getElem?_eq_getElem h)
    obtain ⟨_, y⟩ := mut_of (List.getElem?_eq_getElem h')
    exact ⟨_, _, _, _, x, y⟩
  cases hs with
  | Empty => exact ⟨_, _, rfl, fun _ => .inl rfl⟩
  | Local e =>
    unfold scalar.HostStore.entry_mut; dsimp only
    split
    · exact ⟨_, _, rfl, nofun⟩
    · exact ⟨_, _, rfl, fun _ => .inl (one ‹_› rfl)⟩
  | Table t =>
    unfold scalar.HostStore.entry_mut; dsimp only
    split
    · rename_i h
      split
      · rename_i h'
        obtain ⟨a, b, c, d, x, y⟩ := both h h'
        simp only [x, y]; exact ⟨some (a, c), _, (bind_tc_ok _ _).trans (bind_tc_ok _ _), nofun⟩
      · exact ⟨_, _, rfl, fun _ => .inr (none ‹_›)⟩
    · exact ⟨_, _, rfl, fun _ => .inl (none ‹_›)⟩
  | LocalSwift e =>
    unfold scalar.HostStore.entry_mut scalar.HostStore.swift_entry_mut; dsimp only
    split
    · exact ⟨_, _, rfl, nofun⟩
    · exact ⟨_, _, rfl, fun _ => .inl (one ‹_› rfl)⟩
  | TableSwift t =>
    unfold scalar.HostStore.entry_mut scalar.HostStore.swift_entry_mut; dsimp only
    split
    · rename_i h
      split
      · rename_i h'
        obtain ⟨a, b, c, d, x, y⟩ := both h h'
        simp only [x, y]; exact ⟨some (a, c), _, (bind_tc_ok _ _).trans (bind_tc_ok _ _), nofun⟩
      · exact ⟨_, _, rfl, fun _ => .inr (none ‹_›)⟩
    · exact ⟨_, _, rfl, fun _ => .inl (none ‹_›)⟩

/-- Both stores lend the host, or the first has none. -/
inductive Lends (F : Nat → Nat → Bool) (hs : scalar.HostStore) (i : Usize) : Lent → Lent → Prop
  | bare {s : image.HostState} {j b b'} : Loan F hs i { s with pfc := none } j b b' → InOrder { s with pfc := none } → Lends F hs i (some ({ s with pfc := none }, j), b) (some ({ s with pfc := none }, j), b')
  | link {s : image.HostState} {l : image.HostPfcState} {j b b'} : Loan F hs i { s with pfc := some l } j b b' → InOrder { s with pfc := some l } →
      Lends F hs i (some ({ s with pfc := some l }, j), b) (some ({ s with pfc := some { l with extra := thinExtra (F i.val) l.extra } }, j), b')
  | none {b y} : Lends F hs i (none, b) y

theorem enter_follow {i : Usize} (A : Ahead W g k) : Follow (Calls (Lends W.host g.hosts i)) (scalar.HostStore.entry_mut g.hosts i) (scalar.HostStore.entry_mut (thinStore W.host g.hosts) i) := by
  rintro ⟨x, b⟩ one -
  obtain ⟨o, b', two, missing⟩ := enters (thinStore W.host g.hosts) i
  refine ⟨_, two, ?_⟩
  cases x with
  | none => exact .none
  | some x =>
  cases o with
  | none =>
    have E := HostArm.entered (s := x.1) (i := x.2) one
    rcases missing rfl with h | h
    · rw [states_thin, List.getElem?_mapIdx, E.state] at h; cases h
    · rw [indices_thin, E.index] at h; cases h
  | some o =>
    have := lend_agree A.hosts _ _ one two
    cases this with
    | bare L O => exact .bare L O
    | link L O => exact .link L O

theorem purse_follow {F : Nat → Bool} {s : image.HostState} (S : InOrder s) : Follow (Calls (Purse F s)) (image.HostState.hpcc_state_mut s) (image.HostState.hpcc_state_mut (thinHost F s)) :=
  fun _ x _ => purse_run S x

theorem credit_follow {F : Nat → Bool} {e : Option image.HostLinkExtra} {H : Bool} : Follow (Calls fun x y => x.1 = y.1 ∧ Credited F e x.2 y.2)
    (image.HostPfcState.credit_in_mut H e) (image.HostPfcState.credit_in_mut H (thinExtra F e)) :=
  .plain credit_thin fun _ _ => by
    rcases e with _ | _ | _ | _ <;> simp only [thinExtra, image.HostPfcState.credit_in_mut]
    any_goals split
    all_goals exact ⟨_, rfl⟩

theorem paused_follow {F : Nat → Bool} {e : Option image.HostLinkExtra} {H : Bool} {p} : Follow (Calls Eq) (image.HostPfcState.paused_in H p e) (image.HostPfcState.paused_in H p (thinExtra F e)) := by
  have : image.HostPfcState.paused_in H p (thinExtra F e) = image.HostPfcState.paused_in H p e := by rcases e with _ | _ | _ | _ <;> rfl
  rw [this]; exact fun a x _ => ⟨a, x, rfl⟩

theorem remove_follow {F : Nat → Bool} {t : Telemetry} {p : event.PayloadId} (S : Sorted t) (own : F p.val = false) :
    Follow (Calls fun x y => x.1 = y.1 ∧ y.2 = thin F x.2 ∧ Sorted x.2) (hpcc.live_int_remove t p) (hpcc.live_int_remove (thin F t) p) :=
  .plain (remove_agree S own) fun _ _ => by obtain ⟨_, _, ran, _⟩ := HpccProof.live_int_remove_spec _ p (sorted_iff.mp (S.thin (F := F))); exact ⟨_, ran⟩

theorem slot_follow (A : Ahead W g k) (whole : g.local_node = none) : Follow (Tries fun a b => a = home n ∧ b = home n)
    (scalar.TransitionState.local_state_slot g n) (scalar.TransitionState.local_state_slot k n) := fun _ x _ => by
  have same' : k.local_node = none := by rw [A.eq]; exact whole
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at x
  cases same x
  refine ⟨.Ok (home n), ?_, _, _, rfl, rfl, rfl, rfl⟩
  simp only [scalar.TransitionState.local_state_slot, same', scalar.state_slot, lift, bind_ok]

/-- An outbox of its own, for one call. -/
abbrev fresh : alloc.vec.Vec scalar.hpcc.OutboundHpccInt := alloc.vec.Vec.new _

theorem deliver_follow {t : event.NodeId} {packet rec net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun _ _ x y => Mailed net W fresh x y)
      (scalar.TransitionState.deliver_hpcc_int g t packet rec none) (scalar.TransitionState.deliver_hpcc_int k t packet rec (some fresh)) := by
  rintro ⟨r, x, o⟩ one ⟨a, rfl⟩
  obtain ⟨v, push, _⟩ := Protocols.success (alloc.vec.Vec.push_spec fresh (⟨t, packet, rec⟩ : scalar.hpcc.OutboundHpccInt) (by simp [fresh]; scalar_tac))
  have two : scalar.TransitionState.deliver_hpcc_int k t packet rec (some fresh) = ok (.Ok (), k, some v) := by
    unfold scalar.TransitionState.deliver_hpcc_int; dsimp only
    rw [push]; exact bind_tc_ok _ _
  exact ⟨_, two, _, _, rfl, rfl, deliver_ahead A whole same' _ _ one two _ _ rfl rfl⟩

theorem target_follow {S : Bool} {packet : Packet} {link : event.LinkId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_remote_target_for_mode S g packet link) (scalar.TransitionState.packet_remote_target_for_mode S k packet link) := by
  rw [A.eq]; exact fun a x _ => ⟨a, x, rfl⟩

/-! ## The handler -/

theorem take_follow {p : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val p.val = false) :
    Follow (Steps fun a b x y => a = b ∧ Ahead W x y ∧ x.local_node = none ∧ x.image = net) (scalar.host.TransitionState.take_host_int g n p) (scalar.host.TransitionState.take_host_int k n p) := by
  unfold scalar.host.TransitionState.take_host_int
  have slot := fun (W : Way) (g k : State) (A : Ahead W g k) whole => slot_follow (n := n) A whole
  have enter := fun (W : Way) (g k : State) i (A : Ahead W g k) => enter_follow (i := i) A
  have purse := @purse_follow
  have remove := @remove_follow
  track
  rename_i ord _ _ _ _ S; exact ord _ _ _ S

theorem send_follow {S : core.result.Result event.NodeId scalar.ExecutionError} {packet net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val packet.id.val = false) :
    Follow (Steps fun _ _ x y => Mailed net W fresh x y)
      (scalar.host.TransitionState.send_host_int true g n S packet none) (scalar.host.TransitionState.send_host_int true k n S packet (some fresh)) := by
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int
  have stays : Outgoing net W W fresh fresh := ⟨[], .none rfl, by simp⟩
  have take := fun (g k : State) p net (A : Ahead W g k) whole same' own => take_follow (n := n) (p := p) (net := net) A whole same' own
  have deliver := fun (g k : State) t packet rec net (A : Ahead W g k) whole same' => deliver_follow (t := t) (packet := packet) (rec := rec) (net := net) A whole same'
  track

theorem service_follow (A : Ahead W g k) (whole : g.local_node = none) (own : ∀ s i, seats g.hosts (home n).val = some (s, i) → ∀ p ∈ s.queue.contents, W.host (home n).val p.val = false) :
    Follow (Steps fun a b x y => a = b ∧ Ahead W x y ∧ x.local_node = none ∧ x.image = g.image ∧ x.packets = g.packets ∧ Picks a (W.host (home n).val ·.val = false))
      (scalar.host.TransitionState.host_service true g n (home n)) (scalar.host.TransitionState.host_service true k n (home n)) := by
  unfold scalar.host.TransitionState.host_service
  have enter := fun (W : Way) (g k : State) i (A : Ahead W g k) => enter_follow (i := i) A
  have purse := @purse_follow
  have credit := @credit_follow
  have paused := @paused_follow
  track
  · exact nofun
  · exact fun e p h => own _ _ (seat_entered (‹Loan _ _ _ _ _ _ _›).one) p (took ‹_› e p (by rw [h]))
  · rename_i C _ _ _ _ _ _
    have back := C.back
    dsimp only at back
    rw [back]
  · exact fun l h => by cases h; exact (‹Credited _ _ _ _›).calm _ (‹InOrder _› _ rfl)
  · exact fun e p h => own _ _ (seat_entered (‹Loan _ _ _ _ _ _ _›).one) p (took ‹_› e p (by rw [h]))

/-- **The start of a transmission at a host, on two serial states.** If the call on `g` ends without an error, the call on `k` returns, and what it leaves
    is again the state `g'` without the records on their way. -/
theorem tx_ready_follow {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event} (A : Ahead W g k) (whole : g.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ s i, seats g.hosts (home n).val = some (s, i) → ∀ p ∈ s.queue.contents, W.host (home n).val p.val = false) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed g.image W fresh (x.1, x.2.2) (y.1, y.2.2))
      (scalar.host.TransitionState.host_tx_ready true S g n parent children none) (scalar.host.TransitionState.host_tx_ready true S k n parent children (some fresh)) := by
  unfold scalar.host.TransitionState.host_tx_ready scalar.TransitionState.start_transmission
  have stays : Outgoing g.image W W fresh fresh := ⟨[], .none rfl, by simp⟩
  have slot := fun (W : Way) (g k : State) (A : Ahead W g k) whole => slot_follow (n := n) A whole
  have enter := fun (W : Way) (g k : State) i (A : Ahead W g k) => enter_follow (i := i) A
  have purse := @purse_follow
  have credit := @credit_follow
  have paused := @paused_follow
  have service := fun (g k : State) (A : Ahead W g k) whole own => service_follow (n := n) A whole own
  have target := fun (g k : State) packet link (A : Ahead W g k) => target_follow (S := S) (packet := packet) (link := link) A
  have send := fun (g k : State) S packet net (A : Ahead W g k) whole same' own => send_follow (n := n) (S := S) (packet := packet) (net := net) A whole same' own
  track
  · exact fun l h => ‹InOrder _› l h
  · exact fun l h => ‹InOrder _› l h
  · have : _ = g.packets := ‹_›
    rw [started_id (this ▸ store) (by assumption)]
    exact ‹Picks _ _› _ _ rfl
  · exact own _ _ ‹_› _ ‹_›

/-- **The start of a transmission at a host, serial engine against worker, with telemetry.** `W` are the records on their way before the call.
    The state of the worker is a part of `k`, which is the serial state without these records. After the call there is again such a state `k'`,
    and the record that the serial engine has installed at the next LP lies at the end of the outbox of the worker. -/
theorem tx_ready_ferried {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event} {l : State} {P : Owned} {o : State × State} {out}
    (A : Ahead W g k) (whole : g.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ s i, seats g.hosts (home n).val = some (s, i) → ∀ p ∈ s.queue.contents, W.host (home n).val p.val = false)
    (T : Twin n P o k l) (host : n.kind = .Host) (free : ∀ p, ¬P p) (once : (waiting l).Nodup) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n P o) :
    Agree (Step fun _ _ x y => x.2.1 = y.2.1 ∧ x.2.2 = none ∧ ∃ W' k' mine, Ahead W' x.1 k' ∧ Twin n P o k' y.1 ∧ Outgoing g.image W W' fresh mine ∧ Boxed fresh out (some mine) y.2.2)
      (scalar.host.TransitionState.host_tx_ready true S g n parent children none) (scalar.host.TransitionState.host_tx_ready true S l n parent children (some out)) := by
  rintro ⟨r, x⟩ ⟨r', y⟩ one two a b i j
  obtain ⟨⟨_, z⟩, mid, _, c, _, m, kids, g', k', W', mine, eq, eq', A', _, _, O⟩ := tx_ready_follow (S := S) (parent := parent) (children := children) A whole store own _ one ⟨a, i⟩
  obtain ⟨T', kids', B⟩ := tx_ready_boxed (S := S) (parent := parent) (children := children) (out := fresh) (out' := out) T host free once first ready _ _ mid two c b m j
  obtain ⟨x₁, x₂, x₃⟩ := x
  obtain ⟨z₁, z₂, z₃⟩ := z
  cases eq; cases eq'
  exact ⟨kids.trans kids', rfl, W', _, mine, A', T', O, B⟩

end facts

end LocalProof
