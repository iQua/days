import Proof.Local.Agree

/-! # The tactic `walk`

`walk` takes two calls of one function, side by side, through `Agree`. At each step it
* takes a step that is the same in both calls once,
* uses a two-run lemma, tagged `@[agree]` or in the context, where the steps differ,
* splits on a value that both calls read, and
* follows an error in either call to the end, where nothing is left to prove.

It stops where none of this applies and leaves the goal. `settle` closes the goals about the
results: equal values, and a relation between states whose fields are known. -/

namespace LocalProof

open Lean Meta Elab Tactic Aeneas Aeneas.Std

/-- The two-run lemmas by the function that they speak about. -/
initialize calls : SimplePersistentEnvExtension (Name × Name) (NameMap (List Name)) ←
  let add := fun (m : NameMap (List Name)) ((f, t) : Name × Name) => m.insert f (t :: (m.find? f).getD [])
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := fun es => es.foldl (fun m e => e.foldl add m) {} }

/-- The function that a program calls. -/
def head (m : Expr) : MetaM (Option Name) := return (← whnfR m).getAppFn.constName?

initialize registerBuiltinAttribute {
  «name» := `agree
  descr := "a two-run lemma for `walk`"
  add := fun decl _ _ => do
    let f ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ goal => do
        let (``Agree, #[_, _, _, m, _]) := goal.getAppFnArgs | throwError "not a statement about `Agree`"
        head m
    let some f := f | throwError "no function"
    modifyEnv fun env => calls.addEntry env (f, decl) }

/-- A relation between states that `walk` keeps in the context, with the lemma that names the
    fields that its two states share. -/
initialize shapes : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  let add := fun (m : NameMap Name) ((r, t) : Name × Name) => m.insert r t
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := fun es => es.foldl (fun m e => e.foldl add m) {} }

initialize registerBuiltinAttribute {
  «name» := `shape
  descr := "what two related states share"
  add := fun decl _ _ => do
    let r ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun xs _ => do
        return (← whnfR (← inferType xs.back!)).getAppFn.constName!
    modifyEnv fun env => shapes.addEntry env (r, decl) }

namespace Walk

private def isValue (e : Expr) : MetaM Bool := return (← isConstructorApp? e).isSome

/-- The head of a program, reduced as far as definitions allow. -/
partial def norm (e : Expr) : MetaM Expr := do
  let e ← whnfR e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Std.bind => return mkAppN e.getAppFn (args.set! 2 (← norm args[2]!))
  | some ``Bind.bind =>
    let u := e.getAppFn.constLevels![0]!
    norm (mkAppN (.const ``Std.bind [u, u]) args[2:])
  | some ``Std.uncurry =>
    let p ← whnfR args[4]!
    if ← isValue p then norm (mkAppN (args[3]!.beta #[p.getAppArgs[2]!, p.getAppArgs[3]!]) args[5:])
    else return mkAppN e.getAppFn (args.set! 4 p)
  | some ``core.result.Result.Insts.CoreOpsTry.branch
  | some ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual =>
    let i := args.size - 1
    let r ← whnfR args[i]!
    let e := mkAppN e.getAppFn (args.set! i r)
    if ← isValue r then norm ((← unfoldDefinition? e).getD e) else return e
  | _ => return e

/-- The value on which the head of a program waits. -/
partial def awaited (e : Expr) : MetaM (Option Expr) := do
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Std.bind => awaited args[2]!
  | some ``Std.uncurry => return args[4]!
  | some ``core.result.Result.Insts.CoreOpsTry.branch
  | some ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual => return args.back!
  | some c =>
    if let some app ← matchMatcherApp? e then
      for d in app.discrs do unless ← isValue (← whnfR d) do return d
      return none
    let .inductInfo info := (← getEnv).find? c.getPrefix |>.getD (.quotInfo default) | return none
    if c.isStr && c.getString! == "casesOn" then return args[info.numParams + 1 + info.numIndices]!
    return none
  | none => return none

def isIte (e : Expr) : Option Expr :=
  let e := if e.isAppOf ``Std.bind then e.getAppArgs[2]! else e
  if e.isAppOf ``ite then some e.getAppArgs[1]! else none

/-- Splits values into their parts, and facts into conjuncts; an equation replaces a variable. -/
partial def absorb (goal : MVarId) : List FVarId → MetaM (List MVarId)
  | [] => return [goal]
  | h :: rest => goal.withContext do
    let some decl := (← getLCtx).find? h | absorb goal rest
    let type ← whnfR (← instantiateMVars decl.type)
    let parts := fun (goal : MVarId) => do
      let subs ← goal.cases h
      subs.toList.flatMapM fun s =>
        absorb s.mvarId ((s.fields.toList.filterMap (·.fvarId?)) ++ rest.map fun f => (s.subst.get f).fvarId!)
    match type.getAppFn.constName? with
    | some ``Prod | some ``And | some ``Exists | some ``True | some ``Unit | some ``PUnit => parts goal
    | some ``Eq =>
      let some subs ← observing? (goal.cases h) | absorb goal rest
      subs.toList.flatMapM fun s => absorb s.mvarId (rest.map fun f => (s.subst.get f).fvarId!)
    | some r =>
      let some shared := (shapes.getState (← getEnv)).find? r | absorb goal rest
      let some fact ← observing? (mkAppM shared #[mkFVar h]) | absorb goal rest
      let states := type.getAppArgs.filter (·.isFVar)
      if states.size < 2 then return ← absorb goal rest
      let (f, goal) ← (← goal.assert `shape (← inferType fact) fact).intro1
      absorb goal (f :: rest)
    | none => absorb goal rest

/-- Closes a goal with a fact, or with a part of it. -/
partial def useFact (goal : MVarId) (type fact : Expr) (depth : Nat) : MetaM Bool := do
  let s ← saveState
  let (xs, _, t) ← forallMetaTelescope (← inferType fact)
  if ← withReducible (isDefEq t type) then
    if ← xs.allM fun x => return !(← instantiateMVars x).hasExprMVar then
      goal.assign (← instantiateMVars (mkAppN fact xs)); return true
  s.restore
  if depth == 0 then return false
  let (ys, _, t) ← forallMetaTelescope (← inferType fact)
  let t ← whnfR t
  let env ← getEnv
  let some c := t.getAppFn.constName? | return false
  if isStructure env c && (← isProp t) then
    for field in getStructureFields env c do
      if ← useFact goal type (← mkProjection (mkAppN fact ys) field) (depth - 1) then return true
  s.restore
  return false

/-- Closes a goal with a fact of the context, or a part of one. -/
def known (goal : MVarId) : MetaM Bool := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    unless decl.isImplementationDetail do
      if ← isProp decl.type then if ← useFact goal type decl.toExpr 3 then return true
  return false

/-- Closes a goal about results: parts, equal values, known facts. The rest is left. -/
partial def settle (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  let goal ← if type == (← goal.getType) then pure goal else goal.replaceTargetDefEq type
  if type.isForall then let (_, goal) ← goal.intros; return ← settle goal
  if ← known goal then return []
  match type.getAppFn.constName? with
  | some ``True => goal.assign (mkConst ``trivial); return []
  | some ``Eq =>
    if let some _ ← observing? (withReducible goal.applyRfl) then return []
    return [goal]
  | some ``Exists =>
    let [w, p] ← goal.applyConst ``Exists.intro {newGoals := .all} | return [goal]
    let (p, w) := if (← isProp (← w.getType)) then (w, p) else (p, w)
    let left ← settle p
    return left ++ (if ← w.isAssigned then [] else [w])
  | some c =>
    if isStructure (← getEnv) c then return ← (← goal.constructor).flatMapM settle
    return [goal]
  | none => return [goal]

/-- A goal `Step Q x y` or `Both Q r r'` about results that are both `Ok`. -/
partial def opened (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let t ← whnfR (← instantiateMVars (← goal.getType))
  if t.isAppOf ``Both || t.isAppOf ``Step then
    return ← opened (← goal.replaceTargetDefEq ((← delta? t).getD t).headBeta)
  if t.isForall then
    let (hs, goal) ← (← goal.replaceTargetDefEq t).introN 4
    return ← (← absorb goal hs.toList).flatMapM settle
  settle (← goal.replaceTargetDefEq t)

/-- Applies a two-run lemma at the head of both programs. -/
def lemmaAt (goal : MVarId) (fact : Expr) (m m' : Expr) : MetaM (Option (List MVarId)) := do
  let (xs, _, type) ← forallMetaTelescope (← inferType fact)
  let (``Agree, #[_, _, s, p, p']) := type.getAppFnArgs | return none
  unless ← withReducible (isDefEq p m <&&> isDefEq p' m') do return none
  let mut left := []
  for x in xs do
    let x := x.mvarId!
    unless ← x.isAssigned do
      if ← isProp (← x.getType) then left := left ++ (← settle x)
  let proof ← instantiateMVars (mkAppN fact xs)
  let s ← whnfR (← instantiateMVars s)
  let rule := match s.getAppFn.constName? with
    | some ``Step => ``Agree.step
    | some ``Both => ``Agree.attempt
    | _ => ``Agree.call
  let rule ← mkConstWithFreshMVarLevels rule
  let (ys, _, t) ← forallMetaTelescope (← inferType rule)
  let steps ← ys.filterM fun y => do isProp (← inferType y)
  unless ← isDefEq (← inferType steps[0]!) (← inferType proof) <&&> isDefEq steps[0]! proof do return none
  unless ← isDefEq t (← goal.getType) do return none
  goal.assign (← instantiateMVars (mkAppN rule ys))
  let mut out := []
  for g in steps[1:] do
    let (fs, g) ← g.mvarId!.intros
    out := out ++ (← absorb g fs.toList)
  return some (out ++ left)

def attempt {α : Type} (x : MetaM (Option α)) : MetaM (Option α) :=
  observing? do
    let some a ← x | failure
    return a

/-- Follows one of the two calls alone, and closes the goal if it ends in an error on every path. -/
partial def alone (left : Bool) (goal : MVarId) (fuel : Nat := 200) : MetaM Bool := goal.withContext do
  if fuel == 0 then return false
  let type ← instantiateMVars (← goal.getType)
  let (``Agree, #[α, β, r, x, y]) := type.getAppFnArgs | return false
  let m ← norm (if left then x else y)
  let goal ← goal.replaceTargetDefEq (mkAppN type.getAppFn (if left then #[α, β, r, m, y] else #[α, β, r, x, m]))
  let rule := fun (l r : Name) => do
    observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels (if left then l else r))))
  let go := fun (gs : List MVarId) => gs.allM fun g => do alone left (← g.intros).2 (fuel - 1)
  if m.isAppOf ``Result.ok then
    let some [g] ← rule ``Agree.left ``Agree.right | return false
    let (_, g) ← g.intro1
    for n in (if left then [``Both.left, ``Step.left] else [``Both.right, ``Step.right]) do
      if let some [] ← observing? (withReducible (g.apply (← mkConstWithFreshMVarLevels n))) then return true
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
    if i.isAppOf ``Result.ok then return ← go (← (← rule ``Agree.okL ``Agree.okR).getDM (throwError "no rule"))
    if i.isAppOf ``Std.bind then return ← go (← (← rule ``Agree.assocL ``Agree.assocR).getDM (throwError "no rule"))
    let some gs ← rule ``Agree.skipL ``Agree.skipR | return false
    return ← go gs
  if m.isAppOf ``ite then return ← go (← (← rule ``Agree.splitL ``Agree.splitR).getDM (throwError "no rule"))
  return false

/-- One step of the two calls. -/
def advance (goal : MVarId) : MetaM (Option (List MVarId)) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let (``Agree, #[α, β, r, x, y]) := type.getAppFnArgs | return none
  let u := type.getAppFn.constLevels!
  let (x, y) := (← norm x, ← norm y)
  let goal ← goal.replaceTargetDefEq (mkAppN (.const ``Agree u) #[α, β, r, x, y])
  let ruled := fun (n : Name) => do
    observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels n)))
  let isOk := fun (e : Expr) => e.isAppOf ``Result.ok
  let inner := fun (e : Expr) => if e.isAppOf ``Std.bind then some e.getAppArgs[2]! else none
  -- A program that has returned.
  if isOk x && isOk y then
    let some [g] ← ruled ``Agree.ret | return none
    for n in [``Both.left, ``Both.right, ``Step.left, ``Step.right] do
      if let some [] ← observing? (withReducible (g.apply (← mkConstWithFreshMVarLevels n))) then return some []
    return some (← opened g)
  for (n, e, ns) in [(``Agree.left, x, [``Both.left, ``Step.left]), (``Agree.right, y, [``Both.right, ``Step.right])] do
    if isOk e then
      for m in ns do
        let done ← observing? do
          let [g] ← withReducible (goal.apply (← mkConstWithFreshMVarLevels n)) | failure
          let [] ← withReducible ((← g.intro1).2.apply (← mkConstWithFreshMVarLevels m)) | failure
        if done.isSome then return some []
  -- A step that needs no reading.
  if let some m := inner x then
    if isOk m then return ← ruled ``Agree.okL
    if m.isAppOf ``Std.bind then return ← ruled ``Agree.assocL
    if m.isAppOf ``Result.fail then return ← ruled ``Agree.failed'
  if let some m := inner y then
    if isOk m then return ← ruled ``Agree.okR
    if m.isAppOf ``Std.bind then return ← ruled ``Agree.assocR
  if x.isAppOf ``Result.fail then return ← ruled ``Agree.failed
  -- A value that the programs read.
  for e in [x, y] do
    if let some d ← awaited e then
      let d' ← whnfR d
      if d'.isFVar then
        let goal ← if d == d' then pure goal else
          goal.replaceTargetDefEq (mkAppN (.const ``Agree u) #[α, β, r, x.replace (if · == d then some d' else none),
            y.replace (if · == d then some d' else none)])
        return some ((← goal.cases d'.fvarId!).toList.map (·.mvarId))
      let f := fun (e : Expr) => do
        let some b ← awaited e | return e
        if ← withReducible (isDefEq b d') then
          return e.replace (if · == b then some d' else none)
        else return e
      let t := mkAppN (.const ``Agree u) #[α, β, r, ← f x, ← f y]
      let (vs, goal) ← (← goal.replaceTargetDefEq t).generalize #[{expr := d'}]
      return some ((← goal.cases vs[0]!).toList.map (·.mvarId))
  if let (some c, some c') := (isIte x, isIte y) then
    unless ← withReducible (isDefEq c c') do return none
    let bound := x.isAppOf ``Std.bind
    let goal ← goal.replaceTargetDefEq (mkAppN (.const ``Agree u) #[α, β, r, x, y.replace (if · == c' then some c else none)])
    let ruled := fun (n : Name) => do
      observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels n)))
    let w ← whnfR c
    if let some (_, b, t) := w.eq? then
      if t.isConstOf ``Bool.true then
        let b' ← withDefault (whnf b)
        if b'.isConstOf ``Bool.true || b'.isConstOf ``Bool.false then
          let yes := b'.isConstOf ``Bool.true
          let some gs ← ruled (match yes, bound with
            | true, true => ``Agree.yes' | true, false => ``Agree.yes
            | false, true => ``Agree.no' | false, false => ``Agree.no) | return none
          let [p, g] := gs | return none
          let proof ← if yes then mkEqRefl t else pure (mkConst ``Bool.false_ne_true)
          p.assign (← mkExpectedTypeHint proof (← p.getType))
          return some [g]
        let b' ← whnfR b
        if b'.isFVar then return some ((← goal.cases b'.fvarId!).toList.map (·.mvarId))
    for (pos, n) in [(true, if bound then ``Agree.yes' else ``Agree.yes), (false, if bound then ``Agree.no' else ``Agree.no)] do
      let _ := pos
      if let some [p, g] ← ruled n then
        if ← withReducible p.assumptionCore then return some [g]
    let some gs ← ruled (if bound then ``Agree.choice' else ``Agree.choice) | return none
    return some (← gs.mapM fun g => return (← g.intro1).2)
  -- A call.
  let (some m, some m') := (inner x, inner y) |
    if x.isAppOf ``Std.bind || y.isAppOf ``Std.bind then return none
    return ← ruled ``Agree.tail
  if ← withReducible (isDefEq m m') then
    let goal ← goal.replaceTargetDefEq (mkAppN (.const ``Agree u)
      #[α, β, r, x, mkAppN y.getAppFn (y.getAppArgs.set! 2 m)])
    let some [g] ← (observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels ``Agree.both)))) | return none
    let (h, g) ← g.intro1
    return some (← absorb g [h])
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    let (_, _, t) ← forallMetaTelescope decl.type
    if t.isAppOf ``Agree then
      if let some gs ← attempt (lemmaAt goal decl.toExpr m m') then return some gs
  let some f ← head m | return none
  for n in ((calls.getState (← getEnv)).find? f).getD [] do
    if let some gs ← attempt (do lemmaAt goal (← mkConstWithFreshMVarLevels n) m m') then
      return some gs
  return none

partial def run (goal : MVarId) (fuel : Nat := 5000) : MetaM (List MVarId) := do
  if fuel == 0 then return [goal]
  let s ← saveState
  let some gs ← advance goal |
    s.restore
    for left in [true, false] do
      if let some _ ← observing? (do unless ← alone left goal do throwError "no error") then return []
    return [goal]
  gs.flatMapM fun g => do
    if (← instantiateMVars (← g.getType)).isAppOf ``Agree then run g (fuel - 1) else return [g]

end Walk

/-- Walks through two calls of the same program. -/
elab "walk" : tactic => liftMetaTactic (Walk.run ·)

/-- One step of `walk`. -/
elab "walk1" : tactic => liftMetaTactic fun g => do
  let some gs ← Walk.advance g | throwError "no step"
  return gs

/-- Closes what follows from the facts at hand about two results. -/
elab "settle" : tactic => liftMetaTactic Walk.settle

end LocalProof
