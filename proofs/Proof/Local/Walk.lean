import Proof.Local.Follow

/-! # The tactic `walk`

`walk` takes two calls of one function, side by side, through `Agree` or `Follow`. At each step it
* takes a step that is the same in both calls once,
* uses a two-run lemma, tagged `@[agree]` or in the context, where the steps differ,
* splits on a value that both calls read, and
* follows an error to the end, where nothing is left to prove: in either call for `Agree`, in the first one for `Follow`.

It stops where none of this applies and leaves the goal. `settle` closes the goals about the
results: equal values, and a relation between states whose fields are known. -/

namespace LocalProof

open Lean Meta Elab Tactic Aeneas Aeneas.Std

initialize registerTraceClass `walk

/-- The two relations of two calls. The rules of each have its name as their prefix. -/
def related (n : Name) : Bool := n == ``Agree || n == ``Follow

/-- The two-run lemmas by the relation and the function that they speak about. -/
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
        let (rel, #[_, _, _, m, _]) := goal.getAppFnArgs | throwError "not a statement about two calls"
        unless related rel do throwError "not a statement about two calls"
        return (← head m).map (rel ++ ·)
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

/-- Lemmas that close a goal about two written states, from the same relation between the states before. -/
initialize writes : SimplePersistentEnvExtension (Name × Name) (NameMap (List Name)) ←
  let add := fun (m : NameMap (List Name)) ((f, t) : Name × Name) => m.insert f ((m.find? f).getD [] ++ [t])
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := fun es => es.foldl (fun m e => e.foldl add m) {} }

initialize registerBuiltinAttribute {
  «name» := `write
  descr := "a relation still holds after a write to both states"
  add := fun decl _ _ => do
    let r ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ goal => return goal.getAppFn.constName!
    modifyEnv fun env => writes.addEntry env (r, decl) }

/-- Equations that turn a condition of the second program into the condition of the first one. -/
initialize asks : SimpExtension ← registerSimpAttr `asks "a condition that two related states answer in the same way"

namespace Walk

/-- `x`, or nothing if it fails or takes long. -/
def attempt {α : Type} (x : MetaM (Option α)) : MetaM (Option α) := do
  let s ← saveState
  let now ← IO.getNumHeartbeats
  let out ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := 20000 * 1000 }) x) fun _ => return none
  if out.isNone then s.restore
  return out

/-- The goal without annotations. -/
def target (goal : MVarId) : MetaM Expr := return (← instantiateMVars (← goal.getType)).cleanupAnnotations.headBeta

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

/-- The value of `e`, with a field read by its name, as the programs read it. -/
def valueOf (e : Expr) : MetaM Expr := do
  let e ← whnfR e
  let .proj s i b := e | return e
  let some info := getStructureInfo? (← getEnv) s | return e
  mkProjection b info.fieldNames[i]!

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
      if let some (.inductInfo info) := (← getEnv).find? r then
        if !isStructure (← getEnv) r && (← isProp type) && !info.isRec then
          if let some gs ← observing? (parts goal) then return gs
      let some shared := (shapes.getState (← getEnv)).find? r | absorb goal rest
      let some fact ← observing? (mkAppM shared #[mkFVar h]) | absorb goal rest
      let states := type.getAppArgs.filter (·.isFVar)
      if states.size < 2 && !(← inferType fact).isEq then return ← absorb goal rest
      let (f, goal) ← (← goal.assert `shape (← inferType fact) fact).intro1
      absorb goal (f :: rest)
    | none => absorb goal rest

/-- Closes a goal with a fact, or with a part of it. -/
partial def useFact (goal : MVarId) (type fact : Expr) (depth : Nat) : MetaM Bool := do
  let s ← saveState
  let (xs, _, t) ← forallMetaTelescope (← inferType fact)
  if ← withReducible (isDefEq t type) then
    let proof ← instantiateMVars (mkAppN fact xs)
    unless proof.hasExprMVar do goal.assign proof; return true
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

mutual

/-- Closes a goal about results: parts, equal values, known facts, writes, cases. The rest is left. -/
partial def settle (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  let goal ← if type == (← goal.getType) then pure goal else goal.replaceTargetDefEq type
  if ← known goal then return []
  if type.isForall then let (_, goal) ← goal.intros; return ← settle goal
  match type.getAppFn.constName? with
  | some ``True => goal.assign (mkConst ``trivial); return []
  | some ``Eq =>
    if let some _ ← observing? (withReducible goal.applyRfl) then return []
    if let some _ ← attempt (do withDefault goal.applyRfl; return some ()) then return []
    return [goal]
  | some ``Exists =>
    let [w, p] ← goal.applyConst ``Exists.intro {newGoals := .all} | return [goal]
    let (p, w) := if (← isProp (← w.getType)) then (w, p) else (p, w)
    let left ← settle p
    return left ++ (if ← w.isAssigned then [] else [w])
  | some c =>
    if let some ls := (writes.getState (← getEnv)).find? c then
      -- A write lemma names the tables, so the fields of the states must be visible.
      let type ← mkAppN type.getAppFn <$> type.getAppArgs.mapM fun x => do
        let x ← whnfR x
        if ← isValue x then mkAppN x.getAppFn <$> x.getAppArgs.mapM fun y => whnfR y else return x
      let goal ← goal.replaceTargetDefEq type
      let mut found := none
      let mut open' := 0
      for l in ls do
        if let some gs ← written goal type c l then
          if gs.isEmpty then return []
          if found.isNone || gs.length < open' then (found, open') := (some l, gs.length)
      if let some l := found then if let some gs ← written goal type c l true then return gs
      return [goal]
    if isStructure (← getEnv) c then return ← (← goal.constructor).flatMapM settle
    if let some (.inductInfo info) := (← getEnv).find? c then
      for rule in info.ctors do
        let done ← observing? do
          let gs ← withReducible (goal.apply (← mkConstWithFreshMVarLevels rule))
          -- The facts first. They name the values.
          for g in gs do unless ← g.isAssigned do if ← isProp (← g.getType) then let [] ← settle g | failure
          for g in gs do unless ← g.isAssigned do failure
        if done.isSome then return []
    return [goal]
  | none => return [goal]

/-- Applies the lemma `l` about a write to the latest fact of the relation `c`. -/
partial def written (goal : MVarId) (type : Expr) (c l : Name) (keep : Bool := false) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    if (← instantiateMVars decl.type).isAppOf c then
      let out ← observing? do
        let rule ← mkConstWithFreshMVarLevels l
        let (xs, _, t) ← forallMetaTelescope (← inferType rule)
        let some fact ← xs.findM? fun x => return (← inferType x).isAppOf c | failure
        guard (← isDefEq (← inferType fact) (← inferType decl.toExpr))
        guard (← isDefEq fact decl.toExpr)
        guard (← isDefEq t type)
        let mut left := []
        for x in xs do
          unless ← x.mvarId!.isAssigned do if ← isProp (← inferType x) then left := left ++ (← settle x.mvarId!)
        goal.assign (← instantiateMVars (mkAppN rule xs))
        return left
      match out with
      | some [] => return out
      | some gs => if keep then return some gs else s.restore; return some gs
      | none => pure ()
  return none

end

/-- A goal `Step Q x y` or `Both Q r r'` about results that are both `Ok`. -/
partial def opened (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let t ← whnfR (← instantiateMVars (← goal.getType))
  if t.isAppOf ``Step then return ← opened (← goal.replaceTargetDefEq ((← delta? t).getD t).headBeta)
  if t.isAppOf ``Both then
    let (hs, goal) ← (← goal.replaceTargetDefEq ((← delta? t).getD t).headBeta).introN 4
    return ← (← absorb goal hs.toList).flatMapM settle
  settle (← goal.replaceTargetDefEq t)

/-- Follows one of the two calls alone, and closes the goal if it ends in an error on every path. -/
partial def alone (left : Bool) (goal : MVarId) (fuel : Nat := 200) : MetaM Bool := goal.withContext do
  if fuel == 0 then return false
  let type ← target goal
  let (rel, #[α, β, r, x, y]) := type.getAppFnArgs | return false
  unless rel == ``Agree || left && rel == ``Follow do return false
  let m ← norm (if left then x else y)
  let goal ← goal.replaceTargetDefEq (mkAppN type.getAppFn (if left then #[α, β, r, m, y] else #[α, β, r, x, m]))
  let rule := fun (l r : Name) => do
    observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels (rel ++ if left then l else r))))
  let go := fun (gs : List MVarId) => gs.allM fun g => do alone left (← g.intros).2 (fuel - 1)
  if m.isAppOf ``Result.ok then
    if rel == ``Follow then return (← rule `stopT `stopT).isSome || (← rule `stopS `stopS).isSome
    let some [g] ← rule `left `right | return false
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
    if i.isAppOf ``Result.ok then return ← go (← (← rule `okL `okR).getDM (throwError "no rule"))
    if i.isAppOf ``Std.bind then return ← go (← (← rule `assocL `assocR).getDM (throwError "no rule"))
    -- A function that receives the error is followed to where it returns it.
    if ← i.getAppArgs.anyM fun a => return (← whnfR a).isAppOf ``core.result.Result.Err then
      if let some i' ← unfoldDefinition? i then
        let m := mkAppN m.getAppFn (m.getAppArgs.set! 2 i')
        return ← go [← goal.replaceTargetDefEq (mkAppN type.getAppFn (if left then #[α, β, r, m, y] else #[α, β, r, x, m]))]
    let some gs ← rule `skipL `skipR | return false
    return ← go gs
  if m.isAppOf ``ite then return ← go (← (← rule `splitL `splitR).getDM (throwError "no rule"))
  return false

/-- `alone`, or nothing happens. -/
def fails (left : Bool) (goal : MVarId) : MetaM Bool :=
  return (← observing? do unless ← alone left goal do throwError "no error").isSome

/-- Applies a two-run lemma at the head of both programs. -/
def lemmaAt (goal : MVarId) (fact : Expr) (m m' : Expr) (mode : TransparencyMode := .reducible)
    (strict : Bool := false) : MetaM (Option (List MVarId)) := do
  let (xs, _, type) ← withReducible (forallMetaTelescopeReducing (← instantiateMVars (← inferType fact)))
  let (rel, #[_, _, s, p, p']) := (← whnfR type).getAppFnArgs | return none
  unless related rel && (← target goal).isAppOf rel do return none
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
    | some ``Step | some ``Steps => `step
    | some ``Both | some ``Tries => `attempt
    | _ => `call
  let rule ← mkConstWithFreshMVarLevels (rel ++ rule)
  let (ys, _, t) ← forallMetaTelescope (← inferType rule)
  let steps ← ys.filterM fun y => do isProp (← inferType y)
  unless ← isDefEq (← inferType steps[0]!) (← inferType proof) <&&> isDefEq steps[0]! proof do return none
  unless ← isDefEq t (← target goal) do return none
  goal.assign (← instantiateMVars (mkAppN rule ys))
  let mut out := []
  for g in steps[1:], i in [0:3] do
    let (fs, g) ← g.mvarId!.intros
    if i == 1 then if ← fails true g then continue
    if i == 2 && rel == ``Agree then if ← fails false g then continue
    out := out ++ (← absorb g fs.toList)
  return some (out ++ left)


/-- A function of the engine that lends a part of its argument, or changes a host or its link. What it gives back must be known, even if both
    calls have the same argument. -/
def lends (m : Expr) : MetaM Bool := do
  let some f := m.getAppFn.constName? | return false
  unless (`RustTime.scalar).isPrefixOf f || (`RustTime.image).isPrefixOf f do return false
  return ((← inferType m).find? fun t => t.isForall || t.isConstOf `RustTime.image.HostPfcState || t.isConstOf `RustTime.image.HostState).isSome

theorem ite_as {α : Type} {c c' : Prop} [Decidable c] [Decidable c'] (h : c' = c) (a b : α) : (if c' then a else b) = if c then a else b := by
  subst h; congr

/-- Where the second program asks `c'`, it asks `c`, if equations between numbers in the context or tagged `@[asks]` make them equal. -/
def asked (goal : MVarId) (type : Expr) (c c' : Expr) : MetaM (Option MVarId) := do
  let mut thms : SimpTheorems := {}
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail do
      if let some (t, _, _) := (← instantiateMVars decl.type).eq? then
        if (← whnfR t).isAppOf ``UScalar || t.isAppOf ``Usize then
          thms ← thms.add (.fvar decl.fvarId) #[] decl.toExpr
  let ctx ← Simp.mkContext (simpTheorems := #[thms, ← asks.getTheorems])
  let (r, _) ← simp c' ctx
  unless ← withReducible (isDefEq r.expr c) do return none
  let h ← r.getProof
  let args := type.getAppArgs
  let y := args[4]!
  let (inner, back) := if y.isAppOf ``Std.bind then (y.getAppArgs[2]!, fun z => mkAppN y.getAppFn (y.getAppArgs.set! 2 z)) else (y, id)
  let parts := inner.getAppArgs
  let e ← mkAppOptM ``ite_as #[parts[0]!, c, c', none, parts[2]!, ← mkExpectedTypeHint h (← mkEq c' c), parts[3]!, parts[4]!]
  let some (α, _, _) := (← inferType e).eq? | return none
  let whole := .lam `z α (mkAppN type.getAppFn (args.set! 4 (back (.bvar 0)))) .default
  let e ← mkCongrArg whole e
  let some (_, _, new) := (← inferType e).eq? | return none
  return some (← goal.replaceTargetEq new.headBeta e)

/-- One step of the two calls. -/
def advance (goal : MVarId) : MetaM (Option (List MVarId)) := goal.withContext do
  let type ← target goal
  let (rel, #[α, β, r, x, y]) := type.getAppFnArgs | return none
  unless related rel do return none
  let u := type.getAppFn.constLevels!
  let (x, y) := (← norm x, ← norm y)
  let goal ← goal.replaceTargetDefEq (mkAppN (.const rel u) #[α, β, r, x, y])
  let ruled := fun (n : Name) => do
    observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels (rel ++ n))))
  let ruled' := fun (n : Name) => do
    if let some gs ← ruled n then return some gs
    observing? (goal.apply (← mkConstWithFreshMVarLevels (rel ++ n)))
  let isOk := fun (e : Expr) => e.isAppOf ``Result.ok
  let inner := fun (e : Expr) => if e.isAppOf ``Std.bind then some e.getAppArgs[2]! else none
  -- A program that has returned.
  if rel == ``Follow && isOk x then
    for n in [`stopT, `stopS] do if let some [] ← ruled n then return some []
    if isOk y then
      for n in [`retT, `retS, `retP] do
        if let some [g] ← ruled n then return some (← settle (← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta))
      -- A result that no step has read: an error, or not.
      let v ← whnfR x.getAppArgs[1]!
      let v := if v.isAppOf ``Prod.mk then v.getAppArgs[2]! else v
      unless (← whnfR (← inferType v)).isAppOf ``core.result.Result do return none
      let v' ← whnfR v
      if v'.isFVar then return some ((← goal.cases v'.fvarId!).toList.map (·.mvarId))
      if ← isValue v' then return none
      let (vs, goal) ← goal.generalize #[{expr := v}]
      return some ((← goal.cases vs[0]!).toList.map (·.mvarId))
  if isOk x && isOk y then
    let some [g] ← ruled `ret | return none
    for n in [``Both.left, ``Both.right, ``Step.left, ``Step.right] do
      if let some [] ← observing? (withReducible (g.apply (← mkConstWithFreshMVarLevels n))) then return some []
    return some (← opened g)
  for (n, e, ns) in [(``Agree.left, x, [``Both.left, ``Step.left]), (``Agree.right, y, [``Both.right, ``Step.right])] do
    if rel == ``Agree && isOk e then
      for m in ns do
        let done ← observing? do
          let [g] ← withReducible (goal.apply (← mkConstWithFreshMVarLevels n)) | failure
          let [] ← withReducible ((← g.intro1).2.apply (← mkConstWithFreshMVarLevels m)) | failure
        if done.isSome then return some []
      let done ← observing? do
        let [g] ← withReducible (goal.apply (← mkConstWithFreshMVarLevels n)) | failure
        let [] ← settle (← g.intro1).2 | failure
      if done.isSome then return some []
  -- A step that needs no reading.
  if let some m := inner x then
    if isOk m then return ← ruled' `okL
    if m.isAppOf ``Std.bind then return ← ruled `assocL
    if m.isAppOf ``Result.fail then return ← ruled `failed'
  if let some m := inner y then
    if isOk m then return ← ruled' `okR
    if m.isAppOf ``Std.bind then return ← ruled `assocR
  if x.isAppOf ``Result.fail then return ← ruled `failed
  -- A value that the programs read.
  for e in [x, y] do
    if let some d ← awaited e then
      let mut d' ← whnfR d
      -- The other program may wait for a value that is computed from this one. Then the split must reach it there.
      for e in [x, y] do
        if let some b ← awaited e then
          unless ← withReducible (isDefEq b d') do
            let named ← valueOf d
            if (← kabstract b named).hasLooseBVars then d' := named
      if d'.isFVar then
        let goal ← if d == d' then pure goal else
          goal.replaceTargetDefEq (mkAppN (.const rel u) #[α, β, r, x.replace (if · == d then some d' else none),
            y.replace (if · == d then some d' else none)])
        return some ((← goal.cases d'.fvarId!).toList.map (·.mvarId))
      let f := fun (e : Expr) => do
        let some b ← awaited e | return e
        if ← withReducible (isDefEq b d') then
          return e.replace (if · == b then some d' else none)
        else return e
      let t := mkAppN (.const rel u) #[α, β, r, ← f x, ← f y]
      -- The link control of a port is a fact that a write of the port needs: its kind, and what comes back from a loan.
      let back := (← whnfR (← inferType d')).app2? ``Prod |>.any fun (α, _) => α.isAppOfArity ``Option 1 && α.appArg!.isConstOf `RustTime.image.SwitchLinkControl
      let control := back || match d' with
        | .proj s i _ => s == `RustTime.image.SwitchQueueState && i == 4
        | _ => d'.isAppOf `RustTime.image.SwitchQueueState.pfc
      let fact? := if control then some `control else none
      let (vs, goal) ← (← goal.replaceTargetDefEq t).generalize #[{expr := d', hName? := fact?}]
      return some ((← goal.cases vs[0]!).toList.map (·.mvarId))
  -- A condition on what only one of the two states has. Its error branch ends here.
  let apart := fun (left : Bool) => do
    let some gs ← ruled (if left then `splitL else `splitR) | return none
    return some (← gs.filterMapM fun g => do
      let (_, g) ← g.intros
      return if ← fails left g then none else some g)
  let (c?, c'?) := (isIte x, isIte y)
  if c?.isSome != c'?.isSome then
    if x.isAppOf ``ite then return ← apart true
    if y.isAppOf ``ite then return ← apart false
  if let (some c, some c') := (c?, c'?) then
    unless ← withReducible (isDefEq c c') do
      if rel == ``Follow then if let some g ← attempt (asked goal (mkAppN (.const rel u) #[α, β, r, x, y]) c c') then return some [g]
      return ← if x.isAppOf ``ite then apart true else return none
    let bound := x.isAppOf ``Std.bind
    let goal ← goal.replaceTargetDefEq (mkAppN (.const rel u) #[α, β, r, x, y.replace (if · == c' then some c else none)])
    let ruled := fun (n : Name) => do
      observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels (rel ++ n))))
    let w ← whnfR c
    if let some (_, b, t) := w.eq? then
      if t.isConstOf ``Bool.true then
        let b' ← withDefault (whnf b)
        if b'.isConstOf ``Bool.true || b'.isConstOf ``Bool.false then
          let yes := b'.isConstOf ``Bool.true
          let some gs ← ruled (match yes, bound with
            | true, true => `yes' | true, false => `yes
            | false, true => `no' | false, false => `no) | return none
          let [p, g] := gs | return none
          let proof ← if yes then mkEqRefl t else pure (mkConst ``Bool.false_ne_true)
          p.assign (← mkExpectedTypeHint proof (← p.getType))
          return some [g]
        let b' ← whnfR b
        if b'.isFVar then return some ((← goal.cases b'.fvarId!).toList.map (·.mvarId))
    for n in (if bound then [`yes', `no'] else [`yes, `no]) do
      let found ← observing? do
        let some [p, g] ← ruled n | failure
        unless ← withReducible p.assumptionCore do failure
        return g
      if let some g := found then return some [g]
    let some gs ← ruled (if bound then `choice' else `choice) | return none
    return some (← gs.mapM fun g => return (← g.intro1).2)
  -- A call.
  let (some m, some m') := (inner x, inner y) |
    if x.isAppOf ``Std.bind || y.isAppOf ``Std.bind then return none
    return ← ruled `tail
  if !(← pure (rel == ``Follow) <&&> lends m) && (← withReducible (isDefEq m m')) then
    -- A definition that only names a value is replaced by the value.
    if let some v ← unfoldDefinition? m then
      let v ← norm v
      if isOk v then
        return some [← goal.replaceTargetDefEq (mkAppN (.const rel u) #[α, β, r,
          mkAppN x.getAppFn (x.getAppArgs.set! 2 v), mkAppN y.getAppFn (y.getAppArgs.set! 2 v)])]
    let goal ← goal.replaceTargetDefEq (mkAppN (.const rel u)
      #[α, β, r, x, mkAppN y.getAppFn (y.getAppArgs.set! 2 m)])
    let some [g] ← (observing? (withReducible (goal.apply (← mkConstWithFreshMVarLevels (rel ++ `both))))) | return none
    let (h, g) ← g.intro1
    let (_, g) ← g.intro1
    return some (← absorb g [h])
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    let (_, _, t) ← withReducible (forallMetaTelescopeReducing (← instantiateMVars decl.type))
    if t.isAppOf rel then
      if let some gs ← attempt (lemmaAt goal decl.toExpr m m') then return some gs
  let some f ← head m | return none
  -- A row that only one of the two runs adds.
  let push := ``alloc.vec.Vec.push
  if (f == push) != m'.isAppOf push then
    if rel == ``Follow && f != push then return none
    let some gs ← ruled (if f == push then `skipL else `skipR) | return none
    return some (← gs.mapM fun g => return (← g.intro1).2)
  let lemmas := ((calls.getState (← getEnv)).find? (rel ++ f)).getD []
  for strict in [true, false] do
    for n in lemmas do
      for mode in [.reducible, .default] do
        if let some gs ← attempt (do lemmaAt goal (← mkConstWithFreshMVarLevels n) m m' mode strict) then return some gs
  -- A function without a lemma is walked through where it is called.
  if m'.getAppFn.constName? == some f then
    let some n ← unfoldDefinition? m | return none
    let some n' ← unfoldDefinition? m' | return none
    return some [← goal.replaceTargetDefEq (mkAppN (.const rel u) #[α, β, r,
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
    if (← target g).getAppFn.constName?.any related then run g (fuel - 1) else return [g]

end Walk

/-- Names what the states of the facts at hand share. -/
def Walk.named (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut facts := []
  for decl in (← getLCtx).decls.toArray.filterMap id do
    if let some r := (← instantiateMVars decl.type).getAppFn.constName? then
      if (shapes.getState (← getEnv)).contains r then facts := facts ++ [decl.fvarId]
  let [goal] ← absorb goal facts | return goal
  return goal

/-- Walks through two calls of the same program. -/
elab "walk" : tactic => liftMetaTactic fun goal => do Walk.run (← Walk.named goal)

/-- One step of `walk`. -/
elab "walk1" : tactic => liftMetaTactic fun g => do
  let some gs ← Walk.advance g | throwError "no step"
  return gs

/-- Closes what follows from the facts at hand about two results. -/
elab "settle" : tactic => liftMetaTactic Walk.settle

end LocalProof
