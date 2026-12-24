import Proof.Local.Walk
import Proof.Dispatch.Sizes

/-! # A call keeps the image

No handler changes the image. The loop of a worker needs this for the records of HPCC: a record goes to the target of a link of the image, and the
loop sends it only if this is another LP.

`keeps_image f` proves it for the function `f` and for each function under it that returns a state. The proof of each is the same walk along its branches. -/

namespace RoundCode

open Lean Meta Elab Aeneas Aeneas.Std Result RustTime
open DispatchProof.Sizes (Holds)

/-- Each state in a value has the image `im`, also the one that a function in it returns. -/
class Within (α : Type) where
  on : image.SimulationImage → α → Prop

@[reducible] instance : Within scalar.TransitionState := ⟨fun im x => x.image = im⟩
@[reducible] instance : Within image.SimulationImage := ⟨fun im x => x = im⟩
@[reducible] instance {α β : Type} [Within α] [Within β] : Within (α × β) := ⟨fun im v => Within.on im v.1 ∧ Within.on im v.2⟩
@[reducible] instance {α β : Type} [Within β] : Within (α → β) := ⟨fun im f => ∀ a, Within.on im (f a)⟩
@[reducible] instance (priority := low) {α : Type} : Within α := ⟨fun _ _ => True⟩

section
variable {α β : Type} {P : β → Prop} {Q : α → Prop} {i : Result α} {f : α → Result β}
theorem Holds.step (one : Holds i Q) (rest : ∀ v, Q v → Holds (f v) P) : Holds (Std.bind i f) P := .bind fun v run => rest v (one v run)
theorem Holds.skip (rest : ∀ v, Holds (f v) P) : Holds (Std.bind i f) P := .bind fun v _ => rest v
theorem Holds.either {c : Prop} [Decidable c] {a b : Result β} (one : Holds a P) (two : Holds b P) : Holds (if c then a else b) P := by split <;> assumption
end

namespace Image

initialize known : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  let add := fun (m : NameMap Name) ((f, t) : Name × Name) => m.insert f t
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := fun es => es.foldl (fun m e => e.foldl add m) {} }

/-- The type has a state in it, or its image alone. -/
partial def stateful (type : Expr) : MetaM Bool := do
  let t ← whnfR type
  if t.isAppOf ``Prod then return (← stateful t.getAppArgs[0]!) || (← stateful t.getAppArgs[1]!)
  if let .forallE _ _ b _ := t then return !b.hasLooseBVars && (← stateful b)
  return t.isConstOf ``scalar.TransitionState || t.isConstOf ``image.SimulationImage

/-- What `Within.on` says for its type. -/
def shown (e : Expr) : MetaM Expr := do
  let e ← whnfR e
  if e.isAppOf ``Within.on then whnf e else return e

/-- Splits a value into its parts and a fact into its conjuncts. -/
partial def parts (goal : MVarId) : List FVarId → MetaM MVarId
  | [] => return goal
  | h :: rest => goal.withContext do
    let some decl := (← getLCtx).find? h | parts goal rest
    let type ← shown (← instantiateMVars decl.type)
    let c := type.getAppFn.constName?
    if c == some ``Prod || c == some ``And then
      let #[s] ← goal.cases h | throwError "one case"
      return ← parts s.mvarId (s.fields.toList.filterMap (·.fvarId?) ++ rest.map fun f => (s.subst.get f).fvarId!)
    if c == some ``True then return ← parts (← goal.clear h) rest
    parts goal rest

/-- The images of the states in a result. -/
partial def close (goal : MVarId) (fuel : Nat := 50) : MetaM (List MVarId) := goal.withContext do
  if fuel == 0 then return [goal]
  let type ← shown (← instantiateMVars (← goal.getType))
  let goal ← goal.replaceTargetDefEq type
  if type.isForall then return ← close (← goal.intro1).2 (fuel - 1)
  if type.isAppOf ``True then goal.assign (mkConst ``trivial); return []
  if type.isAppOf ``And then return ← (← goal.constructor).flatMapM (close · (fuel - 1))
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    unless decl.isImplementationDetail do
      if ← isProp decl.type then
        if let some [] ← observing? (goal.apply decl.toExpr) then return []
  if let some x := type.eq?.map (·.2.1) then
    if x.isAppOf ``scalar.TransitionState.image then
      let s ← whnfCore x.appArg!
      if let some d ← LocalProof.Walk.awaited s then
        let goal ← goal.replaceTargetDefEq (← mkEq (mkApp x.appFn! s) type.eq?.get!.2.2)
        let d' ← whnfR d
        let cs ← if d'.isFVar then goal.cases d'.fvarId! else do
          let (vs, goal) ← goal.generalize #[{expr := d}]
          goal.cases vs[0]!
        return ← cs.toList.flatMapM fun s => close s.mvarId (fuel - 1)
  return [goal]

/-- The walk along the branches of a call. -/
partial def walk (im : Expr) (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let type ← LocalProof.Walk.target goal
  let (``Holds, #[α, m, p]) := type.getAppFnArgs | return [goal]
  let m ← LocalProof.Walk.norm m
  let goal ← goal.replaceTargetDefEq (mkAppN type.getAppFn #[α, m, p])
  let on := fun (goal : MVarId) (rule : Name) => do goal.apply (← mkConstWithFreshMVarLevels rule)
  let split := fun (cs : Array CasesSubgoal) => cs.toList.flatMapM fun s => walk im s.mvarId
  if m.isAppOf ``Std.bind then
    let #[α', β, i, f] := m.getAppArgs | return [goal]
    let enter := fun (goal : MVarId) (n : Nat) => do
      let (hs, goal) ← goal.introN n
      walk im (← parts goal hs.toList)
    if ← stateful α' then
      let q ← mkAppOptM ``Within.on #[α', none, im]
      let rule ← mkAppOptM ``Holds.step #[α', β, p, q, i, f]
      let [one, rest] ← goal.apply rule | return [goal]
      return (← walk im one) ++ (← enter rest 2)
    let [rest] ← on goal ``Holds.skip | return [goal]
    return ← enter rest 1
  if m.isAppOf ``Result.ok then
    let [g] ← on goal ``Holds.pure | return [goal]
    return ← close (← g.replaceTargetDefEq (← g.getType).headBeta)
  if m.isAppOf ``Result.fail then return ← on goal ``Holds.fail
  if m.isAppOf ``ite then return ← (← on goal ``Holds.either).flatMapM (walk im)
  if let some d ← LocalProof.Walk.awaited m then
    let d' ← whnfR d
    if d'.isFVar then return ← split (← goal.cases d'.fvarId!)
    let (vs, goal) ← goal.generalize #[{expr := d}]
    return ← split (← goal.cases vs[0]!)
  unless ← stateful α do return ← close (← goal.introN 2).2
  if m.getAppFn.isFVar then
    for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
      if (← instantiateMVars decl.type).headBeta.getForallBody.isAppOf ``Holds then
        if let some gs ← observing? (goal.apply decl.toExpr) then return ← gs.flatMapM close
  let some c := m.getAppFn.constName? | return [goal]
  if let some l := (known.getState (← getEnv)).find? c then
    return ← (← goal.apply (← mkConstWithFreshMVarLevels l)).flatMapM close
  if (c.toString.splitOn "_loop").length > 1 then return [goal]
  let some m' ← unfoldDefinition? m | return [goal]
  walk im (← goal.replaceTargetDefEq (mkAppN type.getAppFn #[α, m', p]))

/-- The statement for the function `f`. -/
def statement (f : Name) : MetaM (Option Expr) := do
  let info ← getConstInfo f
  forallTelescope info.type fun xs r => do
    let r ← whnfR r
    unless r.isAppOf ``Result do return none
    unless ← stateful r.appArg! do return none
    withLocalDeclD `im (mkConst ``image.SimulationImage) fun im => do
      let q ← mkAppOptM ``Within.on #[r.appArg!, none, im]
      let mut goal ← mkAppM ``Holds #[mkAppN (.const f (info.levelParams.map .param)) xs, q]
      for x in xs.reverse do
        if ← stateful (← inferType x) then goal ← mkArrow (← mkAppOptM ``Within.on #[← inferType x, none, im, x]) goal
      mkForallFVars (xs.push im) goal

/-- Proves the statement for `f` after those for the functions that it calls. -/
partial def prove (done : IO.Ref NameSet) (f : Name) : MetaM Unit := do
  if (← done.get).contains f then return
  done.modify (·.insert f)
  unless (`RustTime).isPrefixOf f do return
  let some (.defnInfo info) := (← getEnv).find? f | return
  for g in info.value.getUsedConstants do prove done g
  if (known.getState (← getEnv)).contains f then return
  let some type ← statement f | return
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  let left ← withCurrHeartbeats do
    let (_, goal) ← proof.mvarId!.intros
    goal.withContext do
      let t ← LocalProof.Walk.target goal
      let #[α, m, p] := t.getAppArgs | throwError "no call"
      let some m' ← unfoldDefinition? m | throwError "{f} has no definition"
      walk p.getAppArgs[2]! (← goal.replaceTargetDefEq (mkAppN t.getAppFn #[α, m', p]))
  unless left.isEmpty do throwError "{f} is left with\n{left.head!}"
  let decl := `RoundCode.Image ++ f.replacePrefix `RustTime .anonymous
  let value ← instantiateMVars proof
  addDecl (.thmDecl { «name» := decl, levelParams := info.levelParams, type := type, value := value })
  modifyEnv fun env => known.addEntry env (f, decl)

/-- `keeps_image f`: no call of `f` changes the image. -/
elab "keeps_image " f:ident : command => Command.liftTermElabM do
  prove (← IO.mkRef {}) (← realizeGlobalConstNoOverloadWithInfo f)

/-- The walk for the body of a loop; the induction hypothesis closes the next turn. -/
elab "image_walk " im:term : tactic => Tactic.withMainContext do
  Tactic.replaceMainGoal (← walk (← Tactic.elabTerm im none) (← Tactic.getMainGoal))

/-- `image_kept f by t`: the theorem `t` says it for the loop `f`. -/
elab "image_kept " f:ident " by " t:ident : command => Command.liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo f
  let t ← realizeGlobalConstNoOverloadWithInfo t
  modifyEnv fun env => known.addEntry env (f, t)

end Image
end RoundCode
