import Lean
import Proof.Time.Funs

/-! # What one call of the dispatcher does to the sprayer

A shipped handler changes the sprayer only through five shipped functions: the injection of a packet, the note of a marked path, the
drop of the choice of a packet that has left, the copy of a choice for a reply, and the PLB step of a labelled flow. `SprayMoves now asks x y` says that the state `y` comes
from `x` by such calls, that each injection and each note has the time `now`, and that each copy is one that `asks` permits. The command `prove_moves` proves this for a shipped function from its extracted body, function by function: it
walks along the binds and the branches, and uses the statement of each function that is called. The kernel checks each statement. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

/-- **What the event of a call permits**: `copy reply value` that a reply gets this choice, and `note flow value` that the flow hears of congestion
    on the path of this choice. `label flow event` permits the PLB step of the flow with this acknowledgment event. `drop` says whether the call may end the way of a packet and forget its choice. -/
structure Asks where
  copy : image.PacketDescriptor → U32 → Prop
  note : event.FlowId → U32 → Prop
  label : event.FlowId → plb.AckEvent → Prop
  drop : Prop

instance : CoeFun Asks fun _ => image.PacketDescriptor → U32 → Prop := ⟨Asks.copy⟩

/-- `asks'` permits what `asks` permits. -/
structure Asks.Weaker (asks asks' : Asks) : Prop where
  copy : ∀ reply value, asks reply value → asks' reply value
  note : ∀ flow value, asks.note flow value → asks'.note flow value
  label : ∀ flow event, asks.label flow event → asks'.label flow event
  drop : asks.drop → asks'.drop

/-- One change of the sprayer by a shipped function at the time `now`. A `still` step changes neither the image nor the sprayer. `asks` permits each
    `note` and each `label`. The packet of a
    `drop` is no longer stored. The packet of a `copy` is the reply that the call has just stored, and `asks` permits its choice. -/
inductive SprayMove (now : U64) (asks : Asks) (x y : scalar.TransitionState) : Prop
  | still (net : y.image = x.image) (same : y.spray = x.spray)
  | inject (packet : image.PacketDescriptor) (r)
      (run : scalar.TransitionState.spray_commit_injection x packet.flow packet.id now = ok (r, y))
  | note (flow : event.FlowId) (value : U32) (r) (heard : asks.note flow value)
      (run : scalar.TransitionState.spray_record_marked_feedback x flow now value = ok (r, y))
  | label (flow : event.FlowId) (event : plb.AckEvent) (r) (heard : asks.label flow event)
      (run : scalar.TransitionState.plb_ack x flow event = ok (r, y))
  | drop (may : asks.drop) (payload : event.PayloadId)
      (gone : packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
        scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets payload = ok none)
      (run : scalar.TransitionState.drop_spray_choice x payload = ok y)
  | copy (reply : image.PacketDescriptor) (value : U32) (asked : asks reply value)
      (made : ∃ w, scalar.TransitionState.insert_packet w reply (some now) = ok (.Ok (), x))
      (run : scalar.TransitionState.install_spray_choice x reply.id value = ok y)

/-- **A call that changes no flow.** The sprayer is the same, or the sprayer forgets the choice of a packet that is no longer stored, or the
    call has just stored a reply and gives it a choice that `asks` permits. -/
inductive Passes (now : U64) (asks : Asks) (x y : scalar.TransitionState) : Prop
  | same (eq : y.spray = x.spray)
  | drops (payload : event.PayloadId)
      (gone : packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
        scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets payload = ok none)
      (run : scalar.TransitionState.drop_spray_choice x payload = ok y)
  | copies (reply : image.PacketDescriptor) (value : U32) (asked : asks reply value)
      (made : ∃ w, scalar.TransitionState.insert_packet w reply (some now) = ok (.Ok (), x))
      (run : scalar.TransitionState.install_spray_choice x reply.id value = ok y)

theorem SprayMove.mono {now : U64} {asks asks' : Asks} {x y : scalar.TransitionState} (weaker : asks.Weaker asks') :
    SprayMove now asks x y → SprayMove now asks' x y
  | .still net eq => .still net eq
  | .inject packet r run => .inject packet r run
  | .note flow value r heard run => .note flow value r (weaker.note _ _ heard) run
  | .label flow event r heard run => .label flow event r (weaker.label _ _ heard) run
  | .drop may p gone run => .drop (weaker.drop may) p gone run
  | .copy reply value asked made run => .copy reply value (weaker.copy _ _ asked) made run

/-- The changes of the sprayer from `x` to `y`, one after the other. -/
inductive SprayMoves (now : U64) (asks : Asks) (x : scalar.TransitionState) : scalar.TransitionState → Prop
  | refl : SprayMoves now asks x x
  | step {z y} (before : SprayMoves now asks x z) (move : SprayMove now asks z y) : SprayMoves now asks x y

theorem SprayMoves.mono {now : U64} {asks asks' : Asks} {x y : scalar.TransitionState} (weaker : asks.Weaker asks')
    (h : SprayMoves now asks x y) : SprayMoves now asks' x y := by
  induction h with
  | refl => exact .refl
  | step _ move ih => exact .step ih (move.mono weaker)

theorem SprayMoves.still {now : U64} {asks : Asks} {x z y : scalar.TransitionState} (before : SprayMoves now asks x z) (net : y.image = z.image)
    (same : y.spray = z.spray) : SprayMoves now asks x y := .step before (.still net same)

theorem SprayMoves.trans {now : U64} {asks : Asks} {x z y : scalar.TransitionState} (one : SprayMoves now asks x z) (two : SprayMoves now asks z y) :
    SprayMoves now asks x y := by
  induction two with
  | refl => exact one
  | step _ move ih => exact .step ih move

/-- A state with this image and this sprayer comes from `x` by `SprayMoves`, whatever its other fields are. The extracted code takes some states
apart into their fields and puts them together again. -/
def Loose (now : U64) (asks : Asks) (x : scalar.TransitionState) (net : image.SimulationImage) (sprayer : Option scalar.SprayRuntime) : Prop :=
  ∀ y : scalar.TransitionState, y.image = net → y.spray = sprayer → SprayMoves now asks x y

theorem SprayMoves.loose {now : U64} {asks : Asks} {x z : scalar.TransitionState} (h : SprayMoves now asks x z) : Loose now asks x z.image z.spray :=
  fun _ net same => h.still net same

/-- Each value that the call `m` returns has the property `P`. -/
def Yields {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ a, m = ok a → P a

namespace Yields

variable {α β : Type} {P : β → Prop}

theorem bind {m : Result α} {f : α → Result β} (Q : α → Prop) (one : Yields m Q) (rest : ∀ a, Q a → Yields (f a) P) :
    Yields (Std.bind m f) P := by
  intro b run
  cases m with
  | ret a => exact rest a (one a rfl) b (by simpa using run)
  | vis e k => cases e; simp at run
  | div => simp at run

theorem skip {m : Result α} {f : α → Result β} (rest : ∀ a, Yields (f a) P) : Yields (Std.bind m f) P :=
  bind (fun _ => True) (fun _ _ => trivial) fun a _ => rest a

/-- As `bind`, and the rest of the call knows the result of `m`. -/
theorem bindEq {m : Result α} {f : α → Result β} (Q : α → Prop) (one : Yields m Q) (rest : ∀ a, m = ok a → Q a → Yields (f a) P) :
    Yields (Std.bind m f) P := bind (fun a => m = ok a ∧ Q a) (fun a run => ⟨run, one a run⟩) fun a h => rest a h.1 h.2

theorem skipEq {m : Result α} {f : α → Result β} (rest : ∀ a, m = ok a → Yields (f a) P) : Yields (Std.bind m f) P :=
  bindEq (fun _ => True) (fun _ _ => trivial) fun a run _ => rest a run

theorem branchEq {c : Prop} [Decidable c] {m n : Result β} (one : c → Yields m P) (two : ¬c → Yields n P) : Yields (ite c m n) P := by
  split
  · exact one ‹_›
  · exact two ‹_›

theorem mono {m : Result β} {Q : β → Prop} (one : Yields m Q) (weaker : ∀ b, Q b → P b) : Yields m P := fun b run => weaker b (one b run)

theorem ret {b : β} (h : P b) : Yields (ok b) P := by
  intro b' run
  have eq : b = b' := by simpa using run
  exact eq ▸ h

theorem fail {e : Error} : Yields (.fail e) P := by intro b run; simp at run

theorem branch {c : Prop} [Decidable c] {m n : Result β} (one : Yields m P) (two : Yields n P) : Yields (ite c m n) P := by
  split <;> assumption

end Yields

/-- A value that the rest of the call uses, by what is known of it. -/
theorem Yields.given {α β : Type} {P : β → Prop} {f : α → Result β} {v : α} (Q : α → Prop) (one : Q v) (rest : ∀ a, Q a → Yields (f a) P) :
    Yields (f v) P := rest v one

/-- `Yields.given` that keeps what the value is. -/
theorem Yields.givenEq {α β : Type} {P : β → Prop} {f : α → Result β} {v : α} (Q : α → Prop) (one : Q v)
    (rest : ∀ a, a = v → Q a → Yields (f a) P) : Yields (f v) P := rest v rfl one

/-! ## The walk along the body of a shipped function -/

namespace Walk

open Lean Meta Elab Command

abbrev State := scalar.TransitionState

/-- The components of a tuple. -/
partial def components (α a : Expr) : List (Expr × Expr) :=
  match α with
  | .app (.app (.const ``Prod us) A) B =>
    let (u, v) := match a with
      | .app (.app (.app (.app (.const ``Prod.mk _) _) _) u) v => (u, v)
      | _ => (mkApp3 (mkConst ``Prod.fst us) A B a, mkApp3 (mkConst ``Prod.snd us) A B a)
    components A u ++ components B v
  | _ => [(α, a)]

/-- What is claimed of a value `a` of the type `α`: each state comes from `x` by `SprayMoves`, and each `Work` has the event of the call. -/
partial def claim (x now asks α a : Expr) : MetaM (Option Expr) := do
  let α ← whnfR α
  if α.isConstOf ``scalar.TransitionState then return some (mkApp4 (mkConst ``SprayMoves) now asks x a)
  if α.isConstOf ``scalar.stage.Work then
    let t := mkApp (mkConst ``event.EventKey.time_ns) (mkApp (mkConst ``event.Event.key) (mkApp (mkConst ``scalar.stage.Work.parent) a))
    return some (← mkEq t now)
  if let .app (.app (.const ``Prod us) A) B := α then
    let (u, v) := match a with
      | .app (.app (.app (.app (.const ``Prod.mk _) _) _) u) v => (u, v)
      | _ => (mkApp3 (mkConst ``Prod.fst us) A B a, mkApp3 (mkConst ``Prod.snd us) A B a)
    match ← claim x now asks A u, ← claim x now asks B v with
    | some p, some q => return some (mkAnd p q)
    | some p, none | none, some p => return some p
    | none, none =>
      let all := components α a
      let some (_, net) := all.find? (·.1.isConstOf ``image.SimulationImage) | return none
      let some (_, sprayer) := all.find? fun c => c.1.isApp && c.1.appArg!.isConstOf ``scalar.SprayRuntime | return none
      return some (mkApp5 (mkConst ``Loose) now asks x net sprayer)
  if let .forallE n A B bi := α then
    if B.hasLooseBVars then return none
    return ← withLocalDecl n bi A fun z => do
      let some p ← claim x now asks B (mkApp a z).headBeta | return none
      return some (← mkForallFVars #[z] p)
  if (α.find? (·.isConstOf ``scalar.TransitionState)).isSome then throwError "no claim for the type {α}"
  return none

def claimed (x now asks α : Expr) : MetaM (Option Expr) :=
  withLocalDeclD `a α fun a => do
    let some p ← claim x now asks α a | return none
    return some (← mkLambdaFVars #[a] p)

/-- Does the call of `f` reach one of the functions `goals`? -/
partial def reaches (goals : List Name) (memo : IO.Ref (NameMap Bool)) (f : Name) : MetaM Bool := do
  if goals.contains f then return true
  if let some b := (← memo.get).find? f then return b
  memo.modify (·.insert f false)
  let env ← getEnv
  let some (.defnInfo d) := env.find? f | return false
  unless (`RustTime).isPrefixOf f do return false
  let mut b := false
  for g in d.value.getUsedConstants do if ← reaches goals memo g then b := true
  memo.modify (·.insert f b)
  return b

/-- Does the call of `f` reach an injection or a note? Then it needs the time of the event. -/
def timed (memo : IO.Ref (NameMap Bool)) : Name → MetaM Bool :=
  reaches [``scalar.TransitionState.spray_commit_injection, ``scalar.TransitionState.spray_record_marked_feedback] memo

structure Context where
  x : Expr
  now : Expr
  asks : Expr
  /-- Whether the walk keeps the result of each call that it passes. -/
  keep : Bool := false
  /-- The goals that the walk leaves to the caller. -/
  left : Option (IO.Ref (Array MVarId)) := none
  memo : IO.Ref (NameMap Bool)
  /-- As `memo`, for the drop of a choice. -/
  drops : IO.Ref (NameMap Bool)

/-- Split the claim `h`, whose value is now a tuple, into one hypothesis for each part. -/
partial def parts (g : MVarId) (type : Expr) (h : Expr) : MetaM MVarId := g.withContext do
  match type with
  | .app (.app (.const ``And _) p) q => do
    let g ← parts g p (mkApp3 (mkConst ``And.left) p q h)
    parts g q (mkApp3 (mkConst ``And.right) p q h)
  | _ => do
    let g ← g.assert `moved type h
    return (← g.intro1P).2

/-- Take a tuple apart. The result has the components of each product as variables. -/
partial def open_ (g : MVarId) (a : FVarId) (k : MVarId → Expr → MetaM MVarId) : MetaM MVarId := g.withContext do
  let α ← whnfR (← a.getType)
  if α.isAppOfArity ``Prod 2 then
    let #[s] ← g.cases a | throwError "a product with more than one case"
    let u := s.fields[0]!
    let v := s.fields[1]!
    let us := α.getAppFn.constLevels!
    open_ s.mvarId u.fvarId! fun g u => open_ g v.fvarId! fun g v => do
      k g (mkApp4 (mkConst ``Prod.mk us) α.appFn!.appArg! α.appArg! u v)
  else k g (mkFVar a)

/-- Read the parts of the tuples that are written out. -/
def tidy (e : Expr) : MetaM Expr := Core.transform e.headBeta (post := fun e => do
  let part (e : Expr) (u : Expr) := (mkAppN u e.getAppArgs[3:]).headBeta
  if e.getAppNumArgs ≥ 3 && (e.getAppArgs[2]!).isAppOfArity ``Prod.mk 4 then
    let p := e.getAppArgs[2]!
    if e.isAppOf ``Prod.fst then return .visit (part e p.appFn!.appArg!)
    if e.isAppOf ``Prod.snd then return .visit (part e p.appArg!)
  return .done e.headBeta)

/-- Is this a premise about replies or packets, and no claim about a state? -/
partial def owed (type : Expr) : MetaM Bool := do
  match type.headBeta with
  | .forallE _ _ b _ => owed b
  | .app (.app (.const ``And _) p) q => return (← owed p) || (← owed q)
  | t => return !(t.isAppOf ``SprayMoves || t.isAppOf ``Loose || t.isMVar ||
      (t.isAppOfArity ``Eq 3 && !(t.getArg! 0).isAppOf ``Result))

/-- Such a premise is one of the walk's own, it cannot be asked for, or it is left to the caller. -/
def settle (c : Context) (g : MVarId) : MetaM Unit := g.withContext do
  if ← g.assumptionCore then return
  let (_, h) ← g.intros
  if ← h.contradictionCore {} then return
  let some left := c.left | throwError "no reason for {g}"
  left.modify (·.push h)

/-- Is the state `v` one that is known, or one that differs from it in fields that the sprayer does not read? -/
partial def leaf (c : Context) (g : MVarId) : MetaM Unit := g.withContext do
  if ← owed (← instantiateMVars (← g.getType)) then return ← settle c g
  let type ← tidy (← instantiateMVars (← g.getType))
  let g ← g.replaceTargetDefEq type
  g.withContext do
  match type with
  | .forallE .. => leaf c (← g.intro1P).2
  | .app (.app (.const ``And _) _) _ =>
    let [a, b] ← g.constructor | throwError "an And"
    leaf c a; leaf c b
  | _ =>
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if d.isImplementationDetail then continue
      let t := d.type
      if t.isForall then
        unless t.getForallBody.isAppOf ``SprayMoves do continue
        let (ms, _, t) ← forallMetaTelescope t
        if type.isAppOf ``SprayMoves && !type.appArg!.isFVar then
          if ← withReducible (isDefEq t type) then g.assign (mkAppN d.toExpr ms); return
      else if t.isAppOf ``SprayMoves && type.isAppOf ``SprayMoves then
        if t.appArg! == type.appArg! then g.assign d.toExpr; return
      else if t.isAppOf ``Loose && type.isAppOf ``Loose then
        if ← withReducible (isDefEq t type) then g.assign d.toExpr; return
      else if t.isAppOf ``Eq && type.isAppOf ``Eq then
        if ← isDefEq t type then g.assign d.toExpr; return
    if type.isAppOf ``SprayMoves then
      let v ← whnfR type.appArg!
      if v.isAppOf ``scalar.TransitionState.mk then
        let some ix := getStructureFields (← getEnv) ``scalar.TransitionState |>.findIdx? (· == `image) | throwError "no field"
        let im := v.getArg! ix
        let some js := getStructureFields (← getEnv) ``scalar.TransitionState |>.findIdx? (· == `spray) | throwError "no field"
        for d in (← getLCtx) do
          if d.type.isAppOfArity ``Loose 5 && d.type.getArg! 3 == im && d.type.appArg! == v.getArg! js then
            g.assign (mkAppN d.toExpr #[type.appArg!, ← mkEqRefl im, ← mkEqRefl d.type.appArg!])
            return
        let z ← if im.isAppOfArity ``scalar.TransitionState.image 1 then pure im.appArg! else throwError "the image is not that of a state: {im}"
        let before ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``SprayMoves) c.now c.asks c.x z)
        let same (field : Name) : MetaM Expr := do mkEqRefl (mkApp (mkConst field) z)
        g.assign (mkAppN (mkConst ``SprayMoves.still) #[c.now, c.asks, c.x, z, type.appArg!, before, ← same ``scalar.TransitionState.image, ← same ``scalar.TransitionState.spray])
        leaf c before.mvarId!
        return
    if type.isAppOfArity ``Loose 5 then
      let im := type.getArg! 3
      if im.isAppOfArity ``scalar.TransitionState.image 1 then
        let one ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``SprayMoves) c.now c.asks c.x im.appArg!)
        g.assign (mkAppN (mkConst ``SprayMoves.loose) #[c.now, c.asks, c.x, im.appArg!, one])
        leaf c one.mvarId!
        return
    throwError "no reason for {g}"

def lemmaName (f : Name) : Name := `DispatchProof.OnSpec.Moved ++ f.replacePrefix `RustTime .anonymous

mutual

partial def walk (c : Context) (g : MVarId) : MetaM Unit := g.withContext do
  let type := (← instantiateMVars (← g.getType)).consumeMData
  let #[β, e, P] := type.getAppArgs | throwError "not a goal of the walk: {type}"
  let e := e.consumeMData.headBeta
  let goal (e : Expr) := mkApp3 (mkConst ``Yields) β e P
  let next (e : Expr) : MetaM Unit := do walk c (← g.replaceTargetDefEq (goal e))
  if let .letE n t v b _ := e then
    match ← claimed c.x c.now c.asks t with
    | none =>
      if c.keep then return ← next (b.instantiate1 v)
      let r ← mkFreshExprSyntheticOpaqueMVar (.forallE n t (goal b) .default)
      g.assign (mkApp r v)
      walk c (← r.mvarId!.intro1P).2
    | some Q =>
      let one ← mkFreshExprSyntheticOpaqueMVar (mkApp Q v).headBeta
      let rest ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD n t fun a => do
        mkForallFVars #[a] (← (do
          let e ← mkArrow (mkApp Q a).headBeta (goal (b.instantiate1 a))
          if c.keep then mkArrow (← mkEq a v) e else return e)))
      g.assign (mkAppN (mkConst (if c.keep then ``Yields.givenEq else ``Yields.given)) #[t, β, P, .lam n t b .default, v, Q, one, rest])
      leaf c one.mvarId!
      enter c rest.mvarId! c.keep
    return
  let f := e.getAppFn
  let args := e.getAppArgs
  let .const lem_ _ := f | throwError "the head of the call is{indentExpr e}"
  match lem_ with
  | ``Std.bind =>
    let #[α, _, m, k] := args | throwError "bind"
    match ← claimed c.x c.now c.asks α with
    | none =>
      let rest ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `a α fun a => do mkForallFVars #[a] (← known? m a (goal (mkApp k a).headBeta)))
      g.assign (mkAppN (mkConst (if c.keep then ``Yields.skipEq else ``Yields.skip)) #[α, β, P, m, k, rest])
      let (a, r) ← rest.mvarId!.intro1P
      let r ← if c.keep then pure (← r.intro1P).2 else pure r
      if k.isAppOf ``uncurry then walk c (← open_ r a fun g _ => pure g) else walk c r
    | some Q =>
      let one ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Yields) α m Q)
      let rest ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `a α fun a => do
        mkForallFVars #[a] (← known? m a (← mkArrow (mkApp Q a).headBeta (goal (mkApp k a).headBeta))))
      g.assign (mkAppN (mkConst (if c.keep then ``Yields.bindEq else ``Yields.bind)) #[α, β, P, m, k, Q, one, rest])
      walk c one.mvarId!
      enter c rest.mvarId! c.keep
  | ``uncurry =>
    if args.size < 5 then throwError "uncurry"
    let p := args[4]!
    if p.isAppOfArity ``Prod.mk 4 then next (mkAppN args[3]! (#[p.appFn!.appArg!, p.appArg!] ++ args[5:])).headBeta
    else if p.isFVar then walk c (← open_ g p.fvarId! fun g _ => pure g)
    else general g p
  | ``Result.ok =>
    let one ← mkFreshExprSyntheticOpaqueMVar (mkApp P args[1]!).headBeta
    g.assign (mkAppN (mkConst ``Yields.ret) #[β, P, args[1]!, one])
    leaf c one.mvarId!
  | ``Result.fail => g.assign (mkAppN (mkConst ``Yields.fail) #[β, P, args[1]!])
  | ``ite =>
    let given (p : Expr) (e : Expr) := if c.keep then mkArrow p (goal e) else pure (goal e)
    let one ← mkFreshExprSyntheticOpaqueMVar (← given args[1]! args[3]!)
    let two ← mkFreshExprSyntheticOpaqueMVar (← given (mkNot args[1]!) args[4]!)
    g.assign (mkAppN (mkConst (if c.keep then ``Yields.branchEq else ``Yields.branch)) #[β, P, args[1]!, args[2]!, args[3]!, args[4]!, one, two])
    for b in [one.mvarId!, two.mvarId!] do
      let b ← if c.keep then pure (← b.intro1P).2 else pure b
      walk c b
  | _ =>
    if let some info ← getMatcherInfo? lem_ then
      if let .reduced e' ← Meta.reduceMatcher? e then return ← next e'
      for i in [0:info.numDiscrs] do
        let d := args[info.getFirstDiscrPos + i]!
        if d.isFVar then
          for s in ← g.cases d.fvarId! do walk c s.mvarId
          return
        else if (← isConstructorApp? (← whnfR d)).isSome then continue
        else return ← general g d
      for g in ← Split.splitMatch g e do walk c g
      return
    if let some info ← getProjectionFnInfo? lem_ then
      let s ← whnfR args[info.numParams]!
      let some ctor ← isConstructorApp? s | throwError "a call of an unknown instance {e}"
      return ← next (mkAppN (s.getArg! (ctor.numParams + info.i)) args[info.numParams + 1:]).headBeta
    let lem ← known c lem_ args
    let gs ← g.apply lem
    for g in gs do leaf c g
where
  known? (m a e : Expr) : MetaM Expr := do
    if c.keep then mkArrow (← mkEq m (← mkAppM ``Result.ok #[a])) e else return e
  general (g : MVarId) (d : Expr) : MetaM Unit := do
    let (xs, g) ← g.generalize #[{ expr := d, hName? := if c.keep then some `is else none }]
    let _ := xs
    walk c g

/-- Introduce a value and its claim, and take both apart. -/
partial def enter (c : Context) (g : MVarId) (run : Bool := false) : MetaM Unit := do
  let (a, g) ← g.intro1P
  let g ← if run then pure (← g.intro1P).2 else pure g
  let g ← open_ g a fun g a => g.withContext do
    let (h, g) ← g.intro1P
    g.withContext do
      let some type ← claim c.x c.now c.asks (← inferType a) a | throwError "no claim"
      let g ← parts g type (mkFVar h)
      g.tryClear h
  walk c g

/-- The statement of the shipped function `f` at the static arguments of `args`, proved now if it is not known yet. -/
partial def known (c : Context) (f : Name) (args : Array Expr) : MetaM Expr := withLCtx {} {} do
  let lem_ := lemmaName f
  if (← getEnv).contains lem_ then return mkConst lem_
  let .defnInfo d ← getConstInfo f | throwError "no body: {f}"
  if d.value.getUsedConstants.contains ``Lean.Order.fix then throwError "a loop: {f}"
  let some body := (some d.value) | throwError "?"
  let mut time ← timed c.memo f
  for a in args do
    unless a.hasFVar do for g in a.getUsedConstants do if ← timed c.memo g then time := true
  let mut drops ← reaches [``scalar.TransitionState.drop_spray_choice] c.drops f
  for a in args do
    unless a.hasFVar do for g in a.getUsedConstants do if ← reaches [``scalar.TransitionState.drop_spray_choice] c.drops g then drops := true
  -- the types of the stores that a generic function is given
  let served := (← args.toList.filterMapM fun a => do if a.hasFVar then return none else return some (← inferType a)).filter isStatic
  let statement ← do
    -- the static arguments: the types and their instances
    let rec bind (i : Nat) (t : Expr) (all vars : Array Expr) (poly : Bool) (k : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
      match t with
      | .forallE n A B bi =>
        let fixed := (A.isSort && (args[i]?.any fun a => served.any fun t => (t.find? (· == a)).isSome)) || (poly && isStatic A)
        if fixed then
          let some a := args[i]? | throwError "a static argument is missing: {f}"
          if a.hasFVar then throwError "a static argument of {f} is not closed: {a}"
          bind (i + 1) (B.instantiate1 a) (all.push a) vars true k
        else withLocalDecl n bi A fun v => bind (i + 1) (B.instantiate1 v) (all.push v) (vars.push v) poly k
      | _ => k all vars
    withLocalDeclD `x (mkConst ``scalar.TransitionState) fun x => withLocalDeclD `now (mkConst ``U64) fun now =>
        withLocalDeclD `asks (mkConst ``Asks) fun asks => do
      bind 0 (d.type.instantiateLevelParams d.levelParams (d.levelParams.map fun _ => Level.zero)) #[] #[] false fun all vars => do
        let call := mkAppN (mkConst f (d.levelParams.map fun _ => Level.zero)) all
        let ret ← whnfR (← inferType call)
        let some Q ← claimed x now asks ret.appArg! | throwError "nothing is claimed of {f}: {ret}"
        let mut pre := if drops then #[mkApp (mkConst ``Asks.drop) asks] else #[]
        for v in vars do
          let t ← whnfR (← inferType v)
          let n ← v.fvarId!.getUserName
          if t.isConstOf ``event.Event && time && (`parent).isPrefixOf n then
            pre := pre.push (← mkEq (mkApp (mkConst ``event.EventKey.time_ns) (mkApp (mkConst ``event.Event.key) v)) now)
          else if t.isAppOf ``UScalar && time && (n == `now_ns || n == `now) then pre := pre.push (← mkEq v now)
          else if let some p ← claim x now asks t v then pre := pre.push p
        let concl := mkApp3 (mkConst ``Yields) ret.appArg! call Q
        mkForallFVars (#[x, now, asks] ++ vars) (← pre.foldrM (fun p t => mkArrow p t) concl)
  let g ← mkFreshExprSyntheticOpaqueMVar statement
  let (_, m) ← g.mvarId!.intros
  let time0 ← IO.monoMsNow
  try
    m.withContext do
      let locals := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
      let x := locals[0]!.toExpr
      let now := locals[1]!.toExpr
      let asks := locals[2]!.toExpr
      let #[β, e, P] := (← instantiateMVars (← m.getType)).getAppArgs | throwError "?"
      let e' := (body.instantiateLevelParams d.levelParams (d.levelParams.map fun _ => Level.zero)).beta e.getAppArgs
      walk { x, now, asks, memo := c.memo, drops := c.drops } (← m.replaceTargetDefEq (mkApp3 (mkConst ``Yields) β e' P))
  catch err => throwError "{f}:\n{err.toMessageData}"
  let value ← instantiateMVars g
  if value.hasMVar then throwError "{f}: a goal is left"
  let decl : TheoremVal := { toConstantVal := ⟨lem_, [], statement⟩, value := value }
  addDecl (.thmDecl decl)
  trace[Meta.debug] "{f}: {(← IO.monoMsNow) - time0} ms"
  return mkConst lem_
where
  isStatic (A : Expr) : Bool :=
    match A.getAppFn with
    | .const n _ => A.getAppNumArgs > 0 && [``scalar.record.Sink, ``scalar.pfc.reception.Sink, ``scalar.pfc.reception.SwitchStore, ``scalar.stage.Batch,
        ``scalar.tcp.SegmentSink].contains n
    | _ => false

end

/-- `prove_moves f` proves that the shipped function `f` changes the sprayer only by `SprayMoves`. -/
elab "prove_moves " f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo f
  let memo ← IO.mkRef {}
  let _ ← known { x := default, now := default, asks := default, memo, drops := ← IO.mkRef {} } f #[]

/-- `walk x now asks` proves a goal `Yields` whose claim is `SprayMoves now asks x`, for a body that is written out. It leaves the premises
    about replies and packets, and keeps the result of each call for them. -/
elab "walk" x:term:max now:term:max asks:term:max : tactic => Tactic.withMainContext do
  let e (t : Term) := Tactic.elabTerm t none
  let left ← IO.mkRef #[]
  walk { x := ← e x, now := ← e now, asks := ← e asks, keep := true, left := some left, memo := ← IO.mkRef {}, drops := ← IO.mkRef {} } (← Tactic.getMainGoal)
  Tactic.replaceMainGoal (← left.get).toList

end Walk

end DispatchProof.OnSpec
