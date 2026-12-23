import Proof.Dispatch.CreditChoice
import Proof.Dispatch.Evaluate

/-! # Evaluation of a call on a concrete state

`runs` proves `f x = ok ?y` for literals `x`. It runs the first call of a sequence alone and gives its value to
the rest, so each step works on one small program. `simp` computes the library calls and the values. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof DispatchProof.Small

theorem length_lit (n : ℕ) (small : Nat.ble n 4294967295 = true) : UScalar.tryMk .Usize n = ok (UScalar.ofNat n (fits32 small)) := by
  have := UScalar.bound_suffices .Usize n (fits32 small)
  have : n < 2 ^ System.Platform.numBits := this
  simp [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, this, Result.ofOption]

theorem within (n : ℕ) (small : Nat.ble n 4294967295 = true) : (n ≤ Std.Usize.max) = True := by
  have := fits32 small
  have := UScalar.bound_suffices .Usize n this
  simp only [Std.Usize.max, Std.Usize.numBits]
  exact eq_true (by simp only [Std.UScalarTy.Usize_numBits_eq] at this ⊢; omega)

theorem run_bind {α β : Type} {p : Result α} {k : α → Result β} {a b} (h : p = ok a) (h' : k a = ok b) : (do let x ← p; k x) = ok b := by
  subst h; simpa using h'

/-! Values of the library on literals. -/

theorem bit (b : Bool) : UScalar.cast_fromBool .U64 b = if b then 1#u64 else 0#u64 := by cases b <;> (apply UScalar.eq_of_val_eq; rfl)

theorem drop (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb) : core.num.U64.saturating_sub (UScalar.ofNat a ha) (UScalar.ofNat b hb) = UScalar.ofNat (a - b) (by omega) := by
  have : a - b < 18446744073709551616 := by have : UScalar.cMax .U64 = 18446744073709551615 := rfl; omega
  apply UScalar.eq_of_val_eq; exact (congrArg (· % 2 ^ 64) (Nat.zero_max _)).trans (Nat.mod_eq_of_lt this)

theorem rise (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb) : core.num.U64.saturating_add (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    UScalar.ofNat (min 18446744073709551615 (a + b)) (Nat.min_le_left _ _) := by
  have : min 18446744073709551615 (a + b) < 18446744073709551616 := by omega
  apply UScalar.eq_of_val_eq
  change min (UScalar.max .U64) (a + b) % 2 ^ 64 = _
  rw [show UScalar.max .U64 = 18446744073709551615 by scalar_tac]; exact Nat.mod_eq_of_lt this

open Lean Meta Elab Tactic

/-- A value that `simp` computes, with the proof. -/
abbrev Compute := Expr → MetaM (Expr × Expr)

private def isValue (e : Expr) : MetaM Bool := return (← isConstructorApp? e).isSome

/-- The value of the program `m`, and the proof of `m = ok value`. -/
partial def valueOf (compute : Compute) (m : Expr) : MetaM (Expr × Expr) := do
  let m ← whnfR m
  let args := m.getAppArgs
  let then' := fun (m' h : Expr) => do
    let (v, h') ← valueOf compute m'
    return (v, ← mkEqTrans h h')
  match m.getAppFn.constName? with
  | some ``Result.ok =>
    let (v, h) ← compute args.back!
    return (v, ← mkCongrArg m.appFn! h)
  | some ``Result.fail | some ``Result.div => throwError "the program does not return: {m}"
  | some ``Bind.bind | some ``Std.bind =>
    let n := args.size
    let (p, k) := (args[n-2]!, args[n-1]!)
    let (a, h) ← valueOf compute p
    let (b, h') ← valueOf compute (k.beta #[a])
    return (b, mkAppN (mkConst ``run_bind) #[args[n-4]!, args[n-3]!, p, k, a, b, h, h'])
  | some ``Std.uncurry =>
    let (x, h) ← compute args[4]!
    let x ← whnfR x
    unless ← isValue x do throwError "no pair: {x}"
    let whole := args[3]!.beta #[x.getAppArgs[2]!, x.getAppArgs[3]!]
    then' (whole.beta args[5:].toArray) (← args[5:].foldlM (init := ← mkCongrArg (mkAppN m.getAppFn args[:4]) h) fun h e => mkCongrFun h e)
  | some ``ite =>
    let (c, h) ← compute args[1]!
    if c.isTrue then then' args[3]! (mkAppN (mkConst ``ite_cond_eq_true m.getAppFn.constLevels!) (args.push h))
    else if c.isFalse then then' args[4]! (mkAppN (mkConst ``ite_cond_eq_false m.getAppFn.constLevels!) (args.push h))
    else throwError "undecided: {c}"
  | some f =>
    if let some app ← matchMatcherApp? m then
      -- The first discriminant that is not a constructor.
      for d in app.discrs, i in [0:app.discrs.size] do
        unless ← isValue (← whnfR d) do
          let (d', h) ← compute d
          let motive ← withLocalDeclD `x (← inferType d) fun x => do mkLambdaFVars #[x] { app with discrs := app.discrs.set! i x }.toExpr
          return ← then' (motive.beta #[d']) (← mkCongrArg motive h)
      let .reduced m' ← Meta.reduceMatcher? { app with discrs := ← app.discrs.mapM whnfR }.toExpr | throwError "no match: {m}"
      return ← valueOf compute m'
    let env ← getEnv
    if (env.getModuleIdxFor? f).any fun i => (`Proof.Time.Funs).isSuffixOf env.header.moduleNames[i.toNat]! then
      if let some equation ← getUnfoldEqnFor? f (nonRec := true) then
        let h := mkAppN (mkConst equation m.getAppFn.constLevels!) args
        let some (_, _, m') := (← inferType h).eq? | throwError "no equation"
        return ← then' m' h
    let (m', h) ← compute m
    if m' != m then return ← then' m' h
    let some m' ← withDefault <| unfoldDefinition? m | throwError "no step: {m}"
    then' (← whnfR m') (← mkEqRefl m)
  | none => throwError "no program: {m}"

/-- The definitions of a case that an expression uses. -/
private def constants (e : Expr) : MetaM (Array Name) := do
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || !(`LocalCase).isPrefixOf n then continue
    let some (.defnInfo d) := (← getEnv).find? n | continue
    seen := seen.insert n
    todo := d.value.getUsedConstants.toList ++ todo
  return seen.toArray

/-- Proves that a call returns, on literals and with the given facts. -/
elab "runs" "[" known:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let some (_, m, v) := (← instantiateMVars (← getMainTarget)).eq? | throwError "no equation"
  let lists := (← getEnv).constants.fold (init := #[]) fun l n c =>
    if ((`RustTime.alloc.collections.vec_deque).isPrefixOf n || (`RustTime.alloc.collections.btree.map).isPrefixOf n) && !n.isInternal && c.isDefinition then l.push n else l
  let names := (← constants m) ++ lists ++ #[``Std.Array.to_slice_mut, ``Std.Array.to_slice, ``Std.Array.empty, ``Std.Array.from_slice, ``length_lit, ``within, ``bit, ``drop, ``rise, ``core.cmp.impls.OrdU64.min, ``core.cmp.impls.OrdU64.max, ``core.cmp.impls.OrdU64.clamp, ``UScalar.clamp,
    ``DispatchProof.SwitchArm.copied, ``core.cmp.PartialOrd.le.trait_default, ``core.cmp.PartialOrd.lt.trait_default, ``core.cmp.PartialOrd.le.default,
    ``core.cmp.PartialOrd.lt.default, ``core.cmp.PartialOrd.le_body, ``core.cmp.PartialOrd.lt_body, ``core.cmp.impls.OrdU16.cmp, ``alloc.vec.Vec.resize,
    ``alloc.vec.Vec.length, ``alloc.vec.Vec.with_capacity, ``List.resize, ``core.option.OptionShared0T.copied, ``event.PayloadId.Insts.CoreMarkerCopy]
  let facts ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let facts := (facts ++ known.getElems).push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent `global_simps):term))
  let some simp ← liftMacroM (expandMacro? (← `(tactic| ev [$facts,*]))) | throwError "no simp"
  let { ctx, simprocs, .. } ← mkSimpContext simp (eraseLocal := false)
  let compute : Compute := fun e => do
    let (r, _) ← Meta.simp (← instantiateMVars e) ctx simprocs
    return (r.expr, ← r.getProof)
  let (a, h) ← valueOf compute m
  unless ← isDefEq v (← mkAppM ``Result.ok #[a]) do throwError "another value: {a}"
  closeMainGoal `runs h

end LocalCase
