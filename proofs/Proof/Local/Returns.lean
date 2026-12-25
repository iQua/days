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

theorem climb (a b : ℕ) (ha hb) (small : Nat.ble (a + b) 4294967295 = true) :
    core.num.Usize.saturating_add (UScalar.ofNat a ha) (UScalar.ofNat b hb) = UScalar.ofNat (a + b) (fits32 small) := by
  have low : a + b < 2 ^ System.Platform.numBits := UScalar.bound_suffices .Usize (a + b) (fits32 small)
  have most : UScalar.max .Usize = 2 ^ System.Platform.numBits - 1 := by simp [UScalar.max]
  apply UScalar.eq_of_val_eq
  change min (UScalar.max .Usize) ((UScalar.ofNat a ha : Usize).val + (UScalar.ofNat b hb : Usize).val) % 2 ^ System.Platform.numBits = (UScalar.ofNat (a + b) (fits32 small) : Usize).val
  have : ∀ (n) (h : n ≤ UScalar.cMax .Usize), (UScalar.ofNat n h : Usize).val = n := fun n h => by simp
  rw [this, this, this, most, Nat.min_eq_right (by omega), Nat.mod_eq_of_lt low]

theorem wrapped (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb) : core.num.U64.wrapping_add (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    UScalar.ofNat ((a + b) % 18446744073709551616) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) := by
  apply UScalar.eq_of_val_eq
  simp [show U64.size = 18446744073709551616 by scalar_tac]

theorem shift (a : ℕ) (ha : a ≤ UScalar.cMax .U64) (s : I32) (pos : 0 ≤ s.val) (small : s.val.toNat < 64) :
    UScalar.ofNat a ha >>> s = ok (UScalar.ofNat (a / 2 ^ s.val.toNat) (le_trans (Nat.div_le_self _ _) ha)) := by
  change (if s.val ≥ 0 then if s.val.toNat < 64 then ok (⟨(UScalar.ofNat a ha).bv >>> s.val.toNat⟩ : U64) else fail .integerOverflow else fail .integerOverflow) = _
  rw [ite_eq_left pos, ite_eq_left small]
  refine congrArg ok (UScalar.eq_of_val_eq ((BitVec.toNat_ushiftRight _ _).trans ((Nat.shiftRight_eq_div_pow _ _).trans ?_)))
  change (UScalar.ofNat a ha).val / _ = (UScalar.ofNat (a / _) _).val
  simp

theorem lower {t : UScalarTy} (a : ℕ) (ha : a ≤ UScalar.cMax .U64) (s : UScalar t) (small : s.val < 64) :
    (UScalar.ofNat a ha : U64) >>> s = ok (UScalar.ofNat (a / 2 ^ s.val) (le_trans (Nat.div_le_self _ _) ha)) := by
  change (if s.val < 64 then ok (⟨(UScalar.ofNat a ha).bv >>> s.val⟩ : U64) else fail .integerOverflow) = _
  rw [ite_eq_left small]
  refine congrArg ok (UScalar.eq_of_val_eq ((BitVec.toNat_ushiftRight _ _).trans ((Nat.shiftRight_eq_div_pow _ _).trans ?_)))
  change (UScalar.ofNat a ha).val / _ = (UScalar.ofNat (a / _) _).val
  simp

theorem raise {t : UScalarTy} (a : ℕ) (ha : a ≤ UScalar.cMax .U64) (s : UScalar t) (small : s.val < 64) :
    UScalar.ofNat a ha <<< s = ok (UScalar.ofNat (a * 2 ^ s.val % 18446744073709551616) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))) := by
  change (if s.val < 64 then ok (⟨(UScalar.ofNat a ha).bv <<< s.val⟩ : U64) else fail .integerOverflow) = _
  rw [ite_eq_left small]
  refine congrArg ok (UScalar.eq_of_val_eq ((BitVec.toNat_shiftLeft).trans ?_))
  change ((UScalar.ofNat a ha).val <<< _) % 2 ^ 64 = (UScalar.ofNat (a * _ % _) _).val
  simp [Nat.shiftLeft_eq]

theorem lessen (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb : b ≤ UScalar.cMax .U64) : core.num.U64.wrapping_sub (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    (UScalar.ofNat ((a + (18446744073709551616 - b)) % 18446744073709551616) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) : U64) := by
  apply UScalar.eq_of_val_eq
  simp [show U64.size = 18446744073709551616 by scalar_tac]
theorem leading_one : core.num.U64.leading_zeros 1#u64 = 63#u32 := by rfl
theorem times (a b : ℕ) (ha : a ≤ UScalar.cMax .U128) (hb : b ≤ UScalar.cMax .U128) (small : Nat.ble (a * b) 340282366920938463463374607431768211455 = true) :
    U128.checked_mul (UScalar.ofNat a ha) (UScalar.ofNat b hb) = some (UScalar.ofNat (a * b) (Nat.le_of_ble_eq_true small) : U128) := by
  have run := U128.checked_mul_bv_spec (UScalar.ofNat a ha) (UScalar.ofNat b hb)
  have := Nat.le_of_ble_eq_true small
  split at run
  · rename_i z h
    rw [h]; refine congrArg some (UScalar.eq_of_val_eq ?_)
    simpa using run.2.1
  · simp at run; scalar_tac

theorem masked (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb : b ≤ UScalar.cMax .U64) :
    (UScalar.ofNat a ha : U64) &&& (UScalar.ofNat b hb : U64) = (UScalar.ofNat (a &&& b) (Nat.le_trans Nat.and_le_left ha) : U64) := by
  apply UScalar.eq_of_val_eq; simp
theorem joined (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb : b ≤ UScalar.cMax .U64) : (UScalar.ofNat a ha : U64) ||| (UScalar.ofNat b hb : U64) =
    (UScalar.ofNat (a ||| b) (Nat.le_of_lt_succ (Nat.or_lt_two_pow (n := 64) (y := b) (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb))) : U64) := by
  apply UScalar.eq_of_val_eq; simp
theorem word (n : ℕ) (small : Nat.ble n 18446744073709551615 = true) : (UScalar.mk (BitVec.ofNat 64 n) : U64) = (UScalar.ofNat n (Nat.le_of_ble_eq_true small) : U64) := by
  apply UScalar.eq_of_val_eq
  have : n < 2 ^ 64 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true small)
  rw [show (UScalar.mk (BitVec.ofNat 64 n) : U64).val = (BitVec.ofNat 64 n).toNat from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  simp

theorem place (n : ℕ) (small : Nat.ble n 4294967295 = true) : (UScalar.mk (BitVec.ofNat System.Platform.numBits n) : Usize) = (UScalar.ofNat n (fits32 small) : Usize) := by
  apply UScalar.eq_of_val_eq
  have : n < 2 ^ System.Platform.numBits := UScalar.bound_suffices .Usize n (fits32 small)
  rw [show (UScalar.mk (BitVec.ofNat System.Platform.numBits n) : Usize).val = (BitVec.ofNat System.Platform.numBits n).toNat from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  simp

open Lean Meta Elab Tactic

/-- A value that `simp` computes, with the proof. -/
abbrev Compute := Expr → MetaM (Expr × Expr)

private def isValue (e : Expr) : MetaM Bool := return (← isConstructorApp? e).isSome

/-- The value of the program `m`, and the proof of `m = ok value`. It is a loop over the sequence of calls, and each
    `step` turns the proof for the rest into the proof for the whole. `compute` has an equation for each function in `known`. -/
partial def valueOf (compute : Compute) (m : Expr) (known : List Name := []) : MetaM (Expr × Expr) := do
  let mut m := m
  let mut steps : Array (Expr → Expr → MetaM Expr) := #[]
  repeat
    let written := m
    m ← whnfR m
    let args := m.getAppArgs
    let mut next : Option (Expr × Expr) := none
    match m.getAppFn.constName? with
    | some ``Result.ok =>
      let (v, h) ← compute args.back!
      let mut proof ← mkCongrArg m.appFn! h
      for step in steps.reverse do proof ← step v proof
      return (v, proof)
    | some ``Result.fail | some ``Result.div => throwError "the program does not return: {m}"
    | some ``Bind.bind | some ``Std.bind =>
      let n := args.size
      let (p, k) := (args[n-2]!, args[n-1]!)
      let (a, h) ← valueOf compute p known
      steps := steps.push fun b h' => return mkAppN (mkConst ``run_bind) #[args[n-4]!, args[n-3]!, p, k, a, b, h, h']
      m := k.beta #[a]
      continue
    | some ``Std.uncurry =>
      let (x, h) ← compute args[4]!
      let x ← whnfR x
      unless ← isValue x do throwError "no pair: {x}"
      let whole := args[3]!.beta #[x.getAppArgs[2]!, x.getAppArgs[3]!]
      next := some (whole.beta args[5:].toArray, ← args[5:].foldlM (init := ← mkCongrArg (mkAppN m.getAppFn args[:4]) h) fun h e => mkCongrFun h e)
    | some ``ite =>
      let (c, h) ← compute args[1]!
      if c.isTrue then next := some (args[3]!, mkAppN (mkConst ``ite_cond_eq_true m.getAppFn.constLevels!) (args.push h))
      else if c.isFalse then next := some (args[4]!, mkAppN (mkConst ``ite_cond_eq_false m.getAppFn.constLevels!) (args.push h))
      else throwError "undecided: {c}"
    | some f =>
      if let some app ← matchMatcherApp? m then
        -- The first discriminant that is not a constructor.
        for d in app.discrs, i in [0:app.discrs.size] do
          unless ← isValue (← whnfR d) do
            let (d', h) ← compute d
            let motive ← withLocalDeclD `x (← inferType d) fun x => do mkLambdaFVars #[x] { app with discrs := app.discrs.set! i x }.toExpr
            next := some (motive.beta #[d'], ← mkCongrArg motive h)
            break
        if next.isNone then
          let .reduced m' ← Meta.reduceMatcher? { app with discrs := ← app.discrs.mapM whnfR }.toExpr | throwError "no match: {m}"
          m := m'
          continue
      else
        let env ← getEnv
        if !known.contains f && (env.getModuleIdxFor? f).any fun i => (`Proof.Time.Funs).isSuffixOf env.header.moduleNames[i.toNat]! then
          if let some equation ← getUnfoldEqnFor? f (nonRec := true) then
            let h := mkAppN (mkConst equation m.getAppFn.constLevels!) args
            let some (_, _, m') := (← inferType h).eq? | throwError "no equation"
            next := some (m', h)
        if next.isNone then
          let (m', h) ← compute m
          if m' != m then next := some (m', h)
          else
            let some m' ← withDefault <| unfoldDefinition? m | throwError "no step: {m}"
            next := some (← whnfR m', ← mkEqRefl m)
    | none =>
      let (m', h) ← compute written
      if m' == written then throwError "no program: {m}"
      next := some (m', h)
    let some (m', h) := next | throwError "no step: {m}"
    steps := steps.push fun _ h' => mkEqTrans h h'
    m := m'
  throwError "no value"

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
    if ((`RustTime.alloc.collections.vec_deque).isPrefixOf n || (`RustTime.alloc.collections.btree.map).isPrefixOf n ||
      (`RustTime.alloc.collections.btree.set).isPrefixOf n) && !n.isInternal && c.isDefinition then l.push n else l
  let names := (← constants m) ++ lists ++ #[``Std.Array.to_slice_mut, ``Std.Array.to_slice, ``Std.Array.empty, ``Std.Array.from_slice, ``length_lit, ``within, ``bit, ``drop, ``rise, ``climb, ``shift, ``lessen, ``leading_one, ``times, ``lower, ``raise, ``wrapped, ``masked, ``joined, ``word, ``place, ``core.cmp.impls.OrdU64.min, ``core.cmp.impls.OrdU64.max, ``core.cmp.impls.OrdU64.clamp, ``UScalar.clamp,
    ``DispatchProof.SwitchArm.copied, ``core.cmp.PartialOrd.le.trait_default, ``core.cmp.PartialOrd.lt.trait_default, ``core.cmp.PartialOrd.le.default,
    ``core.cmp.PartialOrd.lt.default, ``core.cmp.PartialOrd.le_body, ``core.cmp.PartialOrd.lt_body, ``core.cmp.impls.OrdU16.cmp, ``alloc.vec.Vec.resize,
    ``alloc.vec.Vec.length, ``alloc.vec.Vec.with_capacity, ``List.resize, ``core.option.OptionShared0T.copied, ``event.PayloadId.Insts.CoreMarkerCopy]
  let facts ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let facts := (facts ++ known.getElems).push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent `global_simps):term))
  let some simp ← liftMacroM (expandMacro? (← `(tactic| ev [$facts,*]))) | throwError "no simp"
  let { ctx, simprocs, .. } ← mkSimpContext simp (eraseLocal := false)
  let compute : Compute := fun e => do
    let (r, _) ← tryCatchRuntimeEx (do Meta.simp (← instantiateMVars e) ctx simprocs) fun f => throwError "{f.toMessageData}\nin {e}"
    return (r.expr, ← r.getProof)
  let (a, h) ← valueOf compute m
  unless ← isDefEq v (← mkAppM ``Result.ok #[a]) do throwError "another value: {a}"
  closeMainGoal `runs h

end LocalCase
