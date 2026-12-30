import Proof.Dispatch.SmallImage
import Proof.Dispatch.Library
import Proof.Words

/-! # Evaluation of extracted functions on a concrete input

`evaluate` runs an extracted function on literals. `simp` unfolds the functions, and each turn of a
loop is one `rewrite` with the equation of the loop. The kernel checks the whole run. The tactic finds
the functions itself, so a new helper function in Rust needs no change here. -/

open Aeneas Aeneas.Std Result RustTime

namespace DispatchProof.Small

theorem fits32 {n : ℕ} (small : Nat.ble n 4294967295 = true) : n ≤ UScalar.cMax .Usize := by
  have := Nat.le_of_ble_eq_true small
  scalar_tac

/-- `bind` runs its first part before the rest is looked at. -/
theorem lazy {α β : Type} {m m' : Result α} {f : α → Result β} (h : m = m') : (m >>= f) = (m' >>= f) := by rw [h]

theorem literal {ty : UScalarTy} {m : Result (UScalar ty)} {c : ℕ} (h : c ≤ UScalar.cMax ty)
    (run : m ⦃ z => z.val = c ⦄) : m = ok (UScalar.ofNat c h) := by
  obtain ⟨z, eq, is⟩ := Protocols.success run
  rw [eq]; congr 1; apply UScalar.eq_of_val_eq; simp [is]

section
variable {ty : UScalarTy} (a b c : ℕ) (ha hb) (hc : c ≤ UScalar.cMax ty)

theorem below (hc : c ≤ UScalar.cMax ty) : c ≤ UScalar.max ty := by
  have := UScalar.bound_suffices ty c hc
  simp only [UScalar.max]; omega

theorem lit_add (is : a + b = c) : (UScalar.ofNat (ty := ty) a ha + UScalar.ofNat (ty := ty) b hb : Result (UScalar ty)) =
      ok (UScalar.ofNat c hc) :=
  literal hc (by simpa [is] using UScalar.add_spec (x := UScalar.ofNat (ty := ty) a ha) (y := UScalar.ofNat b hb) (by simpa [is] using below c hc))
theorem lit_sub (is : a - b = c) (le : Nat.ble b a = true) :
    (UScalar.ofNat (ty := ty) a ha - UScalar.ofNat (ty := ty) b hb : Result (UScalar ty)) = ok (UScalar.ofNat c hc) :=
  literal hc (by
    have := UScalar.sub_spec (x := UScalar.ofNat (ty := ty) a ha) (y := UScalar.ofNat b hb) (by simpa using Nat.le_of_ble_eq_true le)
    refine WP.spec_mono this fun z h => ?_
    simp at h; omega)
theorem lit_mul (is : a * b = c) : (UScalar.ofNat (ty := ty) a ha * UScalar.ofNat (ty := ty) b hb : Result (UScalar ty)) =
      ok (UScalar.ofNat c hc) :=
  literal hc (by simpa [is] using UScalar.mul_spec (x := UScalar.ofNat (ty := ty) a ha) (y := UScalar.ofNat b hb) (by simpa [is] using below c hc))
theorem lit_div (is : a / b = c) (some' : Nat.beq b 0 = false) :
    (UScalar.ofNat (ty := ty) a ha / UScalar.ofNat (ty := ty) b hb : Result (UScalar ty)) = ok (UScalar.ofNat c hc) := by
  obtain ⟨z, run, h⟩ := UScalar.div_spec (UScalar.ofNat (ty := ty) a ha) (y := UScalar.ofNat b hb) (by simpa using Nat.ne_of_beq_eq_false some')
  exact literal hc (by rw [run]; simpa [is] using h)
theorem lit_rem (is : a % b = c) (some' : Nat.beq b 0 = false) :
    (UScalar.ofNat (ty := ty) a ha % UScalar.ofNat (ty := ty) b hb : Result (UScalar ty)) = ok (UScalar.ofNat c hc) :=
  literal hc (by simpa [is] using UScalar.rem_spec (UScalar.ofNat (ty := ty) a ha) (y := UScalar.ofNat b hb) (by simpa using Nat.ne_of_beq_eq_false some'))
end

open Lean Meta Simp in
/-- An arithmetic operation on two literals. -/
def arithmetic (theorem' : Name) (op : Nat → Nat → Nat) (guard : Option (Expr → Expr → MetaM Expr)) : Simproc := fun e => do
  let args := e.getAppArgs
  let some y := args.back? | return .continue
  let some x := args[args.size - 2]? | return .continue
  let literal (e : Expr) := e.isAppOfArity ``UScalar.ofNat 3 || (e.getAppNumArgs == 2 && (e.getAppFn.constName?.any fun n => n.getString! == "ofNat"))
  unless literal x && literal y do return .continue
  let some a ← getNatValue? x.appFn!.appArg! | return .continue
  let some b ← getNatValue? y.appFn!.appArg! | return .continue
  let ty ← whnfR (← inferType x)
  let some ty := ty.getAppArgs[0]? | return .continue
  let c := mkNatLit (op a b)
  let bound ← mkAppM ``LE.le #[c, mkApp (mkConst ``UScalar.cMax) ty]
  let inside := mkApp3 (mkConst ``of_decide_eq_true) bound (mkApp2 (mkConst ``Nat.decLe) c (mkApp (mkConst ``UScalar.cMax) ty)) (← mkEqRefl (mkConst ``true))
  let mut args := #[ty, x.appFn!.appArg!, y.appFn!.appArg!, c, x.appArg!, y.appArg!, inside, ← mkEqRefl c]
  if let some g := guard then args := args.push (← g x.appFn!.appArg! y.appFn!.appArg!)
  let proof := mkAppN (mkConst theorem') args
  unless ← (try check proof; pure true catch _ => pure false) do return .continue
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := rhs, proof? := proof }

open Lean Meta in
def positive : Expr → Expr → MetaM Expr := fun _ _ => mkEqRefl (mkConst ``false)
open Lean Meta in
def covers : Expr → Expr → MetaM Expr := fun _ _ => mkEqRefl (mkConst ``true)

simproc_decl litAdd ((HAdd.hAdd _ _ : Result (UScalar _))) := arithmetic ``lit_add (· + ·) none
simproc_decl litSub ((HSub.hSub _ _ : Result (UScalar _))) := arithmetic ``lit_sub (· - ·) covers
simproc_decl litMul ((HMul.hMul _ _ : Result (UScalar _))) := arithmetic ``lit_mul (· * ·) none
simproc_decl litDiv ((HDiv.hDiv _ _ : Result (UScalar _))) := arithmetic ``lit_div (· / ·) positive
simproc_decl litRem ((HMod.hMod _ _ : Result (UScalar _))) := arithmetic ``lit_rem (· % ·) positive

theorem lit_cast {a : UScalarTy} (b : UScalarTy) (n : ℕ) (ha) (hb : n ≤ UScalar.cMax b) :
    UScalar.cast b (UScalar.ofNat (ty := a) n ha) = UScalar.ofNat n hb := by
  apply UScalar.eq_of_val_eq
  have := UScalar.bound_suffices b n hb
  rw [UScalar.cast_val_eq]
  simp only [UScalar.ofNat, UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt this
theorem lit_core {ty : UScalarTy} (n : ℕ) (h) (hb : n ≤ UScalar.cMax ty) :
    (UScalar.ofNatCore n h : UScalar ty) = UScalar.ofNat n hb := by
  apply UScalar.eq_of_val_eq; simp

open Lean Meta Simp in
def within (ty n : Expr) : MetaM Expr := do
  let bound ← mkAppM ``LE.le #[n, mkApp (mkConst ``UScalar.cMax) ty]
  let h := mkApp3 (mkConst ``of_decide_eq_true) bound (mkApp2 (mkConst ``Nat.decLe) n (mkApp (mkConst ``UScalar.cMax) ty)) (← mkEqRefl (mkConst ``true))
  check h
  return h
open Lean Meta Simp in
def restate (proof : Expr) : SimpM Step := do
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .done { expr := rhs, proof? := proof }
open Lean Meta Simp in
/-- The cast of a literal. -/
simproc_decl litCast (UScalar.cast _ _) := fun e => do
  let #[a, b, x] := e.getAppArgs | return .continue
  let args := x.getAppArgs
  unless args.size ≥ 2 && (x.getAppFn.constName?.any fun n => n.getString! == "ofNat") do return .continue
  let n := args[args.size - 2]!
  unless (← getNatValue? n).isSome do return .continue
  try restate (mkAppN (mkConst ``lit_cast) #[a, b, n, args.back!, ← within b n]) catch _ => return .continue
open Lean Meta Simp in
/-- A length is a literal. -/
simproc_decl litCore (UScalar.ofNatCore _ _) := fun e => do
  let e ← if e.isAppOfArity ``Usize.ofNatCore 2 then pure (mkAppN (mkConst ``UScalar.ofNatCore) (#[mkConst ``UScalarTy.Usize] ++ e.getAppArgs)) else pure e
  unless e.isAppOfArity ``UScalar.ofNatCore 3 do return .continue
  let #[ty, n, h] := e.getAppArgs | return .continue
  unless (← getNatValue? n).isSome do return .continue
  try restate (mkAppN (mkConst ``lit_core) #[ty, n, h, ← within ty n]) catch _ => return .continue

theorem core_usize (n : ℕ) (h) : Usize.ofNatCore n h = UScalar.ofNatCore n h := rfl

theorem clones {T : Type} (inst : core.clone.Clone T) {x : T} (n : Usize) (same : inst.clone x = ok x) :
    alloc.vec.from_elem_global inst x n = ok (alloc.vec.Vec.from (List.replicate n.val x) (by simp; scalar_tac)) := by
  obtain ⟨v, run, is, _⟩ := Protocols.success (alloc.vec.from_elem_global_spec inst x n same)
  rw [run, ← alloc.vec.Vec.val_from v (by scalar_tac)]
  congr 2

/-- A slice of a literal list, without the proof of its length in the term. -/
def lit {T : Type} (l : List T) : Slice T := if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (by simp)

theorem from_lit {T : Type} (l : List T) (h) : Slice.from l h = lit l := by simp [lit, h]

theorem lit_val {T : Type} (l : List T) (small : Nat.ble l.length 4294967295 = true) : (lit l).val = l := by
  have := Nat.le_of_ble_eq_true small
  have : l.length ≤ Usize.max := by scalar_tac
  simp [lit, this]

theorem vslice {T : Type} (l : List T) (h) : alloc.vec.Vec.from l h = ⟨lit l⟩ := by rw [← from_lit l h]; rfl

theorem vlit {T : Type} (l : List T) (small : Nat.ble l.length 4294967295 = true) : (⟨lit l⟩ : alloc.vec.Vec T).val = l :=
  lit_val l small

theorem no_clone {T : Type} (inst : core.clone.Clone T) :
    (core.option.Option.Insts.CoreCloneClone inst).clone none = ok none := rfl

theorem no_clones {T : Type} (inst : core.clone.Clone T) (n : Usize) :
    alloc.vec.from_elem_global (core.option.Option.Insts.CoreCloneClone inst) none n =
      ok (alloc.vec.Vec.from (List.replicate n.val none) (by simp; scalar_tac)) := clones _ n rfl

theorem service_clones (x : validate.placement.Service) (n : Usize) :
    alloc.vec.from_elem_global validate.placement.Service.Insts.CoreCloneClone x n = ok ⟨lit (List.replicate n.val x)⟩ := by
  rw [clones _ _ rfl, vslice]

theorem vec_clones (n : Usize) : alloc.vec.from_elem_global (core.clone.CloneallocvecVec core.clone.CloneU64) ⟨lit []⟩ n =
    ok ⟨lit (List.replicate n.val ⟨lit []⟩)⟩ := by
  have empty : (core.clone.CloneallocvecVec core.clone.CloneU64).clone ⟨lit []⟩ = ok ⟨lit []⟩ := by
    obtain ⟨s, run, same⟩ := Protocols.success (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := lit [])
      (by simp [lit_val [] rfl]))
    change (do let s ← Slice.clone core.clone.CloneU64.clone (lit []); ok (⟨s⟩ : alloc.vec.Vec U64)) = _
    rw [run, ← same]; simp
  rw [clones _ _ empty, vslice]

theorem push_lit {T : Type} (l : List T) (x : T) (small : Nat.ble (l.length + 1) 4294967295 = true) :
    alloc.vec.Vec.push ⟨lit l⟩ x = ok ⟨lit (l ++ [x])⟩ := by
  have le := Nat.le_of_ble_eq_true small
  have val := vlit l (Nat.ble_eq_true_of_le (by omega))
  obtain ⟨v, run, is⟩ := Protocols.success (alloc.vec.Vec.push_spec ⟨lit l⟩ x (by rw [val]; scalar_tac))
  rw [run]; congr 1
  rw [← alloc.vec.Vec.val_from v (by scalar_tac), vslice, is, val]

theorem u128_from (x : U64) : core.convert.num.FromU128U64.from x = UScalar.cast .U128 x := rfl
theorem u64_from (x : U32) : core.convert.num.FromU64U32.from x = UScalar.cast .U64 x := rfl

theorem mul_op {ty : UScalarTy} (x y : UScalar ty) : UScalar.mul x y = x * y := rfl
theorem sub_op {ty : UScalarTy} (x y : UScalar ty) : UScalar.sub x y = x - y := rfl
theorem bit_from (b : Bool) : core.convert.num.FromU128Bool.from b = if b then 1#u128 else 0#u128 := by cases b <;> rfl

theorem small_mod (n : ℕ) (small : Nat.ble n 4294967295 = true) : n % 2 ^ System.Platform.numBits = n := by
  have := Nat.le_of_ble_eq_true small
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt this ?_)
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem map_ok {α β : Type} (f : α → β) (x : α) : f <$> (ok x : Result α) = ok (f x) := by rw [← bind_pure_comp]; simp [pure]

theorem vec_val {T : Type} (l : List T) (h) : (vec l h).val = l := by simp [vec]
theorem slice_val' {T : Type} (l : List T) (h) : (slice l h).val = l := by simp [slice]

/-- Simplify a program on literals up to its next loop. -/
macro "ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {maxSteps := 2000000, failIfUnchanged := false}) [
    litCast, core_usize, litCore, litAdd, litSub, litMul, litDiv, litRem, from_lit, lit_val, vslice, vlit,
    Slice.index_usize, lift, alloc.vec.Vec.deref_mut, alloc.vec.Vec.deref, Slice.len, Slice.update, no_clones,
    vec, slice, core.option.Option.is_none, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.cmp.impls.OrdU64.cmp, push_lit, Nat.compare_eq_ite_lt, core.num.U64.is_multiple_of,
    UScalar.is_multiple_of, core.num.U64.div_ceil, UScalar.div_ceil, Nat.ceilDiv_eq_add_pred_div, u128_from,
    u64_from, bit_from, mul_op, sub_op, small_mod, core.option.Option.expect, Result.ofOption,
    core.num.U128.is_multiple_of, time.BITS_PER_BYTE, core.num.U32.MAX, core.option.Option.ok_or,
    U64.checked_mul, core.num.checked_mul_UScalar, U64.checked_sub, core.num.checked_sub_UScalar,
    U128.checked_add, U64.checked_add, core.num.checked_add_UScalar, Option.ofResult, U32.rMax, U64.rMax,
    U128.rMax, core.cmp.impls.OrdU128.min, alloc.vec.Vec.new, core.option.Option.Insts.CoreCmpPartialEqOption,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.option.Option.is_some, core.convert.FromSame,
    alloc.collections.vec_deque.VecDeque.as_slices, alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.map.BTreeMap.get, alloc.collections.btree.map.BTreeMap.insert,
    alloc.collections.btree.map.BTreeMap.entry, alloc.collections.btree.map.BTreeMap.range,
    alloc.collections.btree.map.entry.Entry.or_default, alloc.collections.btree.map.entry.Entry.close,
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds, core.borrow.Borrow.Blanket,
    core.borrow.Borrow.Blanket.borrow, Entries.find, Entries.split, Entries.place, Entries.insert, Entries.cut,
    alloc.vec.Vec.is_empty, alloc.vec.Vec.index, alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.index, core.slice.index.Usize.index_mut, Slice.index_mut_usize, Slice.set,
    Slice.setAtNat, map_ok, service_clones, vec_clones, event.EventKind.read_discriminant,
    model.NodeKind.read_discriminant, image.GeneratorStatus.read_discriminant,
    core.result.Result.Insts.CoreOpsTry.branch, List.replicate, $ls,*])

/-- `run [loops] [functions]` evaluates a program on literals, one turn of a loop at a time. -/
syntax "run" "[" ident,* "]" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run [$loops,*] [$ls,*]) => do
    let turns := loops.getElems
    `(tactic| (ev [$ls,*]; repeat ((first $[| rewrite [$turns:ident]]*); ev [$ls,*])))

/-- Aeneas functions, whether the file is built whole or in successive parts.
    The external models in `FunsExternal` have separate evaluation rules. -/
def timeFunctions (m : Lean.Name) : Bool :=
  m == `Proof.Time.Funs || (m.getPrefix == `Proof.Time && m.getString!.startsWith "FunsPart")

open Lean Meta in
/-- The extracted functions that `e` calls, directly or not: first those with a loop, then the others.
    The lists of `SmallImage.lean` and `SmallSwiftImage.lean` count as functions. -/
def callees (e : Expr) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let from' (n : Name) (m : Name) := (env.getModuleIdxFor? n).any fun i => m.isSuffixOf env.header.moduleNames[i.toNat]!
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut loops := #[]
  let mut others := #[]
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | continue
    if n.isInternal || isMatcherCore env n || d.type.isSort then continue
    if (from' n `SmallImage || from' n `SmallSwiftImage) && !d.type.isForall then
      others := others.push n
      todo := d.value.getUsedConstants.toList ++ todo
    if (env.getModuleIdxFor? n).any fun i => timeFunctions env.header.moduleNames[i.toNat]! then
      unless (n.toString.splitOn "CoreCloneClone").length == 1 && !(`RustTime.alloc).isPrefixOf n do continue
      let used := d.value.getUsedConstants
      let loop := used.any fun m => m == ``Lean.Order.fix || (m matches .str _ "mutual")
      if loop then loops := loops.push n else others := others.push n
      -- The equation of a loop names its callees.
      if loop then
        let some equation := (← getUnfoldEqnFor? n) | continue
        todo := (← inferType (mkConst equation (d.levelParams.map mkLevelParam))).getUsedConstants.toList ++ todo
      else todo := used.toList ++ todo
  return (loops, others)

open Lean Elab Tactic in
/-- **Evaluate the extracted program in the goal.** It unfolds each function that the program calls, and
    takes the loops one turn at a time. The list gives other definitions to unfold. -/
elab "evaluate" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let (loops, others) ← callees (← instantiateMVars (← getMainTarget))
  let names ← others.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let all := ls.getElems ++ names
  let turns := loops.map mkIdent
  if turns.isEmpty then evalTactic (← `(tactic| ev [$all,*]))
  else evalTactic (← `(tactic| run [$turns,*] [$all,*]))
macro "evaluate" : tactic => `(tactic| evaluate [])

attribute [local congr] lazy
end DispatchProof.Small
