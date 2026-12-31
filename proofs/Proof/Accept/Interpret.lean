import Proof.Dispatch.Evaluate
import Proof.Dispatch.Cloned
import Proof.Dispatch.Started
import Proof.Local.Returns
import Proof.Pfc.Ring

/-! # Evaluation of a whole step of the engine

`evaluate` ([Evaluate.lean](../Dispatch/Evaluate.lean)) runs the checks of the validator. Here are the further
library functions that the constructor and the handlers of the engine call, and `evaluation`, which defines the value
that a program returns. The kernel checks each value. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DispatchProof.Small

attribute [local congr] lazy

/-! ## The clones of the image -/

open alloc.collections.vec_deque.VecDeque (moved) in
/-- The clone of a queue: the same packets, and a wrap point of which nothing is known. -/
def again (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) :
    alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global := ⟨q.contents, moved 2 q.ring q.contents.length⟩

theorem host_again (h : image.HostState) : image.HostState.Insts.CoreCloneClone.clone h = ok { h with queue := again h.queue } := by
  obtain ⟨q, run, _⟩ := Cloned.host h
  rw [run]
  unfold image.HostState.Insts.CoreCloneClone.clone at run
  simp only [alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone, Cloned.mapped Cloned.ids, bind_ok] at run
  iterate 15 (obtain ⟨_, _, run⟩ := Completion.bound run)
  rw [show q = again h.queue from (congrArg image.HostState.queue (Completion.same run)).symm]
theorem list_again {T : Type} (c : T → Result T) (f : T → T) (l : List T) (all : ∀ x ∈ l, c x = ok (f x)) :
    ∃ h, List.clone c l = ok ⟨l.map f, h⟩ := by
  induction l with
  | nil => exact ⟨rfl, by simp [List.clone, List.mapM_with_length, pure]⟩
  | cons a l ih =>
    obtain ⟨h, ih⟩ := ih fun x mem => all x (List.mem_cons_of_mem _ mem)
    refine ⟨by simp, ?_⟩
    unfold List.clone at ih ⊢
    simp [List.mapM_with_length, all a List.mem_cons_self, ih, map_ok]
theorem vec_again {T : Type} (c : core.clone.Clone T) (f : T → T) (l : List T) (all : ∀ x ∈ l, c.clone x = ok (f x)) (small : Nat.ble l.length 4294967295 = true) :
    alloc.vec.CloneVec.clone c ⟨lit l⟩ = ok ⟨lit (l.map f)⟩ := by
  unfold alloc.vec.CloneVec.clone Slice.clone
  obtain ⟨h, run⟩ := list_again c.clone f (lit l).val (by rw [lit_val l small]; exact all)
  dsimp only
  rw [run]
  simp [from_lit, lit_val l small]
theorem whole_vec {T : Type} (v : alloc.vec.Vec T) : (⟨lit v.val⟩ : alloc.vec.Vec T) = v := by
  have : lit v.val = v.slice := by rw [← from_lit v.val v.slice.property]; exact Slice.val_from _ _
  rw [this]
theorem switch_again (h : image.SwitchState) (small : Nat.ble h.queues.val.length 4294967295 = true) :
    image.SwitchState.Insts.CoreCloneClone.clone h =
    ok { h with queues := ⟨lit (h.queues.val.map fun q => { q with queue := again q.queue, pfc := q.pfc.map Cloned.copiedControl })⟩ } := by
  have all : ∀ q, image.SwitchQueueState.Insts.CoreCloneClone.clone q = ok { q with queue := again q.queue, pfc := q.pfc.map Cloned.copiedControl } := by
    intro q
    obtain ⟨r, run, _⟩ := Cloned.queue q
    rw [run]
    unfold image.SwitchQueueState.Insts.CoreCloneClone.clone at run
    simp only [alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone, Cloned.mapped Cloned.ids, bind_ok] at run
    iterate 7 (obtain ⟨_, _, run⟩ := Completion.bound run)
    rw [show r = again q.queue from (congrArg image.SwitchQueueState.queue (Completion.same run)).symm]
  have rows := vec_again image.SwitchQueueState.Insts.CoreCloneClone _ h.queues.val (fun q _ => all q) small
  rw [whole_vec] at rows
  unfold image.SwitchState.Insts.CoreCloneClone.clone
  simp [rows, lift, event.NodeId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone]

theorem hosts_again (l : List image.HostState) (small : Nat.ble l.length 4294967295 = true) :
    alloc.vec.CloneVec.clone image.HostState.Insts.CoreCloneClone ⟨lit l⟩ = ok ⟨lit (l.map fun h => { h with queue := again h.queue })⟩ :=
  vec_again _ _ l (fun h _ => host_again h) small
theorem switches_again (l : List image.SwitchState) (small : Nat.ble l.length 4294967295 = true)
    (each : (l.all fun h => Nat.ble h.queues.val.length 4294967295) = true) :
    alloc.vec.CloneVec.clone image.SwitchState.Insts.CoreCloneClone ⟨lit l⟩ =
      ok ⟨lit (l.map fun h => { h with queues := ⟨lit (h.queues.val.map fun q => { q with queue := again q.queue, pfc := q.pfc.map Cloned.copiedControl })⟩ })⟩ :=
  vec_again _ _ l (fun h mem => switch_again h (List.all_eq_true.mp each h mem)) small

theorem fits_max (n : ℕ) (small : Nat.ble n 4294967295 = true) : (n ≤ Usize.max) = True := by
  have := Nat.le_of_ble_eq_true small
  simp only [eq_iff_iff, iff_true]
  scalar_tac

theorem try_mk (n : ℕ) (small : Nat.ble n 4294967295 = true) : UScalar.tryMk .Usize n = ok (UScalar.ofNat n (fits32 small)) := by
  have := fits32 small
  have : UScalar.check_bounds .Usize n = true := by 
    have := Nat.le_of_ble_eq_true small
    have : n < 2 ^ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    simp [UScalar.check_bounds, this]
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos this]
  rfl

theorem usize_from (x : U8) : core.convert.num.FromUsizeU8.from x = UScalar.cast .Usize x := rfl
theorem u64_from' (x : U16) : core.convert.num.FromU64U16.from x = UScalar.cast .U64 x := rfl
theorem usize_bit (b : Bool) : core.convert.num.FromUsizeBool.from b = if b then 1#usize else 0#usize := by
  cases b <;> (apply UScalar.eq_of_val_eq; simp [core.convert.num.FromUsizeBool.from])
theorem u64_bit (b : Bool) : core.convert.num.FromU64Bool.from b = if b then 1#u64 else 0#u64 := by cases b <;> rfl
theorem array_val {T : Type} {n : Usize} (l : List T) (h) : (Array.from l h : Array T n).val = l := by simp
theorem bv_usize (n : ℕ) (small : Nat.ble n 4294967295 = true) :
    (⟨BitVec.ofNat System.Platform.numBits n⟩ : UScalar .Usize) = UScalar.ofNat n (fits32 small) := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.ofNat, UScalar.ofNatCore_val_eq, UScalar.val, BitVec.toNat_ofNat]
  exact small_mod n small
theorem zero_64 : (⟨0#64⟩ : UScalar .U64) = 0#u64 := rfl
theorem zero_32 : (⟨0#32⟩ : UScalar .U32) = 0#u32 := rfl
theorem zero_wide : (⟨0#128⟩ : UScalar .U128) = 0#u128 := rfl

open Lean Meta Simp in
/-- A total operation of the library on literals of a fixed width. -/
def closed : Simproc := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let ty ← whnfR (← inferType e)
  let some n ← withTransparency .all (do getNatValue? (← reduce (← mkAppM ``UScalar.val #[e]))) | return .continue
  let n := mkNatLit n
  let ty := ty.getAppArgs[0]!
  try
    let h ← within ty n
    let rhs ← mkAppOptM ``UScalar.ofNat #[some ty, some n, some h]
    let proof ← mkAppM ``UScalar.eq_of_val_eq #[← mkExpectedTypeHint (← mkEqRefl n) (← mkEq (← mkAppM ``UScalar.val #[e]) (← mkAppM ``UScalar.val #[rhs]))]
    check proof
    return .done { expr := rhs, proof? := proof }
  catch _ => return .continue
theorem lit_shl {ty tys} (x : UScalar ty) (s : IScalar tys) (c : ℕ) (hc : c ≤ UScalar.cMax ty) (pos : decide (0 ≤ s.val) = true)
    (short : Nat.blt s.toNat ty.numBits = true) (is : (x.bv.shiftLeft s.toNat).toNat = c) : (x <<< s : Result (UScalar ty)) = ok (UScalar.ofNat c hc) := by
  have pos := of_decide_eq_true pos
  have short : s.toNat < ty.numBits := by simpa [Nat.blt_eq] using short
  change UScalar.shiftLeft_IScalar x s = _
  simp only [UScalar.shiftLeft_IScalar, ge_iff_le, pos, ite_true, UScalar.shiftLeft, short]
  subst is; congr 1
theorem lit_shr {ty tys} (x : UScalar ty) (s : IScalar tys) (c : ℕ) (hc : c ≤ UScalar.cMax ty) (pos : decide (0 ≤ s.val) = true)
    (short : Nat.blt s.toNat ty.numBits = true) (is : (x.bv.ushiftRight s.toNat).toNat = c) : (x >>> s : Result (UScalar ty)) = ok (UScalar.ofNat c hc) := by
  have pos := of_decide_eq_true pos
  have short : s.toNat < ty.numBits := by simpa [Nat.blt_eq] using short
  change UScalar.shiftRight_IScalar x s = _
  simp only [UScalar.shiftRight_IScalar, ge_iff_le, pos, ite_true, UScalar.shiftRight, short]
  subst is; congr 1
theorem lit_shlu {ty tys} (x : UScalar ty) (s : UScalar tys) (c : ℕ) (hc : c ≤ UScalar.cMax ty)
    (short : Nat.blt s.val ty.numBits = true) (is : (x.bv.shiftLeft s.val).toNat = c) : (x <<< s : Result (UScalar ty)) = ok (UScalar.ofNat c hc) := by
  have short : s.val < ty.numBits := by simpa [Nat.blt_eq] using short
  change UScalar.shiftLeft_UScalar x s = _
  simp only [UScalar.shiftLeft_UScalar, ite_true, UScalar.shiftLeft, short]
  subst is; congr 1
theorem lit_shru {ty tys} (x : UScalar ty) (s : UScalar tys) (c : ℕ) (hc : c ≤ UScalar.cMax ty)
    (short : Nat.blt s.val ty.numBits = true) (is : (x.bv.ushiftRight s.val).toNat = c) : (x >>> s : Result (UScalar ty)) = ok (UScalar.ofNat c hc) := by
  have short : s.val < ty.numBits := by simpa [Nat.blt_eq] using short
  change UScalar.shiftRight_UScalar x s = _
  simp only [UScalar.shiftRight_UScalar, ite_true, UScalar.shiftRight, short]
  subst is; congr 1
open Lean Meta Simp in
/-- A shift of literals of a fixed width. -/
def closedShift (signedLemma unsignedLemma value : Name) : Simproc := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  try
    let args := e.getAppArgs
    let s := args.back!
    let x := args[args.size - 2]!
    let ty := (← whnfR (← inferType x)).getAppArgs[0]!
    let unsigned := (← whnfR (← inferType s)).isAppOf ``UScalar
    let shift ← mkAppM (if unsigned then ``UScalar.val else ``IScalar.toNat) #[s]
    let v ← mkAppM ``BitVec.toNat #[← mkAppM value #[← mkAppM ``UScalar.bv #[x], shift]]
    let some n ← withTransparency .all (do getNatValue? (← whnf v)) | return .continue
    let n := mkNatLit n
    let hc ← within ty n
    let proof ← mkAppM (if unsigned then unsignedLemma else signedLemma) #[x, s, n, hc]
    let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let proof := if unsigned then proof else mkApp proof yes
    let proof := mkApp2 proof yes (← mkEqRefl n)
    let some (_, _, rhs) := (← inferType proof).eq? | return .continue
    check proof
    return .done { expr := rhs, proof? := proof }
  catch e => trace[Meta.Tactic.simp] "{e.toMessageData}"; return .continue
simproc_decl closedShl ((HShiftLeft.hShiftLeft _ _ : Result (UScalar _))) := closedShift ``lit_shl ``lit_shlu ``BitVec.shiftLeft
simproc_decl closedShr ((HShiftRight.hShiftRight _ _ : Result (UScalar _))) := closedShift ``lit_shr ``lit_shru ``BitVec.ushiftRight
simproc_decl closedSatSub (core.num.U64.saturating_sub _ _) := closed
theorem sat_add (x y : U64) (c : ℕ) (hc : c ≤ UScalar.cMax .U64) (is : Nat.min 18446744073709551615 (x.val + y.val) = c) :
    core.num.U64.saturating_add x y = UScalar.ofNat c hc := by
  apply UScalar.eq_of_val_eq
  have most : UScalar.max .U64 = 18446744073709551615 := by scalar_tac
  have : min 18446744073709551615 (x.val + y.val) = c := is
  have low : c < 2 ^ 64 := by omega
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, most, this, UScalar.ofNat, UScalar.ofNatCore_val_eq]
  simp only [UScalar.val, UScalarTy.numBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt low
open Lean Meta Simp in
simproc_decl closedSatAdd (core.num.U64.saturating_add _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let x := e.appFn!.appArg!
  let y := e.appArg!
  let some a ← withTransparency .all (do getNatValue? (← reduce (← mkAppM ``UScalar.val #[x]))) | return .continue
  let some b ← withTransparency .all (do getNatValue? (← reduce (← mkAppM ``UScalar.val #[y]))) | return .continue
  let c := mkNatLit (min 18446744073709551615 (a + b))
  try restate (mkApp5 (mkConst ``sat_add) x y c (← within (mkConst ``UScalarTy.U64) c) (← mkEqRefl c)) catch _ => return .continue
simproc_decl closedSatSub' (core.num.U128.saturating_sub _ _) := closed
simproc_decl closedSatAdd' (core.num.U128.saturating_add _ _) := closed
simproc_decl closedWrapAdd (core.num.U64.wrapping_add _ _) := closed
simproc_decl closedWrapSub (core.num.U64.wrapping_sub _ _) := closed
simproc_decl closedMin (core.cmp.impls.OrdU64.min _ _) := closed
simproc_decl closedMax (core.cmp.impls.OrdU64.max _ _) := closed
simproc_decl closedClamp (core.cmp.impls.OrdU64.clamp _ _ _) := closed
simproc_decl closedMin' (core.cmp.impls.OrdU128.min _ _) := closed
simproc_decl closedMax' (core.cmp.impls.OrdU128.max _ _) := closed
simproc_decl closedZeros (core.num.U64.leading_zeros _) := closed
simproc_decl closedWrapMul (core.num.U64.wrapping_mul _ _) := closed

/-- The first packet of a queue, cut at any wrap point. -/
theorem first_queued (left right : Slice event.PayloadId) :
    scalar.card.first_packet left right = ok ((left.val ++ right.val).head?.map (0#usize, ·)) := by
  have front : ∀ inside : 0 < (left.val ++ right.val).length,
      (do let pi ← scalar.pfc.at event.PayloadId.Insts.CoreMarkerCopy left right 0#usize; ok (some (0#usize, pi))) =
        ok ((left.val ++ right.val).head?.map (0#usize, ·)) := by
    intro inside
    rw [PfcControl.Switch.at_refines _ _ _ _ (by simpa using inside), bind_ok, List.head?_eq_getElem?, List.getElem?_eq_getElem inside]
    rfl
  unfold scalar.card.first_packet
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq, Slice.length]
  split
  · next left0 =>
    split
    · next right0 => rw [List.eq_nil_of_length_eq_zero left0, List.eq_nil_of_length_eq_zero right0]; rfl
    · next more => exact front (by simp only [List.length_append]; omega)
  · next more => exact front (by simp only [List.length_append]; omega)
theorem first_lit (a b : List event.PayloadId) (small : Nat.ble a.length 4294967295 = true) (small' : Nat.ble b.length 4294967295 = true) :
    scalar.card.first_packet (lit a) (lit b) = ok ((a ++ b).head?.map (0#usize, ·)) := by
  rw [first_queued, lit_val a small, lit_val b small']
/-- The wrap point of a queue is unknown after a clone. Its first packet does not depend on it. -/
theorem first_cut (m : ℕ) (a : event.PayloadId) (l : List event.PayloadId) (small : Nat.ble (a :: l).length 4294967295 = true) :
    scalar.card.first_packet (lit (List.take m (a :: l))) (lit (List.drop m (a :: l))) = ok (some (0#usize, a)) := by
  have less : ∀ {k : ℕ}, k ≤ (a :: l).length → Nat.ble k 4294967295 = true := fun le => Nat.ble_eq_true_of_le (le.trans (Nat.le_of_ble_eq_true small))
  rw [first_lit _ _ (less (List.length_take_le' _ _)) (less (List.length_drop.trans_le (Nat.sub_le _ _))), List.take_append_drop]
  rfl

open Lean Meta in
/-- All extracted functions and library models that `e` calls: first those with a loop. `first_lit` and `first_cut` stand for `first_packet`. -/
def reached (start : Array Name) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let mut todo := start.toList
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
    let some i := env.getModuleIdxFor? n | todo := d.value.getUsedConstants.toList ++ todo; continue
    let m := env.header.moduleNames[i.toNat]!
    unless timeFunctions m || (`Proof.Time).isPrefixOf m && n.getString! == "read_discriminant" || m == `Proof.Time.FunsExternal do continue
    if (n.toString.splitOn "CoreCloneClone").length != 1 || n == ``scalar.card.first_packet then continue
    let used := d.value.getUsedConstants
    if used.any fun m => m == ``Lean.Order.fix || (m matches .str _ "mutual") then
      loops := loops.push n
      let some equation := (← getUnfoldEqnFor? n) | continue
      todo := (← inferType (mkConst equation (d.levelParams.map mkLevelParam))).getUsedConstants.toList ++ todo
    else
      others := others.push n
      todo := used.toList ++ todo
  return (loops, others)

/-! `U128.checked_mul` and `U128.checked_sub` as equations, not as definitions to unfold. The kernel would compare `U128.checked_mul x 1000000000#u128`
with the match below for a variable `x`, and for that it counts the factor down one by one. -/

theorem mul_wide (x y : U128) : U128.checked_mul x y = match (x * y : Result U128).match with | .ok z => some z | _ => none := by
  have same : UScalar.mul x y = (x * y : Result U128) := rfl
  unfold U128.checked_mul core.num.checked_mul_UScalar Option.ofResult
  rw [same]; cases (x * y : Result U128) <;> rfl
theorem sub_wide (x y : U128) : U128.checked_sub x y = match (x - y : Result U128).match with | .ok z => some z | _ => none := by
  unfold U128.checked_sub core.num.checked_sub_UScalar Option.ofResult
  cases (x - y : Result U128) <;> rfl

/-- `ev` with the rules for the values that the engine reads and writes. -/
macro "engine_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| ev [
    hosts_again, switches_again, again, first_lit, first_cut, LocalCase.climb, alloc.vec.Vec.with_capacity, Sorted.insert, Sorted.of, sliceOf,
    Pair.Insts.CoreCmpOrd.cmp, fits_max, closedSatSub, closedSatAdd, closedSatSub', closedSatAdd', closedWrapAdd,
    closedWrapSub, closedWrapMul, try_mk, zero_wide, closedMin, closedMax, closedMin', closedMax', closedZeros,
    core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.lt.default,
    core.cmp.PartialOrd.lt.trait_default, core.cmp.impls.OrdU16.cmp, core.cmp.PartialOrd.le_body, core.cmp.PartialOrd.lt_body,
    core.cmp.PartialOrd.gt_body, closedShl, closedShr, zero_64, zero_32, usize_from, u64_from', usize_bit, u64_bit, none',
    eight, array_val, Array.index_usize, Array.index_mut_usize, Array.set, Array.update, bv_usize, uncurry, mul_wide,
    sub_wide, U32.checked_add, U32.checked_sub, U32.checked_mul, Usize.checked_add, Usize.checked_sub,
    Usize.checked_mul, core.option.Option.map, core.option.Option.is_some_and, core.result.Result.map_err, Option.join,
    core.slice.Slice.get, core.slice.index.Usize.get, $ls,*])

theorem front_zero {T : Type} {m : ℕ} (h : m = 0) (x : T) : List.take m [x] = [] ∧ List.drop m [x] = [x] ∧ min m 1 = 0 ∧ (0 < m) = False := by
  subst h; simp
theorem front_one {T : Type} {m : ℕ} (h : 0 < m) (x : T) : List.take m [x] = [x] ∧ List.drop m [x] = [] ∧ min m 1 = 1 ∧ (0 < m) = True := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'; simp

open Lean Elab Tactic in
/-- As `evaluate`, with the library models of the extraction. The functions that the list `ls` unfolds count as well. -/
def engine (ls : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := withMainContext do
  let mut start := (← instantiateMVars (← getMainTarget)).getUsedConstants
  for l in ls do
    let some n := (← try resolveGlobalConst l.raw[2] catch _ => pure [])[0]? | continue
    if let some (.defnInfo d) := (← getEnv).find? n then start := start ++ d.value.getUsedConstants
  let (loops, others) ← reached start
  let all := ls ++ (← others.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term))
  let turns := loops.map mkIdent
  evalTactic (← `(tactic| (engine_ev [$all,*]; repeat ((first $[| rewrite [$turns:ident]]*); engine_ev [$all,*]))))

open Lean in
/-- A part of a queue on one side of its wrap point. -/
def atCut (t : Expr) : Bool := t.isAppOfArity ``List.take 3 || t.isAppOfArity ``List.drop 3

open Lean Elab Tactic in
/-- The part `t` of a queue with one packet, on each side of the wrap point. `go` closes the goal with the four facts of a side. -/
def bothWays (t : Expr) (go : Array (TSyntax `Lean.Parser.Tactic.simpLemma) → TacticM Unit) : TacticM Unit := do
  let place ← Term.exprToSyntax t.appFn!.appArg!
  let packet ← Term.exprToSyntax t.appArg!.appFn!.appArg!
  evalTactic (← `(tactic| rcases Nat.eq_zero_or_pos $place with h | h))
  let [first, second] ← getUnsolvedGoals | throwError "no two cases"
  let facts ← #[`h1, `h2, `h3, `h4].mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  for (goal, rule) in [(first, ``front_zero), (second, ``front_one)] do
    setGoals [goal]
    evalTactic (← `(tactic| obtain ⟨$(mkIdent `h1), $(mkIdent `h2), $(mkIdent `h3), $(mkIdent `h4)⟩ := $(mkIdent rule) (by assumption) $packet))
    go facts

open Lean Elab Tactic Meta in
/-- Evaluate the program in the goal. The clone of a queue has a wrap point of which nothing is known. Where the program looks at a
    queue with one packet, both places of the wrap point give the same value. -/
partial def finish (ls : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  engine ls
  let g :: _ ← getUnsolvedGoals | return
  g.withContext do
    let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "not an equation: {g}"
    match lhs.find? atCut with
    | none =>
      unless ← isDefEq lhs rhs do throwError "stuck at{indentExpr lhs}"
      g.assign (← mkEqRefl lhs)
      setGoals []
    | some t =>
      unless t.appArg!.isAppOfArity ``List.cons 3 do throwError "stuck at a queue{indentExpr t}"
      bothWays t fun facts => finish (ls ++ facts)

open Lean Elab Tactic Meta in
/-- Evaluate the program in the goal, one call after the other (`LocalCase.valueOf`). A step of the engine is too long for `simp` alone.
    This fails at a queue whose wrap point decides which branch is taken: `cut` is then the queue. -/
def stepwise (ls : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) (cut : IO.Ref (Option Expr)) : TacticM Unit := withMainContext do
  let some (_, lhs, rhs) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? | throwError "not an equation"
  let mut start := lhs.getUsedConstants
  for l in ls do
    let some n := (← try resolveGlobalConst l.raw[2] catch _ => pure [])[0]? | continue
    if let some (.defnInfo d) := (← getEnv).find? n then start := start ++ d.value.getUsedConstants
  let (loops, others) ← reached start
  let env ← getEnv
  let models := (loops ++ others).filter fun n => (env.getModuleIdxFor? n).any fun i =>
    !timeFunctions env.header.moduleNames[i.toNat]! || (env.find? n).any (!·.type.isForall)
  let all := ls ++ (← models.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term))
  let some short ← liftMacroM (expandMacro? (← `(tactic| engine_ev [$all,*]))) | throwError "no macro"
  let some simp ← liftMacroM (expandMacro? short) | throwError "no macro"
  let { ctx, simprocs, .. } ← mkSimpContext simp (eraseLocal := false)
  -- Each call sees the same literal tables. Keep their simplifications
  -- for this evaluation only, under the same context and rules.
  let cache ← IO.mkRef ({} : Simp.Cache)
  let (a, h) ← LocalCase.valueOf (known := [``scalar.card.first_packet, ``swift.build_scale_table_loop]) (m := lhs) fun e => do
    let (r, s) ← tryCatchRuntimeEx (do
      Meta.simpCore (← instantiateMVars e) ctx simprocs (s := { cache := ← cache.get }))
      fun f => throwError "{f.toMessageData}"
    cache.set s.cache
    if (← cut.get).isNone then cut.set (r.expr.find? fun t => atCut t && t.appArg!.isAppOfArity ``List.cons 3)
    return (r.expr, ← r.getProof)
  unless ← isDefEq rhs (← mkAppM ``Result.ok #[a]) do throwError "another value: {a}"
  closeMainGoal `stepwise h

open Lean Elab Tactic in
/-- `stepwise`, on both sides of the wrap point where the program looks at a queue with one packet. -/
partial def stepwiseCut (ls : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let cut ← IO.mkRef none
  let before ← saveState
  tryCatchRuntimeEx (stepwise ls cut) fun e => do
    let some t ← cut.get | throw e
    before.restore
    withMainContext (bothWays t fun facts => stepwiseCut (ls ++ facts))

set_option hygiene false in
/-- What each table of the image `compiled` of the open namespace is. The image itself stays folded: the state has it. -/
macro "image_tables_at " stop:term:max : command => `(
theorem stop_is : compiled.stop_time_ns = $stop := rfl
theorem nodes_is : compiled.nodes = vec nodes := rfl
theorem hosts_is : compiled.host_states = vec hosts := rfl
theorem switches_is : compiled.switch_states = vec switches := rfl
theorem flows_is : compiled.flows = vec flows := rfl
theorem packets_is : compiled.initial_packets = vec packets := rfl
theorem links_is : compiled.links = vec links := rfl
theorem channels_is : compiled.channels = vec channels := rfl
theorem events_is : compiled.initial_events = vec events := rfl
theorem spray_is : compiled.spray = none := rfl
theorem joins_is : compiled.stage_joins = vec [] := rfl
theorem streams_is : compiled.stage_streams = slice [] := rfl)

macro "image_tables" : command => `(image_tables_at 100000#u64)

/-- The names of `image_tables`, and of the lists. -/
def tables : Array Lean.Name := #[`stop_is, `nodes_is, `hosts_is, `switches_is, `flows_is, `packets_is, `links_is, `channels_is,
  `events_is, `spray_is, `joins_is, `streams_is, `nodes, `hosts, `switches, `flows, `packets, `links, `channels, `events]

open Lean Elab Command Term Tactic Meta in
/-- `evaluation f := e using [ls]` runs the extracted program `e`. It defines `f` as the value that `e` returns, and
    proves `f_eq : e = ok f`. -/
elab "evaluation " f:ident " := " e:term " using " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : command => liftTermElabM do
  let e ← instantiateMVars (← elabTermAndSynthesize e none)
  let ty ← whnfR (← inferType e)
  let some α := ty.getAppArgs[0]? | throwError "not a program"
  let value ← mkFreshExprMVar (some α)
  let ok' (v : Expr) := mkApp2 (mkConst ``Aeneas.Std.Result.ok ty.getAppFn.constLevels!) α v
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq e (ok' value))
  let own ← tables.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let rest ← Tactic.run goal.mvarId! (tryCatchRuntimeEx (stepwiseCut (own ++ ls.getElems)) fun e => do
    trace[Meta.Tactic.simp] "{f.getId}: {e.toMessageData}"
    finish (own ++ ls.getElems))
  unless rest.isEmpty do throwError "{rest}"
  let v ← instantiateMVars value
  if v.hasExprMVar then throwError "the value has a hole{indentExpr v}"
  let value' := (← getCurrNamespace) ++ f.getId
  addDecl (.defnDecl (mkDefinitionValEx value' [] α v .abbrev .safe [value']))
  enableRealizationsForConst value'
  let equation := value'.appendAfter "_eq"
  addDecl (.thmDecl (TheoremVal.mk (ConstantVal.mk equation [] (← mkEq e (ok' (mkConst value')))) (← instantiateMVars goal) [equation]))
  trace[Meta.Tactic.simp] "{f.getId} is{indentExpr v}"

open Lean Elab Command Term Meta in
/-- `literal f := e` defines `f` as the term that `e` reduces to: a part of a value that `evaluation` gave. -/
elab "literal " f:ident " := " e:term : command => liftTermElabM do
  let env ← getEnv
  let here (n : Name) := (env.getModuleIdxFor? n).isNone
  let v ← whnfR (← deltaExpand (← instantiateMVars (← elabTermAndSynthesize e none)) here)
  let value' := (← getCurrNamespace) ++ f.getId
  addDecl (.defnDecl (mkDefinitionValEx value' [] (← inferType v) v .abbrev .safe [value']))
  enableRealizationsForConst value'

end DispatchProof.Accept
