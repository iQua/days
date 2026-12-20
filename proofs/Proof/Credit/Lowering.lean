import Proof.Credit.Spec
import Proof.Rail.Funs
import Proof.Words

/-! Lowering of a credited link mode: the grant settings, the fabric
class, and the monitor pairs each route and its used feedback path
declare. The compile-time up/down route test is only a producer-side
restriction. Admission relies on the validator's dependency check. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustRail CreditSpec

/-- A configured grant is lowered exactly when it is valid. The batch
threshold defaults to one unit. -/
theorem settings_refines (n q : U64) (m : Option U64) :
    let threshold := (m.map UScalar.val).getD 1
    ∃ r, scenario.compile.credit.settings n q m = ok r ∧
      (Grant.valid ⟨n.val, q.val⟩ threshold ↔ ∃ l, r = .Ok l) ∧
      ∀ l, r = .Ok l → l.initial_credits = n ∧ l.unit_bytes = q ∧ l.coalesce_units.val = threshold := by
  intro threshold
  have unwrap : core.option.Option.unwrap_or m 1#u64 = m.getD 1#u64 := by cases m <;> rfl
  have value : (m.getD 1#u64).val = threshold := by cases m <;> rfl
  generalize m.getD 1#u64 = c at unwrap value
  simp only [scenario.compile.credit.settings, lift, unwrap, bind_ok, UScalar.eq_equiv,
    gt_iff_lt, UScalar.lt_equiv, show (0#u64).val = 0 from rfl]
  split_ifs with h1 h2 h3 h4
  all_goals refine ⟨_, rfl, ?_, ?_⟩
  all_goals simp_all [Grant.valid, Nat.pos_iff_ne_zero]

/-- Single-node fabrics and the tiered built-in fabrics are accepted.
A custom fabric must be a forest. Torus and dragonfly are refused. -/
theorem topology_refines {T : Type} (count : core.ops.function.FnOnce T Unit Usize) (ctx : T)
    (profile : topos.build.TopologyProfile) (nodes edges components : Usize)
    (counted : count.call_once ctx () = ok components)
    (room : edges.val + components.val ≤ Usize.max) :
    let tiered := match profile with | .FatTree .. | .Rail _ => true | _ => false
    let custom := match profile with | .Custom => true | _ => false
    ∃ b, scenario.compile.credit.topology count profile nodes edges ctx = ok b ∧
      (b = true ↔ topology nodes.val edges.val components.val tiered custom) := by
  intro tiered custom
  obtain ⟨sum, add, val⟩ := Protocols.success (Usize.add_spec (x := edges) (y := components) room)
  replace val : sum.val = edges.val + components.val := val
  by_cases small : nodes.val ≤ 1
  · exact ⟨true, by simp [scenario.compile.credit.topology, UScalar.le_equiv, small],
      by simp [topology, small]⟩
  · cases profile <;>
      simp [scenario.compile.credit.topology, UScalar.le_equiv, small, topology, tiered, custom,
        counted, add, UScalar.eq_equiv, val]

/-- The ordered pair insertions requested by one route. -/
def Adds {L N T : Type} (add : core.ops.function.FnMut T (L × N) Unit) :
    T → List (L × N) → T → Prop
  | ctx, [], out => out = ctx
  | ctx, p :: ps, out => ∃ mid, add.call_mut ctx p = ok ((), mid) ∧ Adds add mid ps out

theorem Adds.append {L N T : Type} {add : core.ops.function.FnMut T (L × N) Unit}
    {a b c : T} {xs ys : List (L × N)} (first : Adds add a xs b) (second : Adds add b ys c) :
    Adds add a (xs ++ ys) c := by
  induction xs generalizing a with
  | nil => cases first; exact second
  | cons p ps ih =>
    obtain ⟨mid, call, rest⟩ := first
    exact ⟨mid, call, ih rest⟩

/-- `CreditSpec.monitors` over the owners the caller reads. -/
def pairs {L N : Type} (route : List L) (owner : L → N) (isSwitch : L → Bool) :
    List (L × N) :=
  (route.zip route.tail).filterMap fun (first, second) =>
    if isSwitch second then some (first, owner second) else none

theorem pairs_spec {L : Type} (id : L → Nat) (route : List L) (owner : L → Nat)
    (isSwitch : L → Bool) (source : Nat → Nat) (switchAt : Nat → Bool)
    (hs : ∀ l, source (id l) = owner l) (hw : ∀ l, switchAt (owner l) = isSwitch l) :
    (pairs route owner isSwitch).map (fun (l, n) => (id l, n)) =
      monitors (route.map id) source switchAt := by
  unfold pairs monitors
  rw [← List.map_tail, List.zip_map, List.filterMap_map, List.map_filterMap]
  congr 1
  funext x
  obtain ⟨a, b⟩ := x
  simp only [Function.comp_apply, Prod.map_apply, hs, hw]
  split <;> simp

variable {L N T2 T3 : Type} {source : core.ops.function.Fn T2 L (N × Bool)}
  {add : core.ops.function.FnMut T3 (L × N) Unit}

private theorem pairs_loop (s : T2) (owner : L → N) (isSwitch : L → Bool)
    (reads : ∀ l, source.call s l = ok (owner l, isSwitch l))
    (route : Slice L) (i : Usize) (lo : 1 ≤ i.val) (ctx out : T3)
    (adds : Adds add ctx (pairs (route.val.drop (i.val - 1)) owner isSwitch) out) :
    scenario.compile.credit.pairs_loop source add route s ctx i = ok out := by
  induction h : route.val.length + 1 - i.val generalizing i ctx with
  | zero =>
    rw [scenario.compile.credit.pairs_loop.eq_def]
    have stop : ¬ i.val < route.val.length := by omega
    have empty : pairs (route.val.drop (i.val - 1)) owner isSwitch = [] := by
      unfold pairs
      cases e : route.val.drop (i.val - 1) with
      | nil => rfl
      | cons x xs =>
        have : (route.val.drop (i.val - 1)).length ≤ 1 := by simp; omega
        rw [e] at this
        cases xs <;> simp_all
    rw [empty] at adds
    simp [UScalar.lt_equiv, stop, adds.symm, Adds] at adds ⊢
  | succ k ih =>
    rw [scenario.compile.credit.pairs_loop.eq_def]
    by_cases stop : i.val < route.val.length
    · have hb : i.val - 1 < route.val.length := by omega
      obtain ⟨i', inc, ival⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      replace ival : i'.val = i.val + 1 := ival
      have getI : Slice.index_usize route i = ok (route.val[i.val]'stop) := by
        simp [Slice.index_usize, List.getElem?_eq_getElem stop]
      have d1 : route.val.drop (i.val - 1) = route.val[i.val - 1]'hb :: route.val[i.val]'stop ::
          route.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hb]
        congr 1
        rw [show i.val - 1 + 1 = i.val by omega, List.drop_eq_getElem_cons stop]
      have d2 : route.val.drop (i'.val - 1) = route.val[i.val]'stop :: route.val.drop (i.val + 1) := by
        rw [ival, Nat.add_sub_cancel, List.drop_eq_getElem_cons stop]
      have step : pairs (route.val.drop (i.val - 1)) owner isSwitch =
          (if isSwitch (route.val[i.val]'stop) then
            [(route.val[i.val - 1]'hb, owner (route.val[i.val]'stop))] else []) ++
          pairs (route.val.drop (i'.val - 1)) owner isSwitch := by
        rw [d1, d2]
        unfold pairs
        simp only [List.tail_cons, List.zip_cons_cons, List.filterMap_cons]
        cases isSwitch (route.val[i.val]'stop) <;> simp
      rw [step] at adds
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, stop, ↓reduceIte, getI, bind_ok,
        reads]
      cases hsw : isSwitch (route.val[i.val]'stop) with
      | false =>
        simp only [hsw, Bool.false_eq_true, ↓reduceIte, List.nil_append] at adds ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok, uncurry]
        exact ih i' (by omega) ctx adds (by omega)
      | true =>
        simp only [hsw, ↓reduceIte, List.singleton_append] at adds ⊢
        obtain ⟨mid, call, rest⟩ := adds
        obtain ⟨j, sub, jval, _⟩ := Protocols.success (Usize.sub_spec (x := i) (y := 1#usize) lo)
        replace jval : j.val = i.val - 1 := jval
        have getJ : Slice.index_usize route j = ok (route.val[i.val - 1]'hb) := by
          simp [Slice.index_usize, jval, List.getElem?_eq_getElem hb]
        simp only [↓reduceIte, sub, bind_ok, getJ, call, uncurry, inc]
        exact ih i' (by omega) mid rest (by omega)
    · have empty : pairs (route.val.drop (i.val - 1)) owner isSwitch = [] := by
        unfold pairs
        cases e : route.val.drop (i.val - 1) with
        | nil => rfl
        | cons x xs =>
          have : (route.val.drop (i.val - 1)).length ≤ 1 := by simp; omega
          rw [e] at this
          cases xs <;> simp_all
      rw [empty] at adds
      simp [UScalar.lt_equiv, stop]
      exact adds.symm

/-- The caller's ordered set receives the data route's pairs, then the
reverse route's pairs when the flow uses feedback. -/
theorem monitors_refines (copy : core.marker.Copy L) (s : T2) (owner : L → N)
    (isSwitch : L → Bool) (reads : ∀ l, source.call s l = ok (owner l, isSwitch l))
    (route reverse : Slice L) (feedback : Bool) (ctx out : T3)
    (adds : Adds add ctx (pairs route.val owner isSwitch ++
      (if feedback then pairs reverse.val owner isSwitch else [])) out) :
    scenario.compile.credit.monitors copy source add route reverse feedback s ctx = ok out := by
  have whole : ∀ (r : Slice L) (a b : T3), Adds add a (pairs r.val owner isSwitch) b →
      scenario.compile.credit.pairs copy source add r s a = ok b := fun r a b h =>
    pairs_loop s owner isSwitch reads r 1#usize (by decide) a b (by simpa using h)
  obtain ⟨mid, first, second⟩ : ∃ mid, Adds add ctx (pairs route.val owner isSwitch) mid ∧
      Adds add mid (if feedback then pairs reverse.val owner isSwitch else []) out := by
    clear whole
    generalize pairs route.val owner isSwitch = xs at adds
    induction xs generalizing ctx with
    | nil => exact ⟨ctx, rfl, adds⟩
    | cons p ps ih =>
      obtain ⟨m, call, rest⟩ := adds
      obtain ⟨mid, a, b⟩ := ih m rest
      exact ⟨mid, ⟨m, call, a⟩, b⟩
  simp only [scenario.compile.credit.monitors, whole route ctx mid first, bind_ok]
  cases feedback with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases second; rfl
  | true => simp only [↓reduceIte]; exact whole reverse mid out second

end CreditProof
