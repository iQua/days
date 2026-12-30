import Proof.Rendezvous.Rewrite

/-! A successor can name several routed messages from different collectives
as well as untouched keys. All replacements go into one pair of lists.
A large intermediate byte total is legal even if it does not fit in u64. -/

namespace RendezvousProof.Successor

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open RustEndpoints.scenario.compile
open RustEndpoints.scenario.compile.rendezvous_join (Exit)
open CollectiveProof (PKeys SKey keysOf keys_push_spec)

abbrev Lookup := SKey → Option Exit

/-- Each hit is the exit from `exit_spec` for the corresponding exchange. -/
def Valid (find : Lookup) : Prop :=
  ∀ k x, find k = some x → ∃ c D i, ExitIs c D i x

def completion (find : Lookup) (pos : Positions) (k : SKey) : List SKey :=
  match find k with
  | none => [k]
  | some x => (atomsOf x.completion).map (address x.stamp pos)

def copies (find : Lookup) (pos : Positions) (k : SKey) : List SKey :=
  match find k with
  | none => []
  | some x => (ownPart x.delivery).map (address x.stamp pos)

def incoming (find : Lookup) (pos : Positions) (k : SKey) : List SKey :=
  match find k with
  | none => [k]
  | some x => (incomingPart x.delivery).map (address x.stamp pos)

def before (find : Lookup) (k : SKey) : Nat :=
  match find k with | none => 0 | some x => x.old_bytes.val

def after (find : Lookup) (k : SKey) : Nat :=
  match find k with | none => 0 | some x => x.new_bytes.val

theorem sends {find : Lookup} (valid : Valid find) (pos : Positions) (ks : List SKey)
    (start : PKeys) (room : (keysOf start).length + (ks.flatMap (completion find pos)).length <
      Usize.max) :
    ∃ out, ks.foldlM (fun l k => rendezvous_join.send l k (find k)) start = ok out ∧
      keysOf out = keysOf start ++ ks.flatMap (completion find pos) := by
  induction ks generalizing start with
  | nil => exact ⟨start, rfl, by simp⟩
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append] at room
    have step : ∃ next, rendezvous_join.send start k (find k) = ok next ∧
        keysOf next = keysOf start ++ completion find pos k := by
      unfold rendezvous_join.send completion
      cases hit : find k with
      | none =>
        simp only [completion, hit, List.length_singleton] at room
        exact keys_push_spec start k (by omega)
      | some x =>
        obtain ⟨_, _, _, exit⟩ := valid k x hit
        simp only [completion, hit, List.length_map] at room
        simp only [lift, bind_ok]
        exact append_routed x.stamp pos start x.completion exit.ack (by omega)
    obtain ⟨next, call, value⟩ := step
    obtain ⟨out, run, result⟩ := ih next (by rw [value, List.length_append]; omega)
    exact ⟨out, by simp only [List.foldlM_cons, call, bind_tc_ok, run],
      by rw [result, value, List.append_assoc, List.flatMap_cons]⟩

theorem receipt {find : Lookup} (valid : Valid find) (pos : Positions)
    (k : SKey) (total : U128) (l r : PKeys)
    (left : (keysOf l).length + (copies find pos k).length < Usize.max)
    (right : (keysOf r).length + (incoming find pos k).length < Usize.max)
    (old : before find k ≤ total.val)
    (fits : total.val - before find k + after find k ≤ U128.max) :
    ∃ t a b, rendezvous_join.receive l r total k (find k) = ok (t, a, b) ∧
      keysOf a = keysOf l ++ copies find pos k ∧
      keysOf b = keysOf r ++ incoming find pos k ∧
      t.val = total.val - before find k + after find k := by
  cases hit : find k with
  | none =>
    obtain ⟨out, push, value⟩ := keys_push_spec r k (by simpa [incoming, hit] using right)
    exact ⟨total, l, out, by simp only [rendezvous_join.receive, push, bind_ok],
      by simp [copies, hit], by simpa [incoming, hit] using value, by simp [before, after, hit]⟩
  | some x =>
    obtain ⟨_, _, _, exit⟩ := valid k x hit
    simp only [rendezvous_join.receive, hit, copies, incoming, before, after] at *
    refine receive_spec x pos l r total exit.receipt exit.consumes ?_ old fits
    cases mode : x.consumes with
    | true => simpa [ownPart, ← exit.consumes, mode] using left
    | false => simpa [incomingPart, ← exit.consumes, mode] using right

theorem receipts {find : Lookup} (valid : Valid find) (pos : Positions) (ks : List SKey)
    (total : U128) (l r : PKeys)
    (left : (keysOf l).length + (ks.flatMap (copies find pos)).length < Usize.max)
    (right : (keysOf r).length + (ks.flatMap (incoming find pos)).length < Usize.max)
    (old : (ks.map (before find)).sum ≤ total.val)
    (fits : total.val + (ks.map (after find)).sum ≤ U128.max) :
    ∃ t a b, ks.foldlM (fun (t, a, b) k =>
      rendezvous_join.receive a b t k (find k)) (total, l, r) = ok (t, a, b) ∧
      keysOf a = keysOf l ++ ks.flatMap (copies find pos) ∧
      keysOf b = keysOf r ++ ks.flatMap (incoming find pos) ∧
      t.val = total.val - (ks.map (before find)).sum + (ks.map (after find)).sum := by
  induction ks generalizing total l r with
  | nil => exact ⟨total, l, r, rfl, by simp⟩
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at left right old fits
    obtain ⟨t, a, b, step, own, wire, bytes⟩ :=
      receipt valid pos k total l r (by omega) (by omega) (by omega) (by omega)
    obtain ⟨u, x, y, call, hx, hy, hu⟩ := ih t a b (by rw [own, List.length_append]; omega)
      (by rw [wire, List.length_append]; omega) (by omega) (by omega)
    refine ⟨u, x, y, by simp only [List.foldlM_cons, step, bind_tc_ok, call], ?_, ?_, ?_⟩
    · rw [hx, own, List.append_assoc, List.flatMap_cons]
    · rw [hy, wire, List.append_assoc, List.flatMap_cons]
    · simp only [List.map_cons, List.sum_cons]; omega

private theorem after_bound (find : Lookup) (ks : List SKey) :
    (ks.map (after find)).sum ≤ ks.length * U64.max := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have size : after find k ≤ U64.max := by
      unfold after
      cases find k with
      | none => exact Nat.zero_le _
      | some x => rw [U64.max_eq]; exact U64.le_max x.new_bytes
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Even one maximum-sized receipt per key cannot overflow the accumulator. -/
theorem accumulator (find : Lookup) (keys : PKeys) (total : U64) :
    total.val + ((keysOf keys).map (after find)).sum ≤ U128.max := by
  have size : (keysOf keys).length ≤ U64.max := by
    cases keys with
    | None => decide
    | One k => change 1 ≤ U64.max; rw [U64.max_eq]; decide
    | Many v =>
      exact le_trans v.property (by
        cases System.Platform.numBits_eq <;>
          simp_all [Usize.max, U64.max, Usize.numBits, U64.numBits])
  exact le_trans (Nat.add_le_add (U64.le_max total)
    (le_trans (after_bound find (keysOf keys)) (Nat.mul_le_mul_right _ size)))
    (by rw [U64.max_eq, U128.max_eq]; decide)

def FitsTotal (t : U128) (n : Nat) : Prop :=
  let convert := rendezvous_join.narrow t
  (∃ v, convert = ok (.Ok v) ∧ v.val = n ∧ n < 2 ^ 64) ∨
    (convert = ok (.Err .Bytes) ∧ 2 ^ 64 ≤ n)

theorem narrow_spec (t : U128) : FitsTotal t t.val := by
  simp only [FitsTotal, rendezvous_join.narrow,
    RustEndpoints.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
    gt_iff_lt, UScalar.lt_equiv]
  rw [show (18446744073709551615#u128).val = 2 ^ 64 - 1 by rfl]
  split
  · exact .inr ⟨by simp only [bind_ok], by omega⟩
  · exact .inl ⟨UScalar.cast .U64 t, by simp only [lift, bind_ok], by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)], by omega⟩

/-- The two loops, including misses and the conversion after the last
replacement. Orders are those before resolving the keys to sorted flow IDs. -/
theorem replace_all {find : Lookup} (valid : Valid find) (pos : Positions)
    (l r : PKeys) (bytes : U64)
    (left : ((keysOf l).flatMap (completion find pos)).length +
      ((keysOf r).flatMap (copies find pos)).length < Usize.max)
    (right : ((keysOf r).flatMap (incoming find pos)).length < Usize.max)
    (included : ((keysOf r).map (before find)).sum ≤ bytes.val) :
    ∃ mid t a b,
      (keysOf l).foldlM (fun a k => rendezvous_join.send a k (find k)) .None = ok mid ∧
      (keysOf r).foldlM (fun (t, a, b) k => rendezvous_join.receive a b t k (find k))
        (UScalar.cast .U128 bytes, mid, .None) = ok (t, a, b) ∧
      keysOf a = (keysOf l).flatMap (completion find pos) ++
        (keysOf r).flatMap (copies find pos) ∧
      keysOf b = (keysOf r).flatMap (incoming find pos) ∧
      let final := bytes.val - ((keysOf r).map (before find)).sum +
        ((keysOf r).map (after find)).sum
      t.val = final ∧ FitsTotal t final := by
  obtain ⟨mid, ack, value⟩ := sends valid pos (keysOf l) .None
    (by rw [show keysOf .None = [] by rfl, List.length_nil, Nat.zero_add]; omega)
  rw [show keysOf .None = [] by rfl, List.nil_append] at value
  obtain ⟨t, a, b, run, ha, hb, ht⟩ := receipts valid pos (keysOf r) (UScalar.cast .U128 bytes)
    mid .None (by rw [value]; exact left) (by simpa [keysOf] using right)
    (by rw [widen]; exact included) (by rw [widen]; exact accumulator find r bytes)
  rw [widen] at ht
  exact ⟨mid, t, a, b, ack, run, by rw [ha, value],
    by simpa [keysOf] using hb, ht, ht ▸ narrow_spec t⟩

end RendezvousProof.Successor
