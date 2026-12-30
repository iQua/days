import Proof.Accept.SackRows
import Proof.Round.End.Sorts
import Proof.Sack.Receive

/-! # What `validate::sack` says about the rows of a receiver

`holds`: the check of a receiver returned `true`, so its two rings are a state of the specification (`SackProof.Holds`). -/

namespace DispatchProof.Accept.SackRows

open Aeneas Aeneas.Std Result RustTime SackProof SackSpec
open DispatchProof.Completion
open DispatchProof.Route (next_step)

/-! ## A receiver -/

private theorem read_run {r : Ring} (g : Ring.Good r) : ∀ (n : ℕ) (i : Usize) (v out : alloc.vec.Vec sack.Range), r.len.val - i.val = n →
    validate.sack.receiver_loop0 r v i = ok out → out.val.map pair = v.val.map pair ++ (Ring.view r).drop i.val := by
  intro n
  induction n with
  | zero =>
    intro i v out hn run
    have ge : ¬ i < r.len := by simpa [UScalar.lt_equiv] using by omega
    rw [validate.sack.receiver_loop0] at run
    simp only [sack.ring.RangeRing.impl.len, bind_ok, ge, ↓reduceIte] at run
    rw [List.drop_eq_nil_of_le (by simpa using by omega), same run, List.append_nil]
  | succ n ih =>
    intro i v out hn run
    have lt : i.val < r.len.val := by omega
    rw [validate.sack.receiver_loop0] at run
    simp only [sack.ring.RangeRing.impl.len, bind_ok, (UScalar.lt_equiv i r.len).mpr lt, ↓reduceIte] at run
    obtain ⟨x, get, xv⟩ := Ring.get_spec g i (by have := g.fits; omega)
    rw [get, bind_ok] at run
    obtain ⟨w, push, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have jv := next_step step
    have pushed : w.val = v.val ++ [x] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      split at push
      · cases same push; simp
      · simp at push
    rw [ih j w out (by omega) run, pushed, suffix r lt, ← xv, jv]
    simp

private theorem equal_run {r : Ring} (g : Ring.Good r) {v : alloc.vec.Vec sack.Range} (size : v.val.length = r.len.val) : ∀ (n : ℕ) (i : Usize), v.val.length - i.val = n →
    validate.sack.receiver_loop1 r v i = ok true → (v.val.drop i.val).map pair = (Ring.view r).drop i.val := by
  intro n
  induction n with
  | zero =>
    intro i hn _
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by simpa using by omega)]; rfl
  | succ n ih =>
    intro i hn run
    have lt : i.val < v.val.length := by omega
    have go : i < alloc.vec.Vec.len v := by simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] using lt
    rw [validate.sack.receiver_loop1] at run
    simp only [go, ↓reduceIte] at run
    obtain ⟨a, first, run⟩ := bound run
    obtain ⟨x, get, xv⟩ := Ring.get_spec g i (by have := g.fits; omega)
    rw [get, bind_ok] at run
    obtain ⟨b, test, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨j, step, run⟩ := bound run
      have jv := next_step step
      have eq : pair a = pair x := by
        simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, sack.Range.Insts.CoreCmpPartialEqRange.eq] at test
        split_ifs at test with h
        · have ends : a.end = x.end := by simpa using test
          simp only [pair, h, ends]
        · simp at test
      have at' : v.val[i.val] = a := by
        have := Start.vec_at first
        rw [List.getElem?_eq_getElem lt] at this; exact Option.some.inj this
      rw [List.drop_eq_getElem_cons lt, List.map_cons, show v.val[i.val] = a from at', eq, xv, suffix r (by omega), ← jv, ih j (by omega) run]

/-- **The rows of a receiver that pass the check** are a state of the specification: both rings have the same blocks, and all lie beyond the frontier. -/
theorem holds {row : sack.SackReceiver} {frontier total : U64} (run : validate.sack.receiver row frontier total = ok true) (room : total.val + 5 ≤ Usize.max) :
    Holds row frontier.val total.val ⟨frontier.val, Ring.view row.recent⟩ ∧ ∀ r ∈ Ring.view row.sorted, frontier.val < r.1 := by
  unfold validate.sack.receiver at run
  simp only [lift, bind_ok] at run
  obtain ⟨b, order, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  simp only [↓reduceIte] at run
  obtain ⟨b, valid, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  simp only [↓reduceIte, sack.ring.RangeRing.impl.len, bind_ok] at run
  obtain ⟨length, run⟩ := passed run
  have length : row.sorted.len = row.recent.len := UScalar.eq_of_val_eq (by simpa using length)
  obtain ⟨list, read, run⟩ := bound run
  obtain ⟨sorted, sort, run⟩ := bound run
  obtain ⟨good, within⟩ := ranges order
  have good' := ring_valid valid
  have listed : list.val.map pair = Ring.view row.recent := by
    have := read_run good' _ 0#usize _ list rfl read
    rwa [show (alloc.vec.Vec.with_capacity sack.Range row.recent.len).val = [] from by simp [alloc.vec.Vec.with_capacity], List.map_nil, List.nil_append,
      show (0#usize).val = 0 from rfl, List.drop_zero] at this
  have perm : sorted.val.Perm list.val := by
    obtain ⟨t, sorts, perm, _⟩ := EndCode.by_key (key := validate.sack.receiver.closure.Insts.CoreOpsFunctionFnMutTupleShared1RangeU64) (ord := core.cmp.OrdU64)
      (f := ()) (k := fun r : sack.Range => r.start) (le := fun _ _ => True) (fun _ => rfl) (fun a b => ⟨_, rfl, fun _ => trivial, fun _ => trivial⟩) (fun _ _ => trivial) _
    cases same (sort.symm.trans sorts)
    exact perm
  have count : sorted.val.length = row.sorted.len.val := by
    rw [perm.length_eq, length, ← Ring.view_length, ← listed]; simp
  have equal := equal_run good count _ 0#usize rfl run
  have low : ∀ r ∈ Ring.view row.sorted, frontier.val < r.1 := fun r mem => by
    have a := within.low r mem
    have b := within.sep.2 r mem
    have c := within.high r mem
    rw [sat_add_val] at a
    have : total.val < 2 ^ 64 := by scalar_tac
    simp only [TcpSpec.sat, TcpSpec.word, show (1#u64).val = 1 from rfl] at a
    omega
  refine ⟨⟨good, good', rfl, ?_, ⟨within.sep, fun _ _ => Nat.zero_le _, within.high⟩, rfl, room⟩, low⟩
  have equal : sorted.val.map pair = Ring.view row.sorted := by simpa [alloc.vec.Vec.val] using equal
  rw [← equal, ← listed]
  exact perm.map pair

end DispatchProof.Accept.SackRows
