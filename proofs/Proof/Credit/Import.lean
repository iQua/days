import Proof.Credit.Conservation
import Proof.Credit.Occupancy
import Proof.Pfc.ValidatedCommand

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate.credit
open PfcControl.Validated (notes one_delivery bound)
open CreditSpec

theorem frame_iff (size : U64) (h : CreditReturnHeader) :
    frame size h = ok (.Ok ()) ↔ size.val = frameBytes ∧ 0 < h.credits.val := by
  simp only [frame, bne_iff_ne, ne_eq, UScalar.eq_equiv, frameBytes, CREDIT_RETURN_FRAME_BYTES,
    show (64#u64).val = 64 from rfl, show (0#u64).val = 0 from rfl]
  split_ifs <;> simp_all; omega

abbrev Reverse (T : Type) := core.ops.function.Fn T (NodeId × NodeId × LinkId) (Option U32)
abbrev Counter (T : Type) := core.ops.function.FnMut T U32 Unit

section
variable {T S : Type} {lookup : Reverse T} {increment : Counter S} {lanes : T}
  {fromNode toNode : NodeId} {h : CreditReturnHeader} {r z : U128} {a b : S}

theorem undeclared
    (miss : lookup.call lanes (fromNode, toNode, h.controlled_link) = ok none) :
    returned lookup increment fromNode toNode h lanes r a = ok (false, r, a) := by
  simp [returned, miss]

/-- The lookup must use both endpoints and the header's link. The
sequence bound gets one increment at precisely the selected channel. -/
theorem imported
    (run : returned lookup increment fromNode toNode h lanes r a = ok (true, z, b)) :
    (∃ index, lookup.call lanes (fromNode, toNode, h.controlled_link) = ok (some index) ∧
      increment.call_mut a index = ok ((), b)) ∧ z.val = r.val + h.credits.val := by
  unfold returned at run
  obtain ⟨idx, get, run⟩ := bound run
  cases idx with
  | none => simp at run
  | some index =>
    simp only [lift, bind_ok] at run
    obtain ⟨v, add, run⟩ := bound run
    obtain ⟨⟨_,b'⟩, inc, run⟩ := bound run
    simp only [uncurry, ok.injEq, Prod.mk.injEq, true_and] at run
    obtain ⟨rfl, rfl⟩ := run
    have spec := UScalar.add_equiv r (wide h.credits)
    rw [show r + wide h.credits = ok v from add] at spec
    exact ⟨⟨index, get, inc⟩, by simpa using spec.2.1⟩

theorem valid_import {events : List Event} {size : U64} {seen : validate.control.Origin}
    (fold : notes events .Absent = ok seen) (check : seen.unique = ok (some fromNode))
    (body : frame size h = ok (.Ok ()))
    (run : returned lookup increment fromNode toNode h lanes r a = ok (true, z, b)) :
    ∃ index, lookup.call lanes (fromNode, toNode, h.controlled_link) = ok (some index) ∧
      validFrame size.val h.credits.val events.length (some index).isSome := by
  obtain ⟨_, rfl, _⟩ := one_delivery fold check
  obtain ⟨⟨index, found, _⟩, _⟩ := imported run
  exact ⟨index, found, (frame_iff ..).mp body |>.1, (frame_iff ..).mp body |>.2, rfl, rfl⟩

end

variable {T S : Type}

/-- Project the event scan onto one link's accumulator. Intervening
updates of other counters need not commute. -/
inductive Returned (lookup : Reverse T) (increment : Counter S) (lanes : T) (link : LinkId) :
    U128 → List CreditReturnHeader → U128 → Prop where
  | nil (r) : Returned lookup increment lanes link r [] r
  | cons {r x z} {h : CreditReturnHeader} {hs fromNode toNode a b} : h.controlled_link = link →
      returned lookup increment fromNode toNode h lanes r a = ok (true, x, b) →
      Returned lookup increment lanes link x hs z →
      Returned lookup increment lanes link r (h :: hs) z

variable {lookup : Reverse T} {increment : Counter S} {lanes : T} {r z : U128}

theorem return_sum {link : LinkId} {hs : List CreditReturnHeader}
    (run : Returned lookup increment lanes link r hs z) :
    z.val = r.val + (hs.map fun header => header.credits.val).sum := by
  induction run with
  | nil => simp
  | cons _ step _ ih =>
    have := (imported step).2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The three raw scans start at zero. This is an equality of all five
components, per directed link, with any number of downstream owners. -/
theorem checkpoint_iff {link : LinkId} {hs : List CreditReturnHeader} {c : CreditEgressState}
    (q : 0 < c.unit_bytes.val) {sizes : List U64} {pools : List CreditIngressState} {d w : U128}
    (data : Forward c 0#u128 sizes d) (queues : Downstream 0#u128 pools w)
    (returns : Returned lookup increment lanes link 0#u128 hs r) :
    conservation c d w r = ok (.Ok ()) ↔
      (inventory c.unit_bytes.val c.available_credits.val (sizes.map UScalar.val)
        (pools.map pool) (hs.map fun header => header.credits.val)).conserved (grant c) := by
  rw [conservation_iff, forward_sum q data, downstream_sum queues, return_sum returns]
  simp only [inventory, grant, Ledger.conserved, Ledger.total, show (0#u128).val = 0 from rfl]
  omega

end CreditProof
