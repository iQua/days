import Proof.Pfc.SwitchCandidates
import Proof.Pfc.SwitchAccounting
import Proof.Pfc.ThresholdLink

/-! Read and write the physical monitor at the packet's incoming
link. Absence does not silently select a default port. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole

abbrev Meters := Slice PfcIngressState

def address (ms : Meters) (incoming : Option LinkId) : Option Nat :=
  controlled (incoming.map UScalar.val) (ms.val.map fun i => i.controlled_link.val)

def lookup (ms : Meters) (incoming : Option LinkId) : Option PfcIngressState :=
  (address ms incoming).bind fun i => ms.val[i]?

def replaced (ms : Meters) (incoming : Option LinkId) (value : Option PfcIngressState) :
    List PfcIngressState :=
  match address ms incoming, value with
  | some i, some x => ms.val.set i x
  | _, _ => ms.val

private theorem locate_from (ms : Meters) (link : LinkId) (i : Usize)
    (bound : i.val ≤ ms.val.length) :
    ∃ out, pfc.egress.locate_loop ms link i = ok out ∧
      out.map UScalar.val = (controlled (some link.val)
        ((ms.val.drop i.val).map fun x => x.controlled_link.val)).map (i.val + ·) := by
  rw [pfc.egress.locate_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    have last : i.val = ms.val.length := by omega
    exact ⟨_, rfl, by simp [last, controlled]⟩
  case isTrue =>
    rename_i hi
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
      bind_ok, List.drop_eq_getElem_cons hi, List.map_cons, controlled, List.findIdx?_cons]
    by_cases same : ms.val[i.val].controlled_link = link
    · exact ⟨some i, by simp [same], by simp [same]⟩
    have diff : link.val ≠ ms.val[i.val].controlled_link.val :=
      fun h => same (UScalar.eq_of_val_eq h.symm)
    obtain ⟨j, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at step
    obtain ⟨out, call, result⟩ := locate_from ms link j (by omega)
    refine ⟨out, by simp [same, add, call], ?_⟩
    simp [result, step, controlled, diff, Option.map_map, Function.comp_def,
      Nat.add_assoc, Nat.add_comm 1]
termination_by ms.val.length - i.val
decreasing_by omega

private theorem absent (ms : Meters) : address ms none = none := by
  apply List.findIdx?_eq_none_iff.mpr
  simp

theorem located {ms : Meters} {incoming : Option LinkId} {i : Nat}
    (chosen : address ms incoming = some i) :
    ∃ h : i < ms.val.length, incoming = some ms.val[i].controlled_link := by
  obtain ⟨h, test, _⟩ := List.findIdx?_eq_some_iff_getElem.mp chosen
  refine ⟨by simpa using h, ?_⟩
  simp only [beq_iff_eq, List.getElem_map] at test
  cases incoming with
  | none => contradiction
  | some actual =>
    exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj test))

theorem lookup_link {ms : Meters} {incoming : Option LinkId} {x : PfcIngressState}
    (h : x ∈ lookup ms incoming) : x ∈ ms.val ∧ incoming = some x.controlled_link := by
  unfold lookup at h
  cases e : address ms incoming with
  | none => simp [e] at h
  | some i =>
    obtain ⟨bound, link⟩ := located e
    have same : ms.val[i] = x := by simpa [e, List.getElem?_eq_getElem bound] using h
    subst x
    exact ⟨List.getElem_mem bound, link⟩

/-- The generated backward function leaves every other slot untouched.
Returning the original monitor is exactly the identity, including on
a disabled class, veto or absent ingress. -/
theorem monitor_refines (ms : Meters) (incoming : Option LinkId) :
    ∃ back, pfc.egress.monitor ms incoming = ok (lookup ms incoming, back) ∧
      back (lookup ms incoming) = ms ∧
      ∀ value, (back value).val = replaced ms incoming value := by
  cases incoming with
  | none =>
    exact ⟨fun _ => ms, by simp [pfc.egress.monitor, lookup, absent], rfl,
      fun value => by simp [replaced, absent]⟩
  | some link =>
    obtain ⟨out, call, eq⟩ := locate_from ms link 0#usize (by simp)
    have chosen : address ms (some link) = out.map UScalar.val := by
      simpa [address] using eq.symm
    simp only [pfc.egress.monitor, pfc.egress.locate, call, bind_ok, lookup, chosen]
    cases out with
    | none => exact ⟨_, rfl, rfl, fun value => by simp [replaced, chosen]⟩
    | some i =>
      obtain ⟨h, _⟩ := located (ms := ms) (incoming := some link) (i := i.val) chosen
      obtain ⟨⟨x, put⟩, run, rfl, rfl⟩ := Protocols.success (Slice.index_mut_usize_spec ms i h)
      simp only [run, bind_ok, uncurry, Option.map_some, Option.bind,
        List.getElem?_eq_getElem h]
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [Slice.eq_iff]
        simp [Slice.set_val_eq]
      · intro value
        cases value <;> simp [replaced, chosen, Slice.set_val_eq]

end PfcControl.Switch
