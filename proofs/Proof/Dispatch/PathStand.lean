import Proof.Dispatch.PathVia
import Proof.Dispatch.Walks
import Proof.Dispatch.Ways

/-! # Initial placement on a path that can still change

A queued packet must retain the link on which it waits. A packet in
flight must retain the preceding hop, but its destination may choose
a different link. We replay the placement reads on the corresponding
prefix of the path of the run. -/

namespace DispatchProof.Trip

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model Completion SwitchArm Route HostArm SprayProof

variable {net : Network} {x y : Path} {i : Nat} {step : Usize} {path : Slice event.LinkId}
  {node : event.NodeId} {u v : Option Path} {s : Scope}

def asSlice (x : Path) : Slice event.LinkId :=
  Slice.from (decodedLinks x) (by
    have := x.links.property
    unfold decodedLinks
    simp only [List.length_take]; scalar_tac)

theorem slice_links (x : Path) : (asSlice x).val = decodedLinks x := Slice.from_val ..

theorem Simple.read (simple : Simple net x) (is : path.val = decodedLinks x)
    (lt : step.val < path.val.length) :
    ∃ id l, Slice.index_usize path step = ok id ∧ validate.route.link_at net.links.deref id = ok (some l) ∧
      (sources net x)[step.val]? = some l.source.val := by
  obtain ⟨id, read, _⟩ := Protocols.success (Slice.index_usize_spec path step lt)
  have at' := slice_at read
  rw [is] at at'
  obtain ⟨l, pos, named⟩ := simple.linked id (List.mem_of_getElem? at')
  have looked := Wiring.link_read (links := net.links.deref) (by rw [Start.slice_val]; exact pos) named
  refine ⟨id, l, read, looked, ?_⟩
  simp only [sources, List.getElem?_map, at', Option.map_some, Route.link_at looked]

theorem Simple.leaving_loop (simple : Simple net x) (is : path.val = decodedLinks x)
    (at' : (sources net x)[step.val]? = some node.val) (n : Nat) :
    ∀ {j : Usize}, step.val - j.val = n → j.val ≤ step.val →
      validate.placement.leaving_loop net.links.deref path node j = ok (some step) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j size le
    have inside : step.val < path.val.length := by
      simpa only [is, sources, List.length_map] using (List.getElem?_eq_some_iff.mp at').1
    have low := Nat.lt_of_le_of_lt le inside
    have lt : j < Slice.len path := by simpa using low
    obtain ⟨id, l, read, link, src⟩ := simple.read is low
    unfold validate.placement.leaving_loop
    simp only [lt, ↓reduceIte, read, bind_ok, validate.placement.leaves, link,
      event.NodeId.Insts.CoreCmpPartialEqNodeId.eq]
    by_cases hit : l.source = node
    · rw [hit] at src
      have eq : j = step := UScalar.eq_of_val_eq ((index_at simple.distinct src).symm.trans (index_at simple.distinct at'))
      simp [hit, eq]
    · have ne : j ≠ step := by
        rintro rfl
        exact hit (UScalar.eq_of_val_eq (Option.some.inj (src.symm.trans at')))
      have different : j.val ≠ step.val := fun same => ne (UScalar.eq_of_val_eq same)
      have cap := path.property
      obtain ⟨next, run, advance⟩ := Protocols.success (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
      have val : next.val = j.val + 1 := by simpa using advance
      simp only [hit, decide_false, Bool.false_eq_true, ite_false, run, bind_ok]
      exact ih _ (by omega) rfl (by omega)

theorem Simple.leaving (simple : Simple net x) (is : path.val = decodedLinks x)
    (at' : (sources net x)[step.val]? = some node.val) :
    validate.placement.leaving net.links.deref path node = ok (some step) :=
  simple.leaving_loop is at' _ rfl (Nat.zero_le _)

theorem leaving_position (is : path.val = decodedLinks x)
    (run : validate.placement.leaving net.links.deref path node = ok (some step)) :
    (sources net x)[step.val]? = some node.val := by
  obtain ⟨id, l, here, look, src⟩ := Placed.leaving_loop _ rfl run
  rw [is] at here
  simp only [sources, List.getElem?_map, here, Option.map_some, Route.link_at look, src]

theorem Common.leaving (h : Common net s x y) (is : path.val = decodedLinks x)
    (run : validate.placement.leaving net.links.deref path node = ok (some step))
    (covers : s = .incoming node.val ∨ s = .outgoing node.val ∨ s = .origin ∧ step.val = 0) :
    validate.placement.leaving net.links.deref (asSlice y) node = ok (some step) := by
  have at' := leaving_position is run
  have idx := index_at h.left.distinct at'
  have le : step.val ≤ span net x s := by
    rcases covers with rfl | rfl | ⟨rfl, eq⟩ <;> simp [span, idx, *]
  have eq := congrArg (·[step.val]?) h.same.targets
  rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le le), List.getElem?_take_of_lt (Nat.lt_succ_of_le le)] at eq
  exact h.right.leaving (slice_links y) (eq.symm.trans at')

end DispatchProof.Trip
