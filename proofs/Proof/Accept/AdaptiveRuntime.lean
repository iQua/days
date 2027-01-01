import Proof.Accept.AdaptiveSpec
import Proof.Adaptive.Search

/-! # Restoring the switch vector and its projection to a worker -/

namespace AdaptiveProof.Initial

open Aeneas Aeneas.Std Result RustTime
open StoreProof (returned)

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

private theorem advance {i j : Usize} (run : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have add := UScalar.add_equiv i 1#usize
  rw [run] at add
  simpa using add.2.1

private theorem scalar_loop {plan packets i flows rows ps}
    (run : scalar.SprayRuntime.for_scalar_loop plan packets i = ok (flows, rows, ps)) :
    rows = plan.switches := by
  rw [scalar.SprayRuntime.for_scalar_loop.eq_def] at run
  by_cases more : i < alloc.vec.Vec.len plan.packet_choices
  · simp only [more, ↓reduceIte] at run
    have inside : i.val < plan.packet_choices.val.length := more
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨⟨_, _⟩, _, run⟩ := returned run
    obtain ⟨j, step, run⟩ := returned run
    have next := advance step
    exact scalar_loop run
  · simp only [more, ↓reduceIte] at run
    cases same run; rfl
termination_by plan.packet_choices.val.length - i.val

private theorem local_loop {plan resident packets i cfg f flows choices rows ps}
    (run : scalar.SprayRuntime.for_local_loop plan resident packets i =
      ok (cfg, f, flows, choices, rows, ps)) : rows = plan.switches := by
  rw [scalar.SprayRuntime.for_local_loop.eq_def] at run
  by_cases more : i < alloc.vec.Vec.len plan.packet_choices
  · simp only [more, ↓reduceIte] at run
    have inside : i.val < plan.packet_choices.val.length := more
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨j, step, run⟩ := returned run
    have next := advance step
    exact local_loop run
  · simp only [more, ↓reduceIte] at run
    cases same run; rfl
termination_by plan.packet_choices.val.length - i.val

private theorem copy_rows (v : alloc.vec.Vec adaptive.AdaptiveState) :
    alloc.vec.CloneVec.clone adaptive.AdaptiveState.Insts.CoreCloneClone v = ok v := by
  have copy (s : Slice adaptive.AdaptiveState) :
      Slice.clone adaptive.AdaptiveState.Insts.CoreCloneClone.clone s = ok s := by
    obtain ⟨y, run, eq⟩ := Protocols.success (Slice.clone_spec
      (clone := adaptive.AdaptiveState.Insts.CoreCloneClone.clone) (s := s) fun _ _ => rfl)
    rw [run, eq]
  simp [alloc.vec.CloneVec.clone, copy]

private theorem own {plan : spray.SprayImage} {n : image.NodeDescriptor} {st v}
    (run : scalar.own_memory plan n = ok v) (role : n.kind = .Switch)
    (row : plan.switches.val[n.state_slot.val]? = some st) : v.val = [st] := by
  have hit : plan.switches.val[(UScalar.cast .Usize n.state_slot).val]? = some st := by
    rwa [SprayProof.u32_to_usize_val]
  have inside : UScalar.cast .Usize n.state_slot < alloc.vec.Vec.len plan.switches :=
    (List.getElem?_eq_some_iff.mp hit).1
  simp only [scalar.own_memory, lift, bind_ok, role, inside, ↓reduceIte, readVec hit] at run
  cases same run
  simp [alloc.slice.Slice.into_vec, Array.to_slice, alloc.vec.Vec.val]

theorem load_rows : LoadRowsClaim := by
  constructor
  · intro plan runtime run
    unfold scalar.SprayRuntime.for_scalar at run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨⟨flows, rows, packets⟩, scan, run⟩ := returned run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨copy, clone, run⟩ := returned run
    cases same run
    exact (same (clone.symm.trans (copy_rows rows))).trans (scalar_loop scan)
  · intro im plan n resident runtime st run role row
    unfold scalar.SprayRuntime.for_local at run
    obtain ⟨_, _, run⟩ := returned run
    obtain ⟨⟨cfg, fabric, flows, choices, rows, packets⟩, scan, run⟩ := returned run
    have eq := local_loop scan
    simp only [uncurry_apply_pair, role, bind_ok, eq] at run
    obtain ⟨v, read, run⟩ := returned run
    cases same run
    exact own read rfl row

end AdaptiveProof.Initial
