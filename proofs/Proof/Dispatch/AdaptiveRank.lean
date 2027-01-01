import Proof.Dispatch.AdaptiveDecision

/-! # Under Adaptive the packet's stored value is the rank in either direction -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion
open SprayProof (u32_to_usize_val)
open Start (leads)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {f : spray.SprayFlowState}

private theorem unlabelled {j : Nat} (found : plan.flows.val[j]? = some f) (i : Usize)
    (le : i.val ≤ j) (run : image.SimulationImage.has_plb_loop plan i = ok false) : f.plb = none := by
  have inside := Nat.lt_of_le_of_lt le (List.getElem?_eq_some_iff.mp found).1
  have lt : i < alloc.vec.Vec.len plan.flows := inside
  rw [image.SimulationImage.has_plb_loop.eq_def] at run
  simp only [lt, ↓reduceIte, readVec (v := plan.flows) (i := i) (List.getElem?_eq_getElem inside), bind_ok] at run
  cases label : plan.flows.val[i.val].plb with
  | some row => erw [label] at run; simp [core.option.Option.is_some] at run
  | none =>
    by_cases eq : i.val = j
    · have same := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans (by rw [eq]; exact found))
      rw [← same]; exact label
    obtain ⟨k, added, vk⟩ := StoreProof.succ_usize i (Nat.le_trans inside plan.flows.property)
    erw [label] at run
    simp only [core.option.Option.is_some, added, bind_ok] at run
    exact unlabelled found k (by omega) run
termination_by j - i.val

theorem plain (h : Initial.Passed im plan) (mem : f ∈ plan.flows.val) : f.plb = none := by
  obtain ⟨_, at'⟩ := List.mem_iff_getElem?.mp mem
  apply unlabelled at' 0#usize (Nat.zero_le _)
  have run := h.switches.1
  rw [image.SimulationImage.has_plb, h.present] at run
  exact run

theorem attached (charted : Charted plan) (mem : f ∈ plan.flows.val) (routed : usesPaths f = true)
    {d : image.PacketDescriptor} {leaf : U32}
    (last : plan.fabric.host_switch.val[(toSlot f (HostArm.forward d.kind)).val]? = some leaf) :
    (pair plan f d leaf).attached plan.fabric := by
  obtain ⟨hs, hd⟩ := charted.slots f mem routed
  obtain ⟨src, _⟩ := slot_bounds (HostArm.forward d.kind) hs hd
  exact ⟨by simp only [pair, List.getElem?_eq_getElem src, Option.getD_some], last⟩

private theorem ranked {fabric : SpraySpec.Fabric} {s d r : Nat} {xs}
    (path : fabric.switchPath s d r = some xs) : r < fabric.candidateCount s d := by
  cases fabric <;> simp only [SpraySpec.Fabric.switchPath, SpraySpec.Fabric.candidateCount] at path ⊢ <;>
    (repeat' split at path) <;> first | contradiction | simp_all

theorem leads_iff (h : Initial.Passed im plan) (woven : Woven im plan)
    (mem : f ∈ plan.flows.val) (routed : usesPaths f = true)
    {seed : U64} {r : U32} {data : Bool} {path : Trip.Path} :
    leads plan seed f r data = ok (some path) ↔
      spray.decode_path_links plan.fabric (fromSlot f data) (toSlot f data) r = ok (some path) := by
  obtain ⟨hs, hd⟩ := woven.charted.slots f mem routed
  have src : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length :=
    by rw [u32_to_usize_val]; exact hs
  have dst : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length :=
    by rw [u32_to_usize_val]; exact hd
  let a := plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]
  let b := plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val]
  obtain ⟨m, count, val⟩ := SprayProof.candidate_count_refines plan.fabric.kind plan.fabric.param_a
    plan.fabric.param_b a b woven.joined.wired.params_match
  have readA := readVec (v := plan.fabric.host_switch) (i := UScalar.cast .Usize f.src_slot) (List.getElem?_eq_getElem src)
  have readB := readVec (v := plan.fabric.host_switch) (i := UScalar.cast .Usize f.dst_slot) (List.getElem?_eq_getElem dst)
  have order := slots_for f data
  simp only [Bool.not_eq_true, Bool.decide_eq_false] at order
  simp only [leads, spray.SprayFlowState.path, plain h mem, lift, bind_ok, readA, readB,
    h.policy, spray.choice_to_rank]
  erw [count, bind_ok]
  by_cases small : r < m
  · simp only [small, ↓reduceIte, bind_ok, order, uncurry_apply_pair]
  simp only [small, ↓reduceIte, bind_ok, ok.injEq, reduceCtorEq, false_iff]
  intro run
  have valid : ∃ xs, (model plan.fabric).switchPath a.val b.val r.val = some xs := by
    obtain ⟨one, two⟩ := slot_bounds data hs hd
    obtain ⟨_, read, spec⟩ := SprayProof.decode_path_links_refines _ _ woven.joined.wired _ _ r one two
    cases same (run.symm.trans read)
    rw [SpraySpec.Fabric.routeLinks, Option.map_some] at spec
    obtain ⟨xs, eq, _⟩ := Option.map_eq_some_iff.mp spec.symm
    cases data
    · change (model plan.fabric).switchPath b.val a.val r.val = some xs at eq
      rw [SprayProof.switchPath_reverse] at eq
      obtain ⟨_, found, _⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨_, found⟩
    · exact ⟨xs, eq⟩
  obtain ⟨_, path⟩ := valid
  exact small (show r.val < m.val from by rw [val]; exact ranked path)

end DispatchProof.AdaptiveArm
