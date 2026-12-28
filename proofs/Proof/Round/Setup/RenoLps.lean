import Proof.Round.RenoStart
import Proof.Round.Setup.RenoShares
import Proof.Round.Setup.DealingCase

/-! # The processes of a concrete image

One worker gets all six slots with the shares of [RenoShares.lean](RenoShares.lean). Lean runs `build_owned_lps`, the part of the shipped loader that a worker calls: it calls `new_local` for each of the
six LPs. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open SetupProof (dealing together Given begun taken ended)

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-! ## One worker for six LPs -/

/-- The list that is dealt. -/
def six : alloc.vec.Vec (Usize × event.NodeId) := ⟨lit [(0#usize, 0#u64), (1#usize, 1#u64), (2#usize, 2#u64), (3#usize, 3#u64), (4#usize, 4#u64), (5#usize, 5#u64)]⟩

/-- `deal` gives all slots to the one worker. -/
theorem dealt_one (slots : alloc.vec.Vec (Usize × event.NodeId)) : cpu.start.deal dealing slots none 1#usize = ok ⟨lit [slots]⟩ := by
  have unowned : cpu.start.nothing_owned (Usize × event.NodeId) 1#usize = ok ⟨lit [⟨lit []⟩]⟩ := by evaluate [alloc.vec.Vec.with_capacity]
  unfold cpu.start.deal
  simp only [bind_ok, unowned, ite_true]
  exact LocalCase.run_bind (a := (⟨lit []⟩, fun l => ⟨lit [l]⟩)) (by ev []) rfl

theorem sole (w : Fin (1#usize : Usize).val) : w = ⟨0, by decide⟩ := by
  obtain ⟨w, h⟩ := w
  have h' : w < 1 := h
  exact Fin.ext (by simp; omega)

theorem starts_one {A : Type} (x : A) (w : Fin (1#usize : Usize).val) : (⟨lit [x]⟩ : alloc.vec.Vec A).val[w.val]? = some x := by
  rw [sole w]; exact (congrArg (·[0]?) (vlit [x] rfl)).trans rfl

/-- The LPs of all workers are those of the one worker. -/
theorem together_one (lps : alloc.vec.Vec (cpu.CpuLp L L)) : together (fun _ : Fin (1#usize : Usize).val => lps) = lps.val := by
  exact List.append_nil lps.val

/-- The worker gets each slot with its share. -/
def hand (shares : List (cpu.start.Share L L)) : alloc.vec.Vec (Usize × cpu.start.Share L L) := ⟨lit ([0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize].zip shares)⟩

theorem hands {shares : List (cpu.start.Share L L)} (all : shares.length = 6) : Given shares six.val (hand shares).val := by
  match shares, all with
  | [a, b, c, d, e, f], _ =>
    rw [six, vec_lit _ rfl, hand, vec_lit _ rfl]
    exact .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)))))

/-! ## The LPs -/

evaluation lps := okay (cpu.start.build_owned_lps heap timers compiled .Summary (hand shares.1.val)) using [okay, hand, shares, begun, taken, ended, List.zip_cons_cons, List.zip_nil_left, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]

theorem slots_are : SetupProof.Numbered compiled six.val := by
  unfold SetupProof.Numbered
  rw [six, vec_lit _ rfl, nodes_is, vec_val]; rfl

/-- The worker gets the shares that the coordinator collected. -/
theorem gives : Given shares.1.val six.val (hand shares.1.val).val := hands ((congrArg List.length (vec_lit _ rfl)).trans rfl)

end DispatchProof.Accept.Reno.Whole
