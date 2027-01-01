import Proof.Round.Adaptive.Coordinator
import Proof.Round.Adaptive.Checks
import Proof.Round.End.CaseSame

/-! # The two threads and their messages

The two batches returned to this worker contain the exact packet, path
and destination data it sent in the preceding rounds. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo wires desk leads okay_is sole lit_is)

namespace DispatchProof.Accept.Adaptive.Whole

noncomputable def heard : Worker.History L L := ⟨comes, took₄.2.2.out,
  [.Ready 0#usize (some 0#u64), .Round reply₀, .Round reply₁, .Finished report₀]⟩
noncomputable def led : Coordinator.History L L := ⟨done₁.2.2.told, replies⟩

theorem thread₀ {marks} (w : Fin (1#usize : Usize).val) :
    Worker.Thread (Accept.containers marks) solo false true wires (·.out) (·.said) (·.heard) 1#usize
      (number w) lps heard took₄.2.1 := by
  rw [sole w]
  exact ⟨false, began, least.2, some 0#u64, ⟨comes, [], [], []⟩, took₄.2.2, by
    rw [show lps.val = _ from vec_lit _ rfl]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> exact worker_ports accepts, okay_is began_eq, least_eq, rfl, rfl, rfl, works, rfl⟩

theorem thread₁ : Coordinator.Thread desk (·.told) (·.took) 1#usize (some 101#u64) 201#u128 led done₁.2.1 :=
  ⟨leads, ⟨replies, [], []⟩, done₁.2.2, lit_val _ rfl, lit_val _ rfl, lit_val _ rfl, rfl, lit_val _ rfl, rfl, rfl, leads_run, rfl⟩

theorem delivered : Delivered 1#usize (fun _ => heard) led where
  commands w := by rw [sole w]; exact ⟨[], rfl⟩
  batches w := by
    rw [sole w]
    exact ⟨[(⟨0, by decide⟩, toLeaf), (⟨0, by decide⟩, toSpines)], rfl, fun v => by rw [sole v]; exact ⟨[], rfl⟩⟩
  replies := ⟨replies.map fun a => (⟨0, by decide⟩, a), rfl, fun v => by rw [sole v]; exact ⟨[], rfl⟩⟩

theorem same_lps : done₁.2.1.lps = took₄.2.1.lps := lit_is _

end DispatchProof.Accept.Adaptive.Whole
