import Proof.QueuePark.Scan

namespace QueueParkProof

open Aeneas Aeneas.Std Result
open RustQueuePark.image

private theorem mem_collect (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (priority pos : Nat) (xs : List (FlowGeneratorState × Nat)) (acc out : List Nat)
    (done : xs.foldlM (collect im s p priority) acc = ok out) :
    pos ∈ out ↔ pos ∈ acc ∨ ∃ item ∈ xs, item.2 = pos ∧
      decision im s p item.1 item.2 = .ok (some priority) := by
  induction xs generalizing acc with
  | nil =>
    change ok acc = ok out at done
    simp at done
    simp [done]
  | cons hd tl ih =>
    rw [List.foldlM_cons, collect] at done
    cases h : decision im s p hd.1 hd.2 with
    | error err => simp [h] at done
    | ok slot =>
      cases slot with
      | none =>
        simp [h] at done
        simp [ih _ done, h]
      | some k =>
        simp [h] at done
        rw [ih _ done]
        by_cases same : k = priority
        · subst k
          simp [h, or_assoc, eq_comm]
        · simp [h, same]

/-- The class index contains a position precisely when the corresponding
    generator is active and blocked there. This also excludes all indices
    past the end of the host's generator vector. -/
theorem parked_iff (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (width : System.Platform.numBits = 64) (priority pos : Nat) (valid : priority < 8)
    (rows : Rows) (done : RustQueuePark.validate.expected_pause_parked im s p = ok rows) :
    pos ∈ contents rows priority ↔ ∃ g, s.generators.val[pos]? = some g ∧
      decision im s p g pos = .ok (some priority) := by
  have scan := expected_pause_parked_refines im s p width priority valid
  rw [done, bind_ok, expected] at scan
  rw [mem_collect im s p priority pos _ _ _ scan.symm]
  simp [List.mem_zipIdx_iff_getElem?, Prod.exists]

theorem parked_at_iff (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (width : System.Platform.numBits = 64) (priority pos : Nat) (valid : priority < 8)
    (rows : Rows) (done : RustQueuePark.validate.expected_pause_parked im s p = ok rows)
    (g : FlowGeneratorState) (found : s.generators.val[pos]? = some g) :
    pos ∈ contents rows priority ↔ decision im s p g pos = .ok (some priority) := by
  rw [parked_iff im s p width priority pos valid rows done]
  simp [found]

end QueueParkProof
