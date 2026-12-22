import Proof.Nvls.TimerRoles
import Proof.Nvls.Physical
import Proof.Nvls.ReadBack

/-! Charge and release checks for the live stripes. The activation log
anchors each stored deadline to its release. Reconstruct the last parent
from sends, receives and compute timers independently of that log. -/

namespace NvlsWitness

open Aeneas Aeneas.Std Result Protocols NvlsSpec
open NvlsProof (word64 word64_val)

def delay (e : Action) : Nat :=
  if e.isTimer then p.duration a e.index
  else service e - lane p a (e.source p) (e.target p)

def parentTime : Action → Nat
  | .send .. => 2000
  | .reduce j => gate p j 2000 fun e => launch e + service e
  | .deliver j _ => launch (.reduce j) + p.duration a j

theorem charges :
    NvlsProof.Accepted observed 37#u64 ∧
    observed.Charges 2400000000000#u64 37#u64 ∧
    observed.Wires 2400000000000#u64 50#u64 37#u64 :=
  NvlsProof.readmit observed_table observed_source (rate := 2400000000000#u64)
    (prop := 50#u64) rfl rfl

structure Clocks (x : Capture) (releases : List (Nat × Nat)) : Prop where
  cost : NvlsProof.Accepted observed 37#u64 ∧
    observed.Charges 2400000000000#u64 37#u64 ∧
    observed.Wires 2400000000000#u64 50#u64 37#u64
  roles : ∀ e ∈ p.actions, (x.rows[flowId p e]?.map fun r => (r.role,r.carrier)) =
    some (role p a e,carrier p a e)
  times : ∀ e ∈ p.actions, releases.lookup (flowId p e) = some (parentTime e) ∧
    parentTime e + delay e < 2^64 ∧
    RustNvls.validate.nvls.clock (word64 (launch e + delay e)) (word64 (delay e))
      (word64 (parentTime e)) true = ok true

theorem check_clocks : Clocks captured activations := by
  refine ⟨charges,by decide +kernel,?_⟩
  have expected : ∀ e ∈ p.actions, launch e = parentTime e ∧ launch e + delay e < 2^64 :=
    by decide +kernel
  intro e he
  obtain ⟨eq,room⟩ := expected e he
  rw [← eq]
  refine ⟨activation_times.2.1 e he,room,?_⟩
  rw [NvlsProof.clock_iff,word64_val room,word64_val (by omega : delay e < 2^64),
    word64_val (by omega : launch e < 2^64)]
  exact ⟨Nat.le_refl _, fun _ => rfl⟩

end NvlsWitness
