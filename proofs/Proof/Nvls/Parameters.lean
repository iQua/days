import Proof.Nvls.Volume
import Proof.Collective.DependencySpec

/-! The order in the dependency table fixes the ordinal of every head.
The rate and latency affect the timer, never the keys of a completion. -/

namespace NvlsCompiler

open NvlsSpec DependencySpec

def parameters (p : Profile) (a : Rail) : List Nat :=
  a.width :: p.chunk :: p.reduceNs :: p.heads

theorem nvlsProfile_eq {p : Profile} {a : Rail} {C : CollectiveSpec.Collective}
    (n : C.n = p.ranks) (t : C.total = p.total) (ps : C.pairs = parameters p a) :
    nvlsProfile C = p ∧ nvlsWidth C = a.width := by
  rw [nvlsProfile, nvlsWidth, ps, n, t]
  exact ⟨rfl,rfl⟩

end NvlsCompiler
