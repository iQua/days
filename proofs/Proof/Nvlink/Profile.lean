import Proof.Rail.Admit
import Proof.Nvlink.Delay

/-! Every rail profile the shipped admission returns has a positive NVLink rate and server size,
so `Positive` holds for every admitted fabric. -/

namespace NvlinkProof

open Aeneas Aeneas.Std Result RustRail RailSpec RailProof

theorem positive_of_admission (c : topos.config.SpectrumXConfig) (token : Bool)
    (p : topos.rail.RailProfile)
    (h : topos.rail.RailProfile.admission c token = ok (.Ok p)) : Positive p := by
  obtain ⟨r, hr, agree⟩ := admission_refines c token
  rw [h] at hr
  simp only [ok.injEq] at hr
  subst hr
  simp only [Agrees] at agree
  split at agree
  · rename_i fb hf hpf
    have pe : p = fb := by simpa using hpf
    subst pe
    obtain ⟨adm, -, -, rate, -⟩ := agree
    refine ⟨?_, by rw [adm.perServer]; exact adm.per_pos⟩
    rw [rate]
    simp only [Config.accept] at hf
    split at hf
    · cases hf
    · rename_i none_found
      have all := List.find?_eq_none.mp none_found
      have six := all (decide ((cfg c token).positive[6]! ≠ 0), Refusal.zero 6)
        (by simp [Config.checks, List.mem_map])
      simp [Config.positive, cfg] at six
      omega
  · simp at *
  · exact absurd agree (by simp)

end NvlinkProof
