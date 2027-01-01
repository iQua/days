import Proof.Dispatch.OnSpec.DepthLine

/-! # A monitor update leaves the header FIFO alone

A queue under PFC counts every waiting byte as data. Neither assigning
a controller nor replacing an ingress counter contributes a byte. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model SwitchArm Assembly Completion SwitchReady

variable {k next : Kept} {line changed : List Seen} {q after : image.SwitchQueueState}
    {p p' : image.PfcQueueState}

/-- A new state of this controller preserves the high counter. -/
theorem trim_after_pause {c : Option image.SwitchLinkControl} (which : pfcOf c = some p) (p' : image.PfcQueueState) :
    trimOf (withPfc c p') = trimOf c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | cases which

theorem Totals.control (counts : Totals k line) (one : k.queues = [q]) (which : pfcOf q.pfc = some p)
    (qs : next.queues = [{ after with pfc := withPfc q.pfc p' }]) (same : next.bytes = k.bytes) :
    Totals next line := by
  obtain ⟨_, old, fit, top, data⟩ := counts
  cases List.singleton_inj.mp (old.symm.trans one)
  refine ⟨_, qs, ?_⟩
  simp only [high_withPfc which, AdaptiveArm.high, trim_after_pause which, same]
  exact ⟨fit, top, data⟩

theorem Totals.low (counts : Totals k line) (one : k.queues = [q]) (empty : high q.pfc = []) :
    ∃ m, k.bytes.bind (·.val[0]?) = some m ∧ m.val = volume line := by
  obtain ⟨_, old, _, _, m, read, size⟩ := counts
  cases List.singleton_inj.mp (old.symm.trans one)
  exact ⟨m, read, by simpa only [empty, List.length_nil, List.drop_zero] using size⟩

theorem Totals.updated (counts : Totals k line) (one : k.queues = [q]) (which : pfcOf q.pfc = some p)
    (empty : high q.pfc = []) (qs : next.queues = [{ after with pfc := withPfc q.pfc p' }])
    (m : U64) (read : next.bytes.bind (·.val[0]?) = some m) (size : m.val = volume changed) :
    Totals next changed := by
  obtain ⟨_, old, _, top, _⟩ := counts
  cases List.singleton_inj.mp (old.symm.trans one)
  refine ⟨_, qs, ?_⟩
  simp only [high_withPfc which, empty, List.length_nil, Nat.zero_le, true_and, List.take_zero,
    List.drop_zero, AdaptiveArm.high, trim_after_pause which] at top ⊢
  exact ⟨top, m, read, size⟩

end DispatchProof.OnSpec
