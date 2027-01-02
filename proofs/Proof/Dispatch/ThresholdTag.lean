import Proof.Dispatch.SwitchReady

/-! # The queue tag of a threshold crossing

The trace records the selected port. Neither the new monitor nor the
frame plan depends on the port's number in the switch table. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime PfcControl.Threshold
open Model Completion

def tagged (tag : U64) (u : Signals) : Signals :=
  (u.1, u.2.map fun r => { r with queue_id := tag })

variable {t : scalar.pfc.threshold.Trigger} {u : Signals}

theorem change_tag {m m' : image.PfcIngressState} {act : mechanism_trace.PfcOccupancyAction}
    {n : U64} (run : scalar.pfc.threshold.change m t act n = ok (u, m')) (tag : U64) :
    scalar.pfc.threshold.change m { t with queue_id := tag } act n = ok (tagged tag u, m') := by
  unfold scalar.pfc.threshold.change at run ⊢
  obtain ⟨_, off, run⟩ := bound run
  obtain ⟨_, on, run⟩ := bound run
  obtain ⟨_, depth, run⟩ := bound run
  obtain ⟨_, asserted, run⟩ := bound run
  obtain ⟨_, pause, run⟩ := bound run
  obtain ⟨⟨_, _⟩, plan, run⟩ := bound run
  obtain ⟨_, write, run⟩ := bound run
  obtain ⟨_, set, run⟩ := bound run
  obtain ⟨_, cast, run⟩ := bound run
  obtain ⟨_, room, run⟩ := bound run
  cases same run
  simp only [off, on, depth, asserted, bind_ok, pause, plan, uncurry]
  simp only [write, set, cast, room, bind_ok]
  rfl

theorem drain_tag {m m' : Option image.PfcIngressState}
    (run : scalar.pfc.threshold.drain m t = ok (.Ok u, m')) (tag : U64) :
    scalar.pfc.threshold.drain m { t with queue_id := tag } = ok (.Ok (tagged tag u), m') := by
  unfold scalar.pfc.threshold.drain at run ⊢
  cases m with
  | none => cases same run; rfl
  | some m =>
  dsimp only at run ⊢
  obtain ⟨_, off, run⟩ := bound run
  simp only [off, bind_ok]
  split at run <;> rename_i enabled
  · cases same run; rw [ite_eq_left enabled]; rfl
  rw [ite_eq_right enabled]
  obtain ⟨_, depth, run⟩ := bound run
  obtain ⟨_, less, run⟩ := bound run
  obtain ⟨_, sub, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  · dsimp only at run
    obtain ⟨⟨_, _⟩, change, run⟩ := bound run
    cases same run
    simp only [depth, less, sub, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, change_tag change tag, uncurry]
  · failed run

theorem arrival_tag {T : Type} {f : core.ops.function.FnOnce T Unit
    (core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError)}
    {m m' : Option image.PfcIngressState} {d : T} {c : Option scalar.QueueAdmissionAction}
    (run : scalar.pfc.threshold.arrive f m t d = ok (.Ok (c, u), m')) (tag : U64) :
    scalar.pfc.threshold.arrive f m { t with queue_id := tag } d = ok (.Ok (c, tagged tag u), m') := by
  unfold scalar.pfc.threshold.arrive at run ⊢
  cases m with
  | none =>
    dsimp only at run ⊢
    obtain ⟨_, act, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    · cases same run; simp only [act, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]; rfl
    · failed run
  | some m =>
  dsimp only at run ⊢
  obtain ⟨_, off, run⟩ := bound run
  simp only [off, bind_ok]
  split at run <;> rename_i enabled
  · obtain ⟨_, act, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    · cases same run; simp only [ite_eq_left enabled, act, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]; rfl
    · failed run
  rw [ite_eq_right enabled]
  obtain ⟨_, depth, run⟩ := bound run
  obtain ⟨o, plus, run⟩ := bound run
  simp only [depth, plus, bind_ok]
  cases o with
  | none => cases same run; rfl
  | some _ =>
  dsimp only at run ⊢
  obtain ⟨_, room, run⟩ := bound run
  simp only [room, bind_ok]
  split at run <;> rename_i fits
  · cases same run; rw [ite_eq_left fits]; rfl
  rw [ite_eq_right fits]
  obtain ⟨_, act, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨answer, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  simp only [act, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases answer with
  | Drop => cases same run; rfl
  | _ =>
    dsimp only at run ⊢
    obtain ⟨⟨_, _⟩, change, run⟩ := bound run
    cases same run
    simp only [change_tag change tag, bind_ok, uncurry]

end DispatchProof.SwitchReady
