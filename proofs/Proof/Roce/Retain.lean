import Proof.Roce.Recheck

/-! A held floor is a separate bit and a stored departure. Feedback
can release a floor but cannot create one or move one that it keeps. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState pacerFor status)

def floorOk (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  r.window_parked = true → r.pacer_armed = false ∧ status g.next_emission.status ≠ .stopped ∧
    r.next_psn.val < r.pacer.total_bytes.val ∧ r.snd_una.val < r.pacer.total_bytes.val

theorem StateOk.floor_ok {g : FlowGeneratorState} {r : RoceGenerator}
    (h : StateOk g r) : floorOk g r := by
  intro hw
  have parked := h.floor hw
  simp [RoceSpec.parked, senderConfig, senderState, pacerFor] at parked
  grind

def canKeep (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  r.window_parked = true → r.pacer_armed = false ∧ status g.next_emission.status ≠ .stopped ∧
    (r.snd_una.val < r.pacer.total_bytes.val → r.next_psn.val < r.pacer.total_bytes.val)

theorem can_keep_updated (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64) (nack : Bool)
    (now : U64) (h : floorOk g r) : canKeep g (updated g r ack nack now) := by
  intro hw
  obtain ⟨off, live, pending, _⟩ := h hw
  refine ⟨off, live, ?_⟩
  simp only [updated, setTimer, cursor_una, cursor_position]
  change max r.snd_una.val ack.val < r.pacer.total_bytes.val →
    (if nack then max r.snd_una.val ack.val else max r.next_psn.val (max r.snd_una.val ack.val)) <
      r.pacer.total_bytes.val
  split <;> omega

def waiting (j : FlowGeneratorState) (a : RoceGenerator) : Bool :=
  decide (a.pacer_armed = false ∧ status j.next_emission.status ≠ .stopped ∧
    a.snd_una.val < a.pacer.total_bytes.val)

theorem waiting_view (j : FlowGeneratorState) (a : RoceGenerator) :
    waiting j a = ((responseView j a).pacer == .parked &&
      decide ((responseView j a).sndUna < (senderConfig a).totalBytes)) := by
  cases armed : a.pacer_armed <;> cases st : j.next_emission.status <;>
    by_cases live : a.snd_una.val < a.pacer.total_bytes.val <;>
    simp [waiting, responseView, settle, senderState, senderConfig, status, pacerFor, armed, st,
      live] <;> grind

def Retained (g : FlowGeneratorState) (old : Bool) (j : FlowGeneratorState)
    (a : RoceGenerator) : Prop :=
  a.window_parked = (old && waiting j a) ∧
  (a.window_parked = true → j.next_emission.departure_time_ns = g.next_emission.departure_time_ns)

theorem unchanged_floor (g : FlowGeneratorState) (r : RoceGenerator)
    (h : floorOk g r) : Retained g r.window_parked g r := by
  by_cases hw : r.window_parked = true
  · obtain ⟨off, live, _, todo⟩ := h hw
    simp [Retained, waiting, hw, off, live, todo]
  · simp [Retained, hw]

theorem restart_retains (g : FlowGeneratorState) (r : RoceGenerator)
    (now stop : U64) (pre : canKeep g r)
    (fits : r.window_parked = false → gridFits r now)
    {t : Option U64} {j : FlowGeneratorState} {a : RoceGenerator}
    (run : restart_roce_pacer g r now stop true = ok (.Ok t, j, a)) :
    Retained g r.window_parked j a := by
  by_cases hw : r.window_parked = true
  · obtain ⟨off, live, work⟩ := pre hw
    by_cases active : canRestart r
    · by_cases early : now.val ≤ g.next_emission.departure_time_ns.val
      · rw [restart_at_floor g r now stop active hw early] at run
        split at run
        · simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
          rcases run with ⟨rfl, rfl, rfl⟩
          exact unchanged_floor g r (fun _ => ⟨off, live, active.2⟩)
        · unfold returned floorTick at run
          split at run <;> simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run <;>
            rcases run with ⟨rfl, rfl, rfl⟩ <;> simp [Retained, waiting, updateStatus, status]
      · rw [restart_after_floor g r now stop active hw (Nat.lt_of_not_ge early)] at run
        unfold atTick at run
        split at run <;> simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run <;>
          rcases run with ⟨rfl, rfl, rfl⟩ <;> simp [Retained, waiting, updateStatus, status]
    · have done : ¬r.snd_una.val < r.pacer.total_bytes.val := fun h => active ⟨off, work h, h⟩
      rw [pacer_idle g r now stop true active] at run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      rcases run with ⟨rfl, rfl, rfl⟩
      simp [Retained, waiting, done]
  · have clear := Bool.eq_false_iff.mpr hw
    obtain ⟨_, _, _, step, off, _⟩ :=
      restart_grid_refines g r now stop true (.inr clear) (fits clear)
    rw [step] at run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    rcases run with ⟨rfl, rfl, rfl⟩
    simp [Retained, off, clear]

end RoceProof
