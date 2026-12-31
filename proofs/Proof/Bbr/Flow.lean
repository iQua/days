import Proof.Bbr.State
import Proof.Card.Call

/-!
# BBR changes only the window of a flow

`Flow` is what BBR sees of the TCP sender. A step returns it with another window, and the rest stays.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open CardProof (ran same)

/-- `f'` is `f` with another window. -/
def Own (f f' : bbr.Flow) : Prop := f' = { f with cwnd := f'.cwnd }

variable {f f' f'' : bbr.Flow} {b : bbr.Bbr}

theorem Own.refl (f : bbr.Flow) : Own f f := rfl

theorem Own.trans (a : Own f f') (c : Own f' f'') : Own f f'' := by
  unfold Own at *
  rw [c, a]

theorem Own.to (w : U64) : Own f { f with cwnd := w } := rfl

theorem restore_own (h : bbr.Bbr.restore_cwnd b f = ok f') : Own f f' := by
  unfold bbr.Bbr.restore_cwnd at h
  obtain ⟨w, -, h⟩ := ran h
  rw [← same h]
  exact .to w

theorem done_own {now : U64} {q : bbr.Bbr × bbr.Flow} (h : bbr.Bbr.check_probe_rtt_done b f now = ok q) : Own f q.2 := by
  unfold bbr.Bbr.check_probe_rtt_done at h
  split at h
  swap
  · rw [← same h]; exact .refl _
  split at h
  · rw [← same h]; exact .refl _
  obtain ⟨f1, r1, h⟩ := ran h
  obtain ⟨b1, -, h⟩ := ran h
  have own := restore_own r1
  split at h
  · obtain ⟨b2, -, h⟩ := ran h
    rw [← same h]; exact own
  · rw [← same h]; exact own

theorem restart_own {now : U64} {q : bbr.Bbr × bbr.Flow} (h : bbr.Bbr.handle_restart_from_idle b f now = ok q) : Own f q.2 := by
  unfold bbr.Bbr.handle_restart_from_idle at h
  split at h
  · rw [← same h]; exact .refl _
  split at h
  · rw [← same h]; exact .refl _
  obtain ⟨p, -, h⟩ := ran h
  split at h
  · obtain ⟨b1, -, h⟩ := ran h
    rw [← same h]; exact .refl _
  obtain ⟨⟨p, b1⟩, -, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  split at h
  · exact done_own h
  · rw [← same h]; exact .refl _

theorem send_own {ps : bbr.packets.Packets} {first index now : U64} {again : Bool} {q : bbr.Bbr × bbr.Flow × bbr.packets.Packets}
    (h : bbr.Bbr.send b f ps first index again now = ok q) : Own f q.2.1 := by
  unfold bbr.Bbr.send at h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨⟨b1, f1⟩, r1, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  have own := restart_own r1
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨⟨_, _⟩, -, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  rw [← same h]; exact own

theorem probe_rtt_own {now : U64} {q : bbr.Bbr × bbr.Flow} (h : bbr.Bbr.handle_probe_rtt b f now = ok q) : Own f q.2 := by
  unfold bbr.Bbr.handle_probe_rtt at h
  obtain ⟨b1, -, h⟩ := ran h
  split at h
  · obtain ⟨x, -, h⟩ := ran h
    split at h
    · exact done_own h
    · rw [← same h]; exact .refl _
  · obtain ⟨_, -, h⟩ := ran h
    split at h
    · obtain ⟨_, -, h⟩ := ran h
      obtain ⟨_, -, h⟩ := ran h
      obtain ⟨_, -, h⟩ := ran h
      rw [← same h]; exact .refl _
    · rw [← same h]; exact .refl _

theorem check_probe_rtt_own {r : bbr.Sample} {now : U64} {q : bbr.Bbr × bbr.Flow} (h : bbr.Bbr.check_probe_rtt b f r now = ok q) : Own f q.2 := by
  unfold bbr.Bbr.check_probe_rtt at h
  obtain ⟨⟨_, _⟩, -, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  obtain ⟨b1, -, h⟩ := ran h
  obtain ⟨⟨_, more⟩, -, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  obtain ⟨⟨b2, f2⟩, r2, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  have own : Own f f2 := by
    split at r2
    · exact probe_rtt_own r2
    · rw [show f2 = f from (congrArg Prod.snd (same r2)).symm]; exact .refl _
  split at h <;> (rw [← same h]; exact own)

theorem model_own {r : bbr.Sample} {found now : U64} {q : bbr.Bbr × bbr.Flow} (h : bbr.Bbr.update_model_and_state b f r found now = ok q) :
    Own f q.2 := by
  unfold bbr.Bbr.update_model_and_state at h
  iterate 8 obtain ⟨_, -, h⟩ := ran h
  obtain ⟨⟨b2, f2⟩, r2, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  have own := check_probe_rtt_own r2
  obtain ⟨_, -, h⟩ := ran h
  obtain ⟨_, -, h⟩ := ran h
  rw [← same h]; exact own

theorem bound_own (h : bbr.Bbr.bound_cwnd_for_model b f = ok f') : Own f f' := by
  unfold bbr.Bbr.bound_cwnd_for_model at h
  obtain ⟨⟨f1, cap⟩, r1, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  have flow : f1 = f := by
    split at r1
    all_goals first
      | exact (congrArg Prod.fst (same r1)).symm
      | (obtain ⟨_, -, r1⟩ := ran r1; exact (congrArg Prod.fst (same r1)).symm)
  rw [flow] at h
  iterate 4 obtain ⟨_, -, h⟩ := ran h
  rw [← same h]; exact .to _

theorem set_cwnd_own {r : bbr.Sample} (h : bbr.Bbr.set_cwnd b f r = ok f') : Own f f' := by
  unfold bbr.Bbr.set_cwnd at h
  iterate 8 obtain ⟨_, -, h⟩ := ran h
  obtain ⟨⟨_, _⟩, -, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := ran h
  exact (Own.to _).trans (bound_own h)

theorem update_on_ack_own {r : bbr.Sample} {found now : U64} {q : bbr.Bbr × bbr.Flow × bbr.Sample}
    (h : bbr.Bbr.update_on_ack b f r found now = ok q) : Own f q.2.1 := by
  unfold bbr.Bbr.update_on_ack at h
  obtain ⟨⟨b1, r1⟩, -, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  obtain ⟨⟨b2, f2⟩, run2, h⟩ := ran h
  rw [uncurry_apply_pair] at h
  have own := model_own run2
  obtain ⟨⟨b3, f3, r3⟩, run3, h⟩ := ran h
  rw [uncurry_apply_pair, uncurry_apply_pair] at h
  have flow : f3 = f2 := by
    split at run3
    · obtain ⟨⟨b4, f4⟩, run4, run3⟩ := ran run3
      rw [uncurry_apply_pair] at run3
      have e : f4 = f2 := by
        split at run4
        · obtain ⟨_, -, run4⟩ := ran run4
          exact (congrArg Prod.snd (same run4)).symm
        · exact (congrArg Prod.snd (same run4)).symm
      rw [← e]
      exact (congrArg (·.2.1) (same run3)).symm
    · exact (congrArg (·.2.1) (same run3)).symm
  rw [flow] at h
  iterate 3 obtain ⟨_, -, h⟩ := ran h
  obtain ⟨f4, run4, h⟩ := ran h
  rw [← same h]
  exact own.trans (set_cwnd_own run4)

end BbrProof
