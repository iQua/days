import Proof.Roce.Coupled

/-! Packet production and persistence under interleaving. DATA is
checked against the extent after transmission. Replies are checked
against the frontier after reception. Both bounds only increase. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (dataAllowed replyAllowed)

variable {c : SenderConfig} {s : SenderState} {v : ReceiverConfig} {r : ReceiverState}

private theorem finish_emission (c : SenderConfig) (rate n due : Nat) (within : Bool) (s : SenderState) (e : Option Emission) :
    (finishTick c rate n due within s e).emission = e := by
  unfold finishTick
  split_ifs <;> rfl

theorem pay_frontiers (c : SenderConfig) (s : SenderState) (rate n : Nat) :
    let x := (pay c rate n s).1
    x.sndUna = s.sndUna ∧ s.bytesEmitted ≤ x.bytesEmitted := by
  dsimp only
  rcases paid_choice c s rate n with same | ⟨_, sent⟩
  · simp only [positions, Prod.mk.injEq] at same
    exact ⟨same.1, same.2.2.1.ge⟩
  · simp only [positions, Prod.mk.injEq] at sent
    rw [sent.1, sent.2.2.1]
    unfold cursorAfter
    split <;> simp
    omega

theorem Prefix.produces (h : Prefix c s) (rate n : Nat) :
    let x := pay c rate n s
    ∀ e, x.2 = some e → dataAllowed c x.1.bytesEmitted e.psn e.bytes := by
  simp only [pay]
  split
  · rename_i live
    split
    · intro e issued
      cases issued
      simp only [withDeadline, dataAllowed, Bool.and_eq_true, decide_eq_true_eq, aligned_at]
      have pos : 0 < packetSize c s.nextPsn := by
        have mtu := h.mtu
        unfold packetSize
        omega
      refine ⟨⟨⟨live.le, h.cursor⟩, ?_⟩, trivial⟩
      split <;> omega
    · simp
  · simp

theorem Coupled.tick (h : Coupled c s v r) (rate n due stop : Nat) (paused : Bool) :
    let x := RoceSpec.tick c s rate n due stop paused
    Coupled c x.state v r ∧ s.bytesEmitted ≤ x.state.bytesEmitted ∧
      ∀ e, x.emission = some e → dataAllowed c x.state.bytesEmitted e.psn e.bytes := by
  have sent := h.sent.tick rate n due stop paused
  revert sent
  simp only [RoceSpec.tick]
  split
  · intro sent
    exact ⟨h.move sent h.bounds.1 le_rfl, le_rfl, by intro e; exact fun x => nomatch x⟩
  split
  · intro sent
    exact ⟨h.move sent h.bounds.1 le_rfl, le_rfl, by intro e; exact fun x => nomatch x⟩
  rw [tick_parts]
  intro sent
  let x := pay c rate n s
  let w := decide (n + c.pacingIntervalNs ≤ stop)
  have finish := finish_same c x.1 rate n due w x.2
  have emitted : (finishTick c rate n due w x.1 x.2).emission = x.2 :=
    finish_emission c rate n due w x.1 x.2
  obtain ⟨una, high⟩ := pay_frontiers c s rate n
  have upper := high.trans_eq finish.high.symm
  refine ⟨h.move sent ((finish.una.trans una).trans_le h.bounds.1) upper, upper, ?_⟩
  intro e issued
  change dataAllowed c (finishTick c rate n due w x.1 x.2).state.bytesEmitted _ _
  rw [finish.high]
  exact h.sent.produces rate n e (emitted.symm.trans issued)

theorem data_in_flight {high high' i bytes : Nat} (packet : dataAllowed c high i bytes)
    (increased : high ≤ high') : dataAllowed c high' i bytes := by
  simp only [dataAllowed, Bool.and_eq_true, decide_eq_true_eq] at packet ⊢
  exact ⟨⟨packet.1.1, packet.1.2.trans_le increased⟩, packet.2⟩

theorem reply_in_flight {front front' ack : Nat} (packet : replyAllowed c front ack)
    (increased : front ≤ front') : replyAllowed c front' ack := by
  simp only [replyAllowed, Bool.and_eq_true, decide_eq_true_eq] at packet ⊢
  exact ⟨packet.1, packet.2.trans increased⟩

end RoceProof
