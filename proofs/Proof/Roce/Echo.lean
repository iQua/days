import Proof.Roce.Combine

/-! ECN feedback cannot move a rate change later. This is needed
because an echo follows the ordinary restart in the executor. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

private def clocks (s : State) := min (increaseDue s) (decreaseDue s)

private theorem alpha_unchanged (v : Config) (s : State) (now : Nat) :
    let t := (suffix v s now).1
    t.currentRateBps = s.currentRateBps ∧ clocks t = clocks s ∧
      t.decreasePending = s.decreasePending := by
  unfold suffix alphaThrough
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem open_grid (v : Config) (s : State) (now : Nat) (word : s.nextDecreaseNs ≤ maxU64) :
    let p := {s with alphaPending := true}
    let t := if p.decreasePending then p else
      {p with decreasePending := true, nextDecreaseNs := firstDecreaseAtOrAfter v p now}
    t.currentRateBps = s.currentRateBps ∧ clocks t ≤ clocks s := by
  dsimp only
  cases h : s.decreasePending
  · simp only [h, Bool.false_eq_true, ite_false, clocks, increaseDue, decreaseDue, ite_true]
    refine ⟨trivial, le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)⟩
    simp only [firstDecreaseAtOrAfter]
    split
    · exact word
    · exact min_le_left _ _
  · simp [clocks, increaseDue, decreaseDue, h]

private theorem first_echo (v : Config) (s : State) (now : Nat)
    (off : s.armed = false) (quiet : s.decreasePending = false) :
    let t := (onFeedback v s now).1
    t.currentRateBps = s.currentRateBps ∧ clocks t ≤ clocks s := by
  simp only [onFeedback, off, Bool.not_false, ite_true, clocks, increaseDue, decreaseDue,
    quiet, Bool.false_eq_true, ite_false]
  exact ⟨trivial, le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))⟩

private theorem next_echo (v : Config) (s : State) (now : Nat) (early : now ≤ clocks s)
    (h : s.armed = true) (word : s.nextDecreaseNs ≤ maxU64) :
    let t := (onFeedback v s now).1
    t.currentRateBps = s.currentRateBps ∧ clocks t ≤ clocks s := by
    have alone : materialize v s now = (s, {}) := by
      rw [materialize, dite_eq_left (by exact Or.inl early)]
    simp only [onFeedback, h, Bool.not_true, Bool.false_eq_true, ite_false, alone]
    obtain ⟨rate, same, _⟩ := alpha_unchanged v s now
    have bound : (suffix v s now).1.nextDecreaseNs ≤ maxU64 := by
      unfold suffix alphaThrough
      split_ifs <;> exact word
    obtain ⟨r, earlier⟩ := open_grid v (suffix v s now).1 now bound
    obtain ⟨t, n, eq⟩ : ∃ t n, suffix v s now = (t, n) := ⟨_, _, rfl⟩
    rw [eq] at r earlier rate same
    unfold suffix at eq
    rw [eq]
    exact ⟨r.trans rate, earlier.trans same.le⟩

theorem feedback_clocks (v : Config) (s : State) (now : Nat) (early : now ≤ clocks s)
    (dormant : s.armed = false → s = pristine v) (word : s.nextDecreaseNs ≤ maxU64) :
    let t := (onFeedback v s now).1
    t.currentRateBps = s.currentRateBps ∧ clocks t ≤ clocks s := by
  cases h : s.armed
  · exact first_echo v s now h (by rw [dormant h]; rfl)
  · exact next_echo v s now early h word

theorem echo_update {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    {d : DcqcnController} (ready : Ready r) (prior : Prior r now a c) (live : frozen r = false)
    (fixed : d.config = c.config)
    (view : state d = (onFeedback (cfg c.config) (state c) now.val).1) :
    EchoUpdate (controlled r c) d true := by
  have off (h : (state c).armed = false) : state c = pristine (cfg c.config) := by
    have asleep : r.controller.armed = false := (prior.armed live).symm.trans h
    rw [(prior.off (.inr asleep)).1, ready.dormant asleep]
  have bound : (state c).nextDecreaseNs ≤ maxU64 := u64_le _
  have ok := feedback_clocks _ _ _ (prior.early live) off bound
  rw [← view] at ok
  exact ⟨fixed, (UScalar.eq_equiv ..).mpr ok.1, by simp, ok.2⟩

end RoceProof
