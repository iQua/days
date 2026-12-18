import Proof.RoceTick.Accounting

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/-- The fields of validSenderState that depend on the transition.
    The remaining bounds are guaranteed by the word representation. -/
structure Logical (c : SenderConfig) (s : SenderState) : Prop where
  account : Accounting c s
  grid : ∀ t, s.nextTickNs = some t → onGrid c s.gridAnchorNs t
  stopped : s.pacer = .stopped ↔ s.status = .stopped
  finished : s.status = .finished ↔ s.sndUna = c.totalBytes
  parked : (s.pacer ≠ .parked ∨ s.status = .blocked) ∨ s.status = .finished

theorem view_valid (g : FlowGeneratorState) (r : RoceGenerator)
    (h : Logical (senderConfig r) (senderState g r)) :
    validSenderState (senderConfig r) (senderState g r) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := h.account
  simp only [validSenderState, Bool.and_eq_true, and_assoc, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, Option.all_eq_true]
  refine ⟨ha, hb, hc, hd, he, hf, hg, U128.le_max _, ?_, ?_, U64.le_max _, ?_, ?_,
    decide_eq_decide.mpr h.stopped, decide_eq_decide.mpr h.finished, h.parked⟩
  · rw [Bool.eq_iff_iff]
    simp [senderConfig, senderState]
    exact fun _ => ⟨decide_eq_true, of_decide_eq_true⟩
  · intro n hn
    simp only [senderState] at hn
    split at hn
    · cases hn
      exact U64.le_max _
    · contradiction
  · rw [Bool.eq_iff_iff]
    simp [senderState]
  · intro n hn
    refine ⟨?_, h.grid n hn⟩
    simp only [senderState] at hn
    split at hn
    · contradiction
    · cases hn
      exact U64.le_max _

theorem next_grid (c : SenderConfig) (anchor now : Nat) (h : onGrid c anchor now) :
    onGrid c anchor (now + c.pacingIntervalNs) := by
  simp only [onGrid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨by omega, ?_⟩
  rw [show now + c.pacingIntervalNs - anchor = now - anchor + c.pacingIntervalNs by omega,
    Nat.add_mod_right, h.2]

theorem valid_grid (c : SenderConfig) (s : SenderState) (now : Nat)
    (hs : validSenderState c s) (ht : s.nextTickNs = some now) :
    onGrid c s.gridAnchorNs now := by
  simp only [validSenderState, Bool.and_eq_true, and_assoc, ht, Option.all_some] at hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, grid, _⟩ := hs
  exact grid

private theorem logical_park (c : SenderConfig) (rate : Nat) (s : SenderState)
    (h : Accounting c s) : Logical c (park c rate s) := by
  have bound := h.front.trans (h.high.trans h.total)
  refine ⟨⟨h.front, h.high, h.total, h.acknowledged, h.cursor, h.emitted, h.count⟩, ?_, ?_, ?_, ?_⟩
  all_goals by_cases done : s.sndUna = c.totalBytes <;>
    simp [park, settle, done, show c.totalBytes ≤ s.sndUna ↔ s.sndUna = c.totalBytes by omega]

private theorem logical_keep (c : SenderConfig) (rate : Nat) (s : SenderState) (tick : Nat)
    (h : Accounting c s) (ht : onGrid c s.gridAnchorNs tick) (hu : s.sndUna < c.totalBytes) :
    Logical c (keep c rate s tick) := by
  have status : armedStatus c rate {s with pacer := .armed, nextTickNs := some tick} = .scheduled ∨
      armedStatus c rate {s with pacer := .armed, nextTickNs := some tick} = .blocked := by
    unfold armedStatus
    split_ifs <;> simp
    omega
  refine ⟨⟨h.front, h.high, h.total, h.acknowledged, h.cursor, h.emitted, h.count⟩, ?_, ?_, ?_, ?_⟩
  · intro t h
    rw [(keep_state _ _ _ _).2] at h
    exact Option.some.inj h ▸ ht
  all_goals rcases status with hs | hs <;>
    simp [keep, settle, Nat.not_le.mpr hu, Nat.ne_of_lt hu, hs]

private theorem logical_stop (c : SenderConfig) (rate : Nat) (s : SenderState) (tick : Nat)
    (h : Accounting c s) (ht : onGrid c s.gridAnchorNs tick) (hu : s.sndUna < c.totalBytes) :
    Logical c (stop c rate s tick) := by
  refine ⟨⟨h.front, h.high, h.total, h.acknowledged, h.cursor, h.emitted, h.count⟩, ?_, ?_, ?_, ?_⟩
  all_goals simp [stop, settle, Nat.not_le.mpr hu, Nat.ne_of_lt hu, ht]

theorem reference_logical (c : SenderConfig) (rate now due : Nat) (inside : Bool)
    (s : SenderState) (why : Option TickPark) (hm : 0 < c.mtuBytes)
    (hs : validSenderState c s) (ht : s.nextTickNs = some now) :
    Logical c (reference c rate now due inside s why).state := by
  have h := accounting_valid c s hs
  match why with
  | some .ClassPaused | some .WindowBlocked => exact logical_park c rate s h
  | none =>
    obtain ⟨a, anchor⟩ := debit_accounting c rate now s hm h
    have grid := next_grid c s.gridAnchorNs now (valid_grid c s now hs ht)
    rw [← anchor] at grid
    rw [reference, factor, finish_cases]
    dsimp only
    split
    · rename_i pending
      have hu := a.front.trans_lt pending
      split
      · split
        · exact logical_park c rate _ a
        · exact logical_keep c rate _ _ a grid hu
      · exact logical_stop c rate _ _ a grid hu
    · exact logical_park c rate _ a

/-- The recorded after-state validity check follows from the before-state,
    event time and the transition. No after-state premise. -/
theorem Matches.valid {i : Input} {g : FlowGeneratorState} {r : RoceGenerator}
    {why : Option TickPark} {o : Output}
    (m : Matches i g r why (reference (senderConfig r) r.controller.current_rate_bps.val i.now.val
      (controllerDue r.controller) (within i (senderConfig r)) (senderState g r) why) o)
    (hm : 0 < (senderConfig r).mtuBytes) (hs : validSenderState (senderConfig r) (senderState g r))
    (ht : (senderState g r).nextTickNs = some i.now.val) :
    validSenderState (senderConfig r) (senderState o.landing.g o.landing.r) := by
  have cfg : senderConfig o.landing.r = senderConfig r := by
    rw [m.scheduled.config]
    match why with | none | some .ClassPaused | some .WindowBlocked => rfl
  rw [← cfg]
  apply view_valid
  rw [cfg, m.scheduled.observed.state]
  exact reference_logical _ _ _ _ _ _ _ hm hs ht

end RoceTickProof
