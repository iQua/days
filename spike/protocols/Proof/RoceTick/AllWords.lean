import Proof.RoceTick.Tick

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/-- Arithmetic classification for the composition, even outside the
    validated image domain. The extracted subtraction at scalar.rs:9101
    fails in Aeneas on a malformed outstanding-byte mirror. It does not
    produce one of Rust's explicit checked execution errors. -/
def Classified {α : Type} (s : SenderState) (error : Option scalar.ExecutionError) (m : Step α) :
    Prop :=
  match error with
  | some e => m = ok (.Err e)
  | none =>
    if s.bytesEmitted < s.sndUna then m = fail .integerOverflow
    else ∃ v, m = ok (.Ok v)

theorem land_all (g : FlowGeneratorState) (r : RoceGenerator) (parked : GeneratorStatus)
    (next query : Option U64) :
    Classified (senderState g r) none (land g r parked next query) := by
  rw [Classified]
  split
  · rename_i bad
    have failed := settle_sender_underflow g {r with pacer_armed := next.isSome} parked bad
    simp only [land, failed, bind_fail]
  · rename_i fine
    obtain ⟨n, he, _⟩ := settle_sender_all g {r with pacer_armed := next.isSome} parked
      (Nat.le_of_not_gt fine)
    simp only [land, he, bind_ok]
    exact ⟨_, rfl⟩

theorem route_all (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (sent : Option RoceEmission) :
    Classified (senderState g r) (routeCheck i g.flow (senderConfig r) (senderState g r))
      (route i g r sent) := by
  simp only [route, UScalar.lt_equiv, routeCheck]
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
  case neg =>
    have hn : ¬ (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
    simp only [hp, hn, false_and, ite_false]
    exact land_all g r .Blocked none none
  have pending : (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
  simp only [hp, pending, ite_true, true_and]
  have add := add64 i.now r.pacer.pacing_interval_ns
  by_cases fit : i.now.val + r.pacer.pacing_interval_ns.val ≤ maxU64
  case neg =>
    rw [ite_eq_right fit] at add
    have overflow : maxU64 < i.now.val + (senderConfig r).pacingIntervalNs := Nat.lt_of_not_ge fit
    simp only [overflow, add, ite_true]
    rfl
  rw [ite_eq_left fit] at add
  obtain ⟨next, hn, _⟩ := add
  have fits : ¬maxU64 < i.now.val + (senderConfig r).pacingIntervalNs := Nat.not_lt.mpr fit
  have total : ∃ b, close r sent next = ok b := by
    unfold close
    split
    · exact ⟨_, closing_all r next⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := total
  simp only [hn, fits, ite_false, hb, bind_ok]
  split
  · split
    · exact land_all (timed g next) {r with window_parked := true} .Blocked none (some next)
    · exact land_all (timed g next) r .Blocked (some next) (some next)
  · exact land_all (timed g next) r .Stopped none (some next)

private theorem classified_complete (r : RoceGenerator) (why : Option TickPark) (a : Charge)
    (s : SenderState) (error : Option scalar.ExecutionError) (m : Step Landing)
    (h : Classified s error m) : Classified s error (complete r why a m) := by
  cases error with
  | some e =>
    simp only [Classified] at h
    simp only [Classified, complete, h, bind_ok]
  | none =>
    simp only [Classified] at h ⊢
    split at h
    · rename_i bad
      simp only [bad, ite_true, complete, h, bind_fail]
    · rename_i good
      obtain ⟨l, hl⟩ := h
      simp only [good, ite_false, complete, hl, bind_ok]
      exact ⟨_, rfl⟩

def beforeSettle (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) : SenderState :=
  (debit (senderConfig r) r.controller.current_rate_bps.val i.now.val (senderState g r)).1

theorem ordinary_all (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) :
    Classified (beforeSettle i g r) (ordinaryCheck i g r) (ordinary i g r) := by
  simp only [ordinary, ordinaryCheck, beforeSettle]
  cases charge_refines i g r with
  | error e hc he => simp only [hc, he, bind_ok, Classified]
  | success a hc he paid =>
    simp only [hc, he, bind_ok]
    have hs := route_all i a.g a.r a.sent
    rw [paid.flow, paid.config, paid.view] at hs
    exact classified_complete _ _ _ _ _ _ hs

def settlementInput (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) :
    Option TickPark → SenderState
  | none => beforeSettle i g (disarm r)
  | some _ => senderState g r

theorem tick_all (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool) :
    let gate := machineReason paused r
    Classified (settlementInput i g r gate) (tickCheck i g r gate) (tick i g r paused) := by
  simp only [tick, detect_all, bind_ok]
  cases machineReason paused r with
  | none => exact ordinary_all i g (disarm r)
  | some why =>
    have hl : Classified (senderState g r) none
        (land g (marked (disarm r) (some why)) .Blocked none none) := by
      have q := land_all g (marked (disarm r) (some why)) .Blocked none none
      cases why <;> exact q
    exact classified_complete _ _ _ _ _ _ hl

/-- Necessary and sufficient conditions for word-level success. -/
theorem tick_success_iff (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool) :
    let gate := machineReason paused r
    let s := settlementInput i g r gate
    (∃ o, tick i g r paused = ok (.Ok o)) ↔ tickCheck i g r gate = none ∧ s.sndUna ≤ s.bytesEmitted := by
  have h := tick_all i g r paused
  dsimp only at h ⊢
  generalize settlementInput i g r (machineReason paused r) = s at h ⊢
  cases he : tickCheck i g r (machineReason paused r) with
  | none =>
    rw [he, Classified] at h
    split at h
    · rename_i bad
      simp [h, Nat.not_le_of_gt bad]
    · rename_i good
      exact iff_of_true h ⟨rfl, Nat.le_of_not_gt good⟩
  | some e =>
    rw [he, Classified] at h
    simp [h]

end RoceTickProof
