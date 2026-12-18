import Proof.RoceTick.Land

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/-- The departure field keeps the restart floor even when no pacing event
    is enqueued and the sender view therefore shows no next tick. -/
structure Scheduled (g : FlowGeneratorState) (r : RoceGenerator)
    (s : SenderState) (query : Option Nat) (l : Landing) : Prop where
  observed : Observed s l
  config : senderConfig l.r = senderConfig r
  controller : l.r.controller = r.controller
  flow : l.g.flow = g.flow
  queryTime : l.query.map UScalar.val = query
  next : l.next.map UScalar.val = if s.pacer = .armed then s.nextTickNs else none
  departure : l.g.next_emission.departure_time_ns.val = query.getD g.next_emission.departure_time_ns.val
  parked : l.r.window_parked =
    if query.isSome ∧ s.pacer = .parked then true else r.window_parked

def park (c : SenderConfig) (rate : Nat) (s : SenderState) : SenderState :=
  settle c rate {s with pacer := .parked, nextTickNs := none} .blocked

def keep (c : SenderConfig) (rate : Nat) (s : SenderState) (tick : Nat) : SenderState :=
  settle c rate {s with pacer := .armed, nextTickNs := some tick} .blocked

def stop (c : SenderConfig) (rate : Nat) (s : SenderState) (tick : Nat) : SenderState :=
  settle c rate {s with pacer := .stopped, nextTickNs := some tick} .stopped

theorem park_state (c : SenderConfig) (rate : Nat) (s : SenderState) :
    (park c rate s).pacer = .parked := by
  simp [park, settle]
  split <;> simp

theorem keep_state (c : SenderConfig) (rate : Nat) (s : SenderState) (tick : Nat) :
    (keep c rate s tick).pacer = .armed ∧ (keep c rate s tick).nextTickNs = some tick := by
  exact ⟨rfl, rfl⟩

theorem stop_state (c : SenderConfig) (rate : Nat) (s : SenderState) (tick : Nat)
    (hp : s.sndUna < c.totalBytes) :
    (stop c rate s tick).pacer = .stopped := by
  simp [stop, settle, Nat.not_le.mpr hp]

theorem idle_landing (g : FlowGeneratorState) (r : RoceGenerator)
    (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ l, land g r .Blocked none none = ok (.Ok l) ∧
      Scheduled g r (park (senderConfig r) r.controller.current_rate_bps.val (senderState g r))
        none l := by
  obtain ⟨l, he, hs, hr, hf, hd, hn, hq⟩ :=
    land_refines g r .Blocked none none (by simp) ho
  refine ⟨l, he, hs, ?_, ?_, hf, ?_, ?_, ?_, ?_⟩
  · rw [hr]; rfl
  · rw [hr]
  · rw [hq]; rfl
  · simp [hn, park_state]
  · rw [hd]; rfl
  · simp [hr]

theorem closed_landing (g : FlowGeneratorState) (r : RoceGenerator) (time : U64)
    (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ l, land (timed g time) {r with window_parked := true} .Blocked none (some time) = ok (.Ok l) ∧
      Scheduled g r (park (senderConfig r) r.controller.current_rate_bps.val (senderState g r))
        (some time.val) l := by
  obtain ⟨l, he, hs, hr, hf, hd, hn, hq⟩ :=
    land_refines (timed g time) {r with window_parked := true} .Blocked none (some time)
      (by simp) ho
  refine ⟨l, he, hs, ?_, ?_, hf, ?_, ?_, ?_, ?_⟩
  · rw [hr]; rfl
  · rw [hr]
  · rw [hq]; rfl
  · simp [hn, park_state]
  · rw [hd]; rfl
  · simp [hr, park_state]

theorem armed_landing (g : FlowGeneratorState) (r : RoceGenerator) (time : U64)
    (hw : armedDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ l, land (timed g time) r .Blocked (some time) (some time) = ok (.Ok l) ∧
      Scheduled g r (keep (senderConfig r) r.controller.current_rate_bps.val
        (senderState g r) time.val) (some time.val) l := by
  obtain ⟨l, he, hs, hr, hf, hd, hn, hq⟩ :=
    land_refines (timed g time) r .Blocked (some time) (some time) (fun _ => hw) ho
  refine ⟨l, he, hs, ?_, ?_, hf, ?_, ?_, ?_, ?_⟩
  · rw [hr]; rfl
  · rw [hr]
  · rw [hq]; rfl
  · rw [hn]; rfl
  · rw [hd]; rfl
  · simp [hr, (keep_state _ _ _ _).1]

theorem stopped_landing (g : FlowGeneratorState) (r : RoceGenerator) (time : U64)
    (ho : r.snd_una.val ≤ g.bytes_emitted.val) (hp : r.snd_una.val < r.pacer.total_bytes.val) :
    ∃ l, land (timed g time) r .Stopped none (some time) = ok (.Ok l) ∧
      Scheduled g r (stop (senderConfig r) r.controller.current_rate_bps.val
        (senderState g r) time.val) (some time.val) l := by
  obtain ⟨l, he, hs, hr, hf, hd, hn, hq⟩ :=
    land_refines (timed g time) r .Stopped none (some time) (by simp) ho
  refine ⟨l, he, hs, ?_, ?_, hf, ?_, ?_, ?_, ?_⟩
  · rw [hr]; rfl
  · rw [hr]
  · rw [hq]; rfl
  · rw [hn, stop_state _ _ _ _ hp]; rfl
  · rw [hd]; rfl
  · rw [hr, stop_state _ _ _ _ hp]; rfl

end RoceTickProof
