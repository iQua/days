import Proof.Roce.PulseHost

/-! A response keeps the old pending event or proposes one new time.
A requested time is counted only when it passes the stop check. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

structure Request (c : SenderConfig) (x : ClockState) (n phase : Nat) (within : Bool)
    (out : SenderResult) : Prop where
  drift : ∀ f, (f = none ∨ f = x.floor) →
    (f ≠ none → out.state.pacer = .parked ∧ out.state.sndUna < c.totalBytes) →
    Drift c x (clocksOf out.state f) n phase
  issue : ∀ stop, RoceSpec.consistentStop stop within out →
    booked stop (clocksOf out.state none) - booked stop x =
      (out.stopQuery.filter (· ≤ stop)).isSome.toNat

def proposal (s : SenderState) (anchor t : Nat) (within : Bool) : SenderState :=
  if within then {s with gridAnchorNs := anchor, pacer := .armed, nextTickNs := some t}
  else {s with gridAnchorNs := anchor, pacer := .stopped, nextTickNs := some t, status := .stopped}

variable {c : SenderConfig} {x : ClockState} {n phase rate anchor t : Nat}
  {within : Bool} {s : SenderState} {out : SenderResult}

theorem Request.keep (same : out.state.gridAnchorNs = x.anchor)
    (tick : pendingTick out.state = x.tick) (quiet : out.stopQuery = none) :
    Request c x n phase within out := by
  refine ⟨fun _ retain _ => .stay same tick retain, ?_⟩
  intro stop _
  simp [booked, clocksOf, tick, quiet]

theorem Request.propose (idle : x.tick = none)
    (emit : ∀ y : ClockState, y.anchor = anchor → (y.tick = none ∨ y.tick = some t) →
      y.floor = none → y.una = s.sndUna → y.cursor = s.nextPsn → Drift c x y n phase) :
    Request c x n phase within
      (settled c rate (proposal s anchor t within, some t)) := by
  constructor
  · intro f _ kept
    have clear : f = none := by
      by_contra active
      obtain ⟨parked, live⟩ := kept active
      cases within <;> simp [settled, proposal, settle] at parked live
      grind
    subst f
    simp only [settled, settle_clocks]
    apply emit <;> cases within <;> simp [clocksOf, proposal, pendingTick]
  · intro stop consistent
    have cmp := consistent t rfl
    simp only [settled, booked, idle, clocksOf, settle_pending]
    cases within <;> simp [proposal, pendingTick, Option.filter, ← cmp]

theorem Request.grid (live : x.una < c.totalBytes) (idle : x.tick = none) :
    Request c x n phase within (settled c rate
      (proposal s x.anchor (restartTime c x.anchor n) within, some (restartTime c x.anchor n))) :=
  .propose idle fun _ base tick clear _ _ => .grid idle live base tick clear

theorem Request.floor {f : Nat} (idle : x.tick = none) (held : x.floor = some f)
    (arrival : phase ≤ n) (early : n ≤ f) :
    Request c x n phase within
      (settled c rate (proposal s x.anchor f within, some f)) :=
  .propose idle fun _ base tick clear _ _ => .floor held arrival early base tick clear

theorem Request.immediate {f : Nat} (idle : x.tick = none) (held : x.floor = some f)
    (late : f < n) (openWindow : x.una < s.sndUna ∨ s.nextPsn = s.sndUna) :
    Request c x n phase within (settled c rate (proposal s n n within, some n)) :=
  .propose idle fun _ base tick clear una pos => .anchor held late base tick (by
    rw [pos, una]; exact openWindow) clear

theorem no_request {q : SenderState} (base : s.gridAnchorNs = q.gridAnchorNs)
    (tick : pendingTick s = pendingTick q) (f : Option Nat) :
    Request c (clocksOf q f) n phase within (settled c rate (s, none)) :=
  .keep base (settle_pending _ _ _ _ |>.trans tick) rfl

theorem request_grid {q : SenderState} (base : s.gridAnchorNs = q.gridAnchorNs)
    (same : s.pacer = q.pacer) (tick : s.nextTickNs = q.nextTickNs)
    (una : q.sndUna ≤ s.sndUna) (f : Option Nat) :
    Request c (clocksOf q f) n phase within (settled c rate (restart c n within false s)) := by
  simp only [restart, Bool.false_eq_true, ite_false]
  split
  · exact no_request base (by simp [pendingTick, same, tick]) _
  · rename_i needed
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at needed
    have idle : (clocksOf q f).tick = none := by
      simp [clocksOf, pendingTick, ← same, needed.1.1]
    have live : (clocksOf q f).una < c.totalBytes := una.trans_lt needed.2
    have h := Request.grid (n := n) (phase := phase) (within := within) (rate := rate)
      (s := s) live idle
    cases within <;> rw [base] <;> exact h

end RoceProof
