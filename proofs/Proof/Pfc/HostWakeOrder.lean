import Proof.Pfc.Threshold

/-! A PAUSE delivered after a runtime RESUME at the same instant
cannot be from that lane. The two trigger phases follow from the
hysteresis rule on a valid monitor, including its imported assertion. -/

namespace PfcControl.HostWake

open DaysExecutor LeanGuard.Days.Semantics
open LeanGuard.Days.LinkReplay (Monitor)

inductive Triggered (t : Threshold.Trigger) (r : Threshold.Request) : Prop
  | enqueue {ε : Type} {policy : Except ε Aqm.Action} {m : Monitor} {a : Threshold.Arrival}
      (valid : Threshold.Valid m)
      (phase : t.key.phase = eventPhase .remoteArrival)
      (step : Threshold.arrive t (some m) policy = .ok a)
      (emitted : a.update.record.bind Threshold.Record.request = some r)
  | service {m : Monitor} {u : Threshold.Update}
      (valid : Threshold.Valid m)
      (phase : t.key.phase = eventPhase .txReady)
      (step : Threshold.drain t (some m) = some u)
      (emitted : u.record.bind Threshold.Record.request = some r)

private theorem raised {m : Monitor} {t : Threshold.Trigger} {r : Threshold.Request}
    (valid : Threshold.Valid m) (enabled : m.xoff ≠ 0)
    (sent : (Threshold.change t m .enqueue (m.occupancy + t.bytes)).record.bind
      Threshold.Record.request = some r) : r.header.pause = true := by
  have band := (valid.resolve_left enabled).2.2.2
  cases old : m.asserted
  · by_cases crossed : m.xoff ≤ m.occupancy + t.bytes <;>
      simp [Threshold.change, Pfc.occupancyTransition, old, crossed, Threshold.Record.request] at sent
    rw [← sent]
  · simp [old] at band
    have above : ¬ m.occupancy + t.bytes ≤ m.xon := by omega
    simp [Threshold.change, Pfc.occupancyTransition, old, above, Threshold.Record.request] at sent

private theorem lowered {m : Monitor} {t : Threshold.Trigger} {r : Threshold.Request}
    (valid : Threshold.Valid m) (enabled : m.xoff ≠ 0)
    (sent : (Threshold.change t m .drain (m.occupancy - t.bytes)).record.bind
      Threshold.Record.request = some r) : r.header.pause = false := by
  have band := (valid.resolve_left enabled).2.2.2
  cases old : m.asserted
  · simp [old] at band
    have below : ¬ m.xoff ≤ m.occupancy - t.bytes := by omega
    simp [Threshold.change, Pfc.occupancyTransition, old, below, Threshold.Record.request] at sent
  · by_cases crossed : m.occupancy - t.bytes ≤ m.xon <;>
      simp [Threshold.change, Pfc.occupancyTransition, old, crossed, Threshold.Record.request] at sent
    rw [← sent]

theorem Triggered.phase {t : Threshold.Trigger} {r : Threshold.Request} (h : Triggered t r) :
    t.key.phase = if r.header.pause then 0 else 2 := by
  cases h with
  | @enqueue ε policy m a valid phase run sent =>
    unfold Threshold.arrive at run
    split at run
    · cases run; contradiction
    cases policy with
    | error => cases run
    | ok choice =>
      cases run
      simp only at sent
      split at sent
      · contradiction
      rename_i on
      rw [raised valid (fun off => on (.inl off)) sent, phase]
      rfl
  | service valid phase run sent =>
    rw [Threshold.drain] at run
    split at run
    · cases run; contradiction
    rename_i on
    split at run
    · cases run
      rw [lowered valid on sent, phase]
      rfl
    · contradiction

/-- One incoming host control in delivery order. A generated frame
retains its trigger key. Imported frames have no in-run parent. -/
structure Item where
  input : Port
  frame : Frame
  lane : Nat
  parent : Option EventKey
  stop : Nat
  pairs : List Parked

structure Lane where
  controller : NodeId
  first : Nat
  delay : Nat

/-- The same controller, checkpoint cursor and link delay for all
occurrences of one channel. The receiver may see different classes. -/
inductive Sent (route : Lane) (a : Item) : Prop
  | imported (old : a.parent = none) (source : a.frame.controller = route.controller)
      (cursor : a.frame.seq < route.first)
  | generated {t : Threshold.Trigger} {r : Threshold.Request}
      (origin : a.parent = some t.key)
      (source : a.frame.controller = route.controller) (cursor : route.first ≤ a.frame.seq)
      (arrives : a.frame.now = t.key.timeNs + route.delay)
      (request : a.frame.header = r.header) (edge : Triggered t r)

/-- T11 supplies strict receiving key order and the fact that
successive origin slots at one sending LP have nondecreasing parent keys. -/
def Earlier (a b : Item) : Prop :=
  a.frame.event.key < b.frame.event.key ∧
  ∀ t u, a.parent = some t → b.parent = some u →
    a.frame.controller = b.frame.controller → a.frame.seq < b.frame.seq → t ≤ u

theorem different_lane {route : Nat → Lane} {a b : Item}
    (first : Sent (route a.lane) a) (second : Sent (route b.lane) b)
    (later : Earlier a b) (same : a.frame.now = b.frame.now)
    (fresh : a.parent ≠ none) (release : a.frame.header.pause = false)
    (pause : b.frame.header.pause = true) :
    a.lane ≠ b.lane := by
  intro eq
  rw [← eq] at second
  obtain ⟨order, sent⟩ := later
  change EventKey.lexLT _ _ at order
  simp only [EventKey.lexLT, Frame.event] at order
  cases first with
  | imported old => exact fresh old
  | @generated t r left source start arrival req edge =>
    cases second with
    | imported _ owner cursor =>
      rw [source, owner] at order
      omega
    | @generated u s right owner _ due header other =>
      have phase := edge.phase
      have next := other.phase
      rw [source, owner] at order
      rw [← req, release, ite_eq_right (by decide)] at phase
      rw [← header, pause, ite_eq_left rfl] at next
      have chronological := sent _ _ left right (source.trans owner.symm) (by omega)
      change EventKey.lexLE _ _ at chronological
      unfold EventKey.lexLE at chronological
      omega

end PfcControl.HostWake
