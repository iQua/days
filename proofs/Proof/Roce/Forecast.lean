import Proof.Roce.Initial

/-! The two validation allowances, including the amount M10 deducts
from the host wake count. A pinned deadline may already be overdue.
A pair can be unarmed at entry and later be disarmed many times. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

def wakeCredit (c : SenderConfig) (k : Nat) := if c.rtoNs = 0 then 0 else k

structure Funded (c : SenderConfig) (x : ClockState) (stop : Nat) (first : Option Nat)
    (ticks replies : Nat) (held : Bool) (bill : Usage) : Prop where
  data : bill.ordinary ≤ ticks
  pacing : bill.pacing + booked stop x ≤ ticks +
    RoceSpec.extra c.windowBytes c.totalBytes x.una c.mtuBytes ticks held
  timeout : bill.timers + wakeCredit c ticks ≤
    RoceSpec.installations first x.timer stop c.rtoNs ticks replies

theorem history_funded {c : SenderConfig} {x : ClockState} {stop first replies : Nat}
    {bill : Usage} {t : Nat} {held : Bool} (hp : 0 < c.pacingIntervalNs)
    (mtu : 0 < c.mtuBytes) (hist : History c stop x first first bill)
    (initial : Band c x first first t t)
    (feedback : bill.replies ≤ replies)
    (fits : let k := slots t stop c.pacingIntervalNs
            k + RoceSpec.extra c.windowBytes c.totalBytes x.una c.mtuBytes k held ≤ maxU64) :
    Funded c x stop (some first) (slots t stop c.pacingIntervalNs) replies held bill := by
  obtain ⟨ordinary, pacing, timers, idle⟩ := history_bound hp mtu hist initial
  refine ⟨ordinary, pacing.trans (Nat.add_le_add_left
    (extra_covers c x stop t held mtu fits) _), ?_⟩
  let k := slots t stop c.pacingIntervalNs
  by_cases off : idleChain c.rtoNs k x.timer
  · rw [idle off]
    have credit : wakeCredit c k = 0 := by
      unfold wakeCredit
      unfold idleChain at off
      split <;> grind
    rw [credit]
    exact Nat.zero_le _
  · have lower := initial_reserve c.rtoNs stop first k replies x.timer off
    dsimp only [k] at lower
    unfold wakeCredit
    split <;> omega

def initialState (g : RustTime.image.FlowGeneratorState) (r : RustTime.image.RoceGenerator) :=
  clocksOf (PfcControl.Grid.senderState g r) (windowFloor g r)

open Aeneas Aeneas.Std RustTime.image
open PfcControl.Grid (senderConfig senderState)

theorem Admitted.reserve {g : FlowGeneratorState} {r : RoceGenerator} {i : Inventory}
    {bill : Usage} {first : U64} {replies : Nat}
    (entry : Admitted g r i) (active : i.gated = false) (start : i.first = some first)
    (hist : History (senderConfig r) i.stop.val (initialState g r) first.val first.val bill)
    (feedback : bill.replies ≤ replies)
    (fits : let k := opportunityCount g r i.gated i.stop i.first
            k + RoceSpec.extra r.window_bytes.val r.pacer.total_bytes.val r.snd_una.val
              r.pacer.mtu_bytes.val k r.window_parked ≤ maxU64) :
    Funded (senderConfig r) (initialState g r) i.stop.val (i.first.map UScalar.val)
      (opportunityCount g r i.gated i.stop i.first) replies r.window_parked bill := by
  have schedule := entry.schedule
  have safe := entry.stopped
  rw [active] at schedule
  rw [start, Option.map_some] at safe
  have clock (on : (senderState g r).pacer = .armed) :
      (senderState g r).nextTickNs = some g.next_emission.departure_time_ns.val := by
    simp only [senderState] at on ⊢
    simp only [on, show Pacer.armed ≠ .parked by decide, ite_false]
  have band := initial_band _ _ _ _ _ _ entry.state.period clock entry.state.floor
    entry.state.completion.mp safe schedule
  simp only [opportunityCount, active, start, Option.map_some, ← opening_slots] at fits ⊢
  exact history_funded entry.state.period entry.state.mtu hist band feedback fits

end RoceProof
