import Proof.Roce.Advance

/-! Amortized pacing count. A progressing ACK can move the bound
for a closed window back by one slot. It pays with a packet that is
no longer outstanding. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

def spare (c : SenderConfig) (x : ClockState) (stop lo hi : Nat) : Nat :=
  if c.windowBytes = 0 ∨ slots lo stop c.pacingIntervalNs = 0 then 0
  else slots hi stop c.pacingIntervalNs + packets (c.totalBytes - x.una) c.mtuBytes

def booked (stop : Nat) (x : ClockState) : Nat :=
  (x.tick.any (· ≤ stop)).toNat

def charge (blocked : Bool) : Nat := if blocked then 0 else 1

variable {c : SenderConfig} {x y : ClockState} {cut phase n lo hi stop : Nat} {blocked : Bool}

theorem Band.booked_slots (h : Band c x cut phase lo hi) (hp : 0 < c.pacingIntervalNs) :
    booked stop x ≤ slots lo stop c.pacingIntervalNs := by
  unfold booked
  cases eq : x.tick with
  | none => exact Nat.zero_le _
  | some t =>
    by_cases early : t ≤ stop
    · have reserve := (slots_positive hp).mpr (((h.scheduled _ eq).2.1).trans early)
      simp [early]
      exact reserve
    · simp [early]

theorem Drift.carries (d : Drift c x y n phase) (h : Band c x cut phase lo hi) :
    booked stop x ≤ booked stop y := by
  unfold booked
  cases d with
  | stay _ same _ => rw [same]
  | grid idle _ _ _ _ => simp [idle]
  | floor saved _ _ _ _ _ | anchor saved _ _ _ _ _ => simp [(h.held _ saved).1]

structure Progress (c : SenderConfig) (x y : ClockState) : Prop where
  order : x.una ≤ y.una
  head : x.una = y.una → x.cursor = x.una → y.cursor = y.una
  fresh : x.una < y.una →
    boundary c x.una = true ∧ boundary c y.una = true ∧ y.una ≤ c.totalBytes

theorem spare_progress (h : Band c x cut phase lo hi) (hp : 0 < c.pacingIntervalNs)
    (mtu : 0 < c.mtuBytes) (move : Progress c x y) :
    spare c y stop lo (nextBound x y lo hi) ≤ spare c x stop lo hi := by
  simp only [spare, nextBound]
  split
  · exact le_rfl
  split
  · rename_i fresh
    obtain ⟨a, b, upper⟩ := move.fresh fresh
    have count := advance_cost mtu fresh upper a b
    have room := slots_move (stop := stop) hp h.upper
    omega
  · rename_i same
    rw [le_antisymm move.order (Nat.le_of_not_lt same)]

theorem firing_spends (h : Band c x cut phase lo hi) (hp : 0 < c.pacingIntervalNs)
    (step : Firing c x y n blocked) (body : n ≤ stop) :
    let t := afterTick c n blocked
    charge blocked + slots t stop c.pacingIntervalNs ≤ slots lo stop c.pacingIntervalNs ∧
    1 + (slots t stop c.pacingIntervalNs + spare c y stop t (n + c.pacingIntervalNs)) ≤
      slots lo stop c.pacingIntervalNs + spare c x stop lo hi := by
  have ⟨_, start, forBlock⟩ := h.scheduled n step.armed
  have valid := (slots_positive hp).mpr (start.trans body)
  have keep := step.kept
  cases blocked
  · have paid := slots_spend hp start body
    have room := slots_mono (p := c.pacingIntervalNs) (stop := stop)
      (show hi ≤ n + c.pacingIntervalNs by have := h.upper; omega)
    simp only [afterTick, charge, Bool.false_eq_true, ite_false, spare, keep]
    split_ifs <;> omega
  · obtain ⟨on, pos, _⟩ := step.closed rfl
    have paid := slots_spend hp (forBlock pos) body
    have room := slots_mono (p := c.pacingIntervalNs) (stop := stop) start
    simp only [afterTick, charge, ite_true, spare, keep, on, false_or, Nat.ne_of_gt valid,
      ite_false, Nat.zero_add]
    split <;> omega

theorem extra_covers (c : SenderConfig) (x : ClockState) (stop first : Nat)
    (held : Bool) (mtu : 0 < c.mtuBytes)
    (fits : let k := slots first stop c.pacingIntervalNs
            k + RoceSpec.extra c.windowBytes c.totalBytes x.una c.mtuBytes k held ≤ maxU64) :
    spare c x stop first first ≤ RoceSpec.extra c.windowBytes c.totalBytes x.una c.mtuBytes
      (slots first stop c.pacingIntervalNs) held := by
  simp only [spare, RoceSpec.extra, max_eq_left (show 1 ≤ c.mtuBytes from mtu)] at fits ⊢
  split_ifs at fits ⊢ <;> omega

end RoceProof
