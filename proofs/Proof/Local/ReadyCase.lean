import Proof.Local.Network
import Proof.Local.Returns
import Proof.Local.SwitchTxReady

/-! # A start at a port with DRR

The network of [Network.lean](Network.lean). Packets 7 and 8 of one class wait at switch 3, and switch 2 still
transmits packet 9. The start serves packet 7, and the service finds packet 8 of the same class, so the class
keeps its deficit. Both calls return, in `Full`. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-- A switch with one DRR port of two classes on `link`. -/
def fair (link : U64) (queue : List U64) (busy : Option U64) : image.SwitchState :=
  { physical_switch := link, next_origin_seq := 5#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some link, scheduler := .DeficitRoundRobin ⟨vec [1500#u64, 1500#u64], vec [0#u64, 0#u64], 0#u64⟩,
      queue_capacity_packets := 100#u64, drop_mark := .TailDrop, pfc := none, queue := ⟨queue, queue.length⟩, in_service := busy,
      tx_ready_pending := true }] (by simp) }

def r₂ := fair 1#u64 [] (some 9#u64)
def r₃ := fair 2#u64 [7#u64, 8#u64] none

def r : scalar.TransitionState := state .Full none (.Table ⟨vec [host 0#u64 [] none 0#u64, host 9#u64 [] none 0#u64], vec [seat, seat]⟩) [r₂, r₃] [vec [0#u64], vec [2000#u64]]
  [held 7#u64 0#u64 0#u64, held 8#u64 1000#u64 0#u64, held 9#u64 2000#u64 1#u64] (by decide) (by decide) (by decide)
def k₂ : scalar.TransitionState := state .Full (some n₂) .Empty [r₂] [vec [0#u64]] [held 9#u64 2000#u64 1#u64] (by decide) (by decide) (by decide)
def k₃ : scalar.TransitionState := state .Full (some n₃) .Empty [r₃] [vec [2000#u64]] [held 7#u64 0#u64 0#u64, held 8#u64 1000#u64 0#u64] (by decide) (by decide) (by decide)

def ready : event.Event := ⟨⟨5#u64, 2#u16, 3#u64, 4#u64⟩, 3#u64, .TxReady, 2#u64⟩


scoped notation "start" => scalar.switch.TransitionState.switch_tx_ready_with false false false

theorem start_local : ∃ l' c, start k₃ n₃ ready (vec []) none = ok (.Ok false, l', c, none) := by
  -- The queue may wrap around before or after packet 8.
  cases h : alloc.collections.vec_deque.VecDeque.moved 2 2 2 <;> exact ⟨_, _, by runs [h]⟩

theorem start_serial : ∃ g' c, start r n₃ ready (vec []) none = ok (.Ok false, g', c, none) ∧ ¬Tabled g' := by
  cases h : alloc.collections.vec_deque.VecDeque.moved 2 2 2 <;> exact ⟨_, _, by runs [h], by simp [Tabled, HostArm.states, vlit]⟩

/-! ## The premises -/

theorem ready_store : StoreProof.StoreInv StoreProof.payloadOf r.packets := by stores [r]

theorem ready₂ : Part n₂ r k₂ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, k₂, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, k₂, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, r, k₂, state, n₂, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, r, k₂, state, n₂, slice_val'] using h
  orders := fun _ _ => rfl
  store := ready_store
  lstore := by stores [k₂]
  bare := uncut
  rests := nofun
  held := each (by simp only [r, k₂, entries]; exact gone (quiet _)) (by simp only [r, k₂, entries]; exact gone (quiet _))
    (by simp only [r, k₂, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, nofun⟩ nofun) fun p a b c => by
    simp only [r, k₂, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone (quiet _)

theorem ready₃ : Part n₃ r k₃ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, k₃, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, k₃, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, r, k₃, state, n₃, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, r, k₃, state, n₃, slice_val'] using h
  orders := fun _ _ => rfl
  store := ready_store
  lstore := by stores [k₃]
  bare := uncut
  rests := fun p h => by
    rcases List.mem_pair.mp (show p ∈ [7, 8] from h) with rfl | rfl <;> (unfold Idle; simp only [k₃, entries]; exact ⟨_, rfl, rfl⟩)
  held := each (by simp only [r, k₃, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ nofun)
    (by simp only [r, k₃, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ nofun) (by simp only [r, k₃, entries]; exact gone (quiet _)) fun p a b c => by
    simp only [r, k₃, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone (quiet _)

theorem ready_share (p : ℕ) : sent (packets k₂ p) + sent (packets k₃ p) ≤ sent (packets r p) := by
  revert p; exact each (by decide) (by decide) (by decide) fun p a b c => by
    simp only [r, k₂, k₃, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c, sent]

/-- Switch 2 has none of the packets that wait at switch 3. -/
theorem ready_away : ∀ p ∈ queued k₃, packets k₂ p = none := fun p mem => by
  rcases List.mem_pair.mp (show p ∈ [7, 8] from mem) with rfl | rfl <;> (simp only [k₂, entries]; rfl)

/-- The start at switch 3: both calls return, schedule the same events, and leave the state of the worker of
    switch 3 and the state of the worker of switch 2 as parts of the serial state. -/
theorem ready_case : ∃ g' l' c, start r n₃ ready (vec []) none = ok (.Ok false, g', c, none) ∧ start k₃ n₃ ready (vec []) none = ok (.Ok false, l', c, none) ∧
    Part n₃ g' l' ∧ Part n₂ g' k₂ := by
  obtain ⟨g', c, serial, plain⟩ := start_serial
  obtain ⟨l', c', local'⟩ := start_local
  obtain ⟨rfl, z, moved, T⟩ := switch_tx_ready_same ready₃ rfl (needless rfl) (fun _ old => old.1 rfl) (by decide) uncut serial local'
  cases (moved.handed T.whole).bare plain
  obtain ⟨z, moved, P⟩ := switch_tx_ready_elsewhere ready₂ ready₃ ⟨by decide, fun _ => by simp [home, n₂, n₃]⟩ rfl (needless rfl) (fun _ old => old.1 rfl) (by decide) uncut ready_share
    (fun p mem y here => nomatch (ready_away p mem).symm.trans here) (fun p mem here => absurd (ready_away p mem) here) serial local'
  cases (moved.handed P.whole).bare plain
  exact ⟨g', l', c, serial, local', T.part, P⟩

end LocalCase
