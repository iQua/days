import Proof.Local.Case
import Proof.Local.SwitchComplete

/-! # A case that meets the premises

The states of [Case.lean](Case.lean) meet the premises of the six theorems about calls: the state of each
worker is the part of the serial state, and both calls return. Packet 7 arrives at switch 3 and gets the
congestion bit there, while switch 2 still transmits its own copy. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-! ## The premises -/

set_option maxHeartbeats 1000000 in
theorem store : StoreProof.StoreInv StoreProof.payloadOf (G).packets := by stores [g]

theorem queue₀ : waiting L₀ = [9] := rfl

theorem unlisted (f : event.FlowId) : stage_index.KeyedList.first_position seat.index.generators_by_flow f = ok none := by
  runs []

theorem part₀ : Part n₀ G L₀ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats (L₀).hosts 0 = some (h₀, seat) from rfl).symm.trans h
    cases Completion.same ((unlisted f).symm.trans r)
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, g, l₀, state, n₀, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, l₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, l₀, state, slice_val'] at h
  orders := nofun
  store := store
  lstore := by stores [l₀]
  bare := uncut
  rests := nofun
  held := each (by rw [queue₀]; simp only [g, l₀, entries]; exact gone (by decide))
    (by simp only [g, l₀, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, nofun⟩ fun w => absurd w (by decide))
    (by simp only [g, l₀, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) fun p a b c => by
    rw [queue₀]; simp only [g, l₀, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone (by simpa using c)

theorem part₂ : Part n₂ G L₂ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, l₂, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, l₂, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, g, l₂, state, n₂, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, g, l₂, state, n₂, slice_val'] using h
  orders := fun _ _ => rfl
  store := store
  lstore := by stores [l₂]
  bare := uncut
  rests := nofun
  held := each (by simp only [g, l₂, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, nofun⟩ nofun) (by simp only [g, l₂, entries]; exact gone (quiet _)) (by simp only [g, l₂, entries]; exact gone (quiet _)) fun p a b c => by
    simp only [g, l₂, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone (quiet _)

theorem part₃ : Part n₃ G L₃ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, l₃, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, l₃, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, g, l₃, state, n₃, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, g, l₃, state, n₃, slice_val'] using h
  orders := fun _ _ => rfl
  store := store
  lstore := by stores [l₃]
  bare := uncut
  rests := nofun
  held := each (by simp only [g, l₃, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩⟩ nofun) (by simp only [g, l₃, entries]; exact gone (quiet _)) (by simp only [g, l₃, entries]; exact gone (quiet _)) fun p a b c => by
    simp only [g, l₃, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone (quiet _)

/-! ## The premises about packets -/

/-- The serial count of the transmissions of a packet covers those of both workers. -/
theorem share₃ (p : ℕ) : sent (packets L₂ p) + sent (packets L₃ p) ≤ sent (packets G p) := by
  revert p; exact each (by decide) (by decide) (by decide) fun p a b c => by
    simp only [g, l₂, l₃, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c, sent]

theorem share₀ (p : ℕ) : sent (packets L₂ p) + sent (packets L₀ p) ≤ sent (packets G p) := by
  revert p; exact each (by decide) (by decide) (by decide) fun p a b c => by
    simp only [g, l₂, l₀, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c, sent]

/-- Switch 3 has received the packet, and does not transmit it. -/
theorem fresh (y) (h : packets L₃ arrives.payload.val = some y) : y.resident.transmitters = 0 := by
  simp only [l₃, entries] at h; cases h; rfl

/-- The port of switch 3 has no control state, and the packet is no RoCE data. -/
theorem sole₃ : Sole L₃ := fun s here u mem => by
  cases (show LocalProof.vec (L₃).switch_states 0 = some s₃ from rfl).symm.trans here
  simp only [s₃, switch, vec_val, List.mem_singleton] at mem
  exact mem ▸ trivial
theorem small₃ (y) (h : packets L₃ arrives.payload.val = some y) : Small (G).image y.descriptor := fun _ kind _ => by
  simp only [l₃, entries] at h; cases h; cases kind

/-- Switch 2 still transmits it. -/
theorem away (y) (h : packets L₂ arrives.payload.val = some y) : y.resident.transmitters ≠ 0 := by
  simp only [l₂, entries] at h; cases h; decide

/-! ## The theorems on the case -/

/-- The arrival of packet 7 at switch 3: both calls return, schedule the same events, and leave the state
    of the worker of switch 3 and the state of the worker of switch 2 as parts of the serial state. -/
theorem switch_case : ∃ g' l' c, arrival G n₃ arrives (vec []) = ok (.Ok (), g', c) ∧ arrival L₃ n₃ arrives (vec []) = ok (.Ok (), l', c) ∧
    Part n₃ g' l' ∧ Part n₂ g' L₂ := by
  obtain ⟨g', c, serial⟩ := arrival_serial
  obtain ⟨l', c', local'⟩ := arrival_local
  obtain ⟨rfl, T⟩ := switch_remote_arrival_same part₃ rfl rfl sole₃ small₃ fresh nofun (needless rfl) (unpicked rfl) serial local'
  exact ⟨g', l', c, serial, local', T.part, switch_remote_arrival_elsewhere part₂ part₃ rfl ⟨by decide, fun _ => by simp [home, n₂, n₃]⟩ rfl sole₃ small₃ fresh nofun (needless rfl) (unpicked rfl) (lone uncut) share₃ away serial local'⟩

/-- The completion of packet 7 at switch 2, in the same words. Switch 3 has received the packet already. -/
theorem departure_case : ∃ g' l' c, departure G n₂ leaves (vec []) = ok (.Ok (), g', c) ∧ departure L₂ n₂ leaves (vec []) = ok (.Ok (), l', c) ∧
    Part n₂ g' l' ∧ Part n₃ g' L₃ := by
  obtain ⟨g', c, serial⟩ := departure_serial
  obtain ⟨l', c', local'⟩ := departure_local
  obtain ⟨rfl, T⟩ := switch_tx_complete_same part₂ rfl rfl (lone uncut _) serial local'
  exact ⟨g', l', c, serial, local', T.part, switch_tx_complete_elsewhere part₃ part₂ rfl ⟨by decide, fun _ => by simp [home, n₂, n₃]⟩ rfl (lone uncut)
    (fun p => Nat.add_comm _ _ ▸ share₃ p) serial local'⟩

/-- The completion of packet 8 at host 0, in the same words. -/
theorem host_case : ∃ g' l' c, completion G n₀ completes (vec []) = ok (.Ok (), g', c) ∧ completion L₀ n₀ completes (vec []) = ok (.Ok (), l', c) ∧
    Part n₀ g' l' ∧ Part n₂ g' L₂ := by
  obtain ⟨g', c, serial⟩ := completion_serial
  obtain ⟨l', c', local'⟩ := completion_local
  obtain ⟨rfl, T⟩ := host_tx_complete_same part₀ rfl (lone uncut _) serial local'
  exact ⟨g', l', c, serial, local', T.part, host_tx_complete_elsewhere part₂ part₀ rfl ⟨by decide, fun e => by cases e⟩ share₀ (lone uncut) serial local'⟩

end LocalCase
