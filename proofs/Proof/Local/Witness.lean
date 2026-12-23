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

theorem entries (mode node hosts sw b ps x y z) (p : ℕ) : packets (state mode node hosts sw b ps x y z) p =
    (ps.find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := by
  simp [packets, StoreProof.specOf, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, state, vec_val]
  rfl

/-- The packets 7, 8 and 9, and no others. -/
theorem each {P : ℕ → Prop} (seven : P 7) (eight : P 8) (nine : P 9) (no : ∀ p, p ≠ 7 → p ≠ 8 → p ≠ 9 → P p) (p : ℕ) : P p := by
  by_cases a : p = 7
  · exact a ▸ seven
  · by_cases b : p = 8
    · exact b ▸ eight
    · by_cases c : p = 9
      · exact c ▸ nine
      · exact no p a b c

theorem gone {w : Prop} {a : Option LocalProof.Entry} : Held w a none :=
  ⟨fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

/-- Both states hold the packet. -/
theorem both {w : Prop} {a b : LocalProof.Entry} (copy : LocalProof.Copy a b) (waits : w → b.resident.transmitters = 0 ∧ a.sourceTime = b.sourceTime) :
    Held w (some a) (some b) := ⟨fun _ e => by cases e; exact ⟨_, rfl, copy⟩, fun h _ _ e f => by cases e; cases f; exact waits h⟩

macro "stores" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp +decide [StoreProof.StoreInv, StoreProof.Distinct, StoreProof.payloadOf, state, vec_val, held, segment, $ls,*])

set_option maxHeartbeats 1000000 in
theorem store : StoreProof.StoreInv StoreProof.payloadOf (G).packets := by stores [g]

theorem part₀ : Part n₀ G L₀ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  free := rfl
  bare := rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, g, l₀, state, n₀, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, l₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, l₀, state, slice_val'] at h
  orders := nofun
  store := store
  lstore := by stores [l₀]
  held := each (by simp only [g, l₀, entries]; exact gone)
    (by simp only [g, l₀, entries]; exact both ⟨⟨_, rfl, id⟩, Nat.le_refl _, nofun⟩ fun w => absurd w (by decide))
    (by simp only [g, l₀, entries]; exact both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) fun p a b c => by
    simp only [g, l₀, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone

theorem part₂ : Part n₂ G L₂ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  free := rfl
  bare := rfl
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, l₂, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, g, l₂, state, n₂, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, g, l₂, state, n₂, slice_val'] using h
  orders := fun _ _ => rfl
  store := store
  lstore := by stores [l₂]
  held := each (by simp only [g, l₂, entries]; exact both ⟨⟨_, rfl, id⟩, Nat.le_refl _, nofun⟩ nofun) (by simp only [g, l₂, entries]; exact gone) (by simp only [g, l₂, entries]; exact gone) fun p a b c => by
    simp only [g, l₂, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone

theorem part₃ : Part n₃ G L₃ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  free := rfl
  bare := rfl
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, l₃, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, g, l₃, state, n₃, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, g, l₃, state, n₃, slice_val'] using h
  orders := fun _ _ => rfl
  store := store
  lstore := by stores [l₃]
  held := each (by simp only [g, l₃, entries]; exact both ⟨⟨_, rfl, id⟩, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩⟩ nofun) (by simp only [g, l₃, entries]; exact gone) (by simp only [g, l₃, entries]; exact gone) fun p a b c => by
    simp only [g, l₃, entries]; simp [held, segment, Ne.symm a, Ne.symm b, Ne.symm c]; exact gone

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
  obtain ⟨rfl, T⟩ := switch_remote_arrival_same part₃ rfl fresh serial local'
  exact ⟨g', l', c, serial, local', T.part, switch_remote_arrival_elsewhere part₂ part₃ (fun _ => by simp [home, n₂, n₃]) rfl fresh share₃ away serial local'⟩

/-- The completion of packet 7 at switch 2, in the same words. Switch 3 has received the packet already. -/
theorem departure_case : ∃ g' l' c, departure G n₂ leaves (vec []) = ok (.Ok (), g', c) ∧ departure L₂ n₂ leaves (vec []) = ok (.Ok (), l', c) ∧
    Part n₂ g' l' ∧ Part n₃ g' L₃ := by
  obtain ⟨g', c, serial⟩ := departure_serial
  obtain ⟨l', c', local'⟩ := departure_local
  obtain ⟨rfl, T⟩ := switch_tx_complete_same part₂ rfl serial local'
  exact ⟨g', l', c, serial, local', T.part, switch_tx_complete_elsewhere part₃ part₂ (fun _ => by simp [home, n₂, n₃]) rfl
    (fun p => Nat.add_comm _ _ ▸ share₃ p) serial local'⟩

/-- The completion of packet 8 at host 0, in the same words. -/
theorem host_case : ∃ g' l' c, completion G n₀ completes (vec []) = ok (.Ok (), g', c) ∧ completion L₀ n₀ completes (vec []) = ok (.Ok (), l', c) ∧
    Part n₀ g' l' ∧ Part n₂ g' L₂ := by
  obtain ⟨g', c, serial⟩ := completion_serial
  obtain ⟨l', c', local'⟩ := completion_local
  obtain ⟨rfl, T⟩ := host_tx_complete_same part₀ serial local'
  exact ⟨g', l', c, serial, local', T.part, host_tx_complete_elsewhere part₂ part₀ (fun e => by cases e) share₀ serial local'⟩

end LocalCase
