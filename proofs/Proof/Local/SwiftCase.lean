import Proof.Local.SwiftRuns

/-! # The premises of the theorems on Swift hold in a case

The states and the calls are those of [SwiftRuns.lean](SwiftRuns.lean). Here the serial engine makes the same calls, the state of each
worker is a part of the serial state, and each case applies a theorem of [SwiftCall.lean](SwiftCall.lean) for the worker of the call
and one for the other worker. -/

namespace LocalCase.Swift

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-! ## The serial runs -/

theorem tick_serial : ∃ g' c, swiftly (z ticks) n₀ .HostPacingTimer paces (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.TxReady, 13000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem timeout_serial : ∃ g' c, swiftly (z ticks) n₀ .HostRetransmissionTimeout expires (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem start_serial : ∃ g' c, swiftly (z queues) n₀ .HostTxReady serves (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.TxComplete, 14000, 9), (.RemoteArrival, 14000, 9)] ∧ ¬Tabled g' :=
  ⟨_, _, by swift_runs, by simp [told, vlit], by simp [Tabled, HostArm.states, vlit]⟩
theorem frame_serial : ∃ g' c, swiftly (z turns) n₀ .HostTxReady serves (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.TxComplete, 14000, 12), (.RemoteArrival, 14000, 12)] ∧ ¬Tabled g' :=
  ⟨_, _, by swift_runs, by simp [told, vlit], by simp [Tabled, HostArm.states, vlit]⟩
theorem data_serial : ∃ g' c, swiftly (z ticks) n₀ .HostRemoteArrival brings (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.TxReady, 13000, 12), (.PacingTimer, 14000, 11)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem ack_serial : ∃ g' c, swiftly (z ticks) n₀ .HostRemoteArrival replies (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.RetransmissionTimeout, 21000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem plain_serial : ∃ g' c, swiftly (z ticks) n₁ .HostRemoteArrival reaches (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩

/-! ## The premises -/

theorem swift_entries (mode node hosts sw b ps x y z i) (p : ℕ) : packets { state mode node hosts sw b ps x y z with image := i } p =
    (ps.find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := entries mode node hosts sw b ps x y z p

/-- The packets 7 to 11, and no others. -/
theorem five {P : ℕ → Prop} (seven : P 7) (eight : P 8) (nine : P 9) (ten : P 10) (eleven : P 11) (no : ∀ p, p ≠ 7 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → P p) (p : ℕ) : P p := by
  by_cases h : p = 11
  · exact h ▸ eleven
  · revert h; revert p; exact each' (fun _ => seven) (fun _ => eight) (fun _ => nine) (fun _ => ten) fun p x y z w v => no p x y z w v

theorem selects_none : selects swift n₀ = false ∧ selects swift n₁ = false := by
  constructor <;> simp [selects, LocalProof.hosts, home, n₀, n₁, swift, ticks, w₀, w₁, host, vec_val]

variable (h : image.HostState)

theorem swift_store : StoreProof.StoreInv StoreProof.payloadOf (z h).packets := by stores [z, token', data, waits, answer, comes]

theorem part₀ (line : ∀ p ∈ waiting (z₀ h), p = 9) : Part n₀ (z h) (z₀ h) where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := selects_none.1.symm
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats (z₀ _).hosts 0 = some (_, listed 0#u64) from rfl).symm.trans h
    cases sole r; exact owners.1
  level := rfl
  scales := fun _ => by funext p; cases p <;> simp [swifts, HostArm.swiftTables, z, z₀, state, home, n₀, vec_val]
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, z, z₀, state, n₀, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, z₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, z₀, state, slice_val'] at h
  orders := nofun
  store := swift_store h
  lstore := by stores [z₀, token', data, waits, answer]
  bare := uncut
  rests := nofun
  held := five (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd (line _ w) (by decide)) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd (line _ w) (by decide))
    (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd (line _ w) (by decide)) (gone fun w => absurd (line _ w) (by decide))
    fun p x y z' w v => by
      have out := fun w => z' (line p w)
      revert out; generalize (p ∈ waiting (z₀ h)) = m; intro out
      simp only [z, z₀, swift_entries]
      simp [token', data, waits, answer, comes, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w, Ne.symm v]; exact gone out

theorem part₁ : Part n₁ (z h) z₁ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := selects_none.2.symm
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats z₁.hosts 0 = some (w₁, listed 1#u64) from rfl).symm.trans h
    cases sole r; exact owners.2.2.2
  level := rfl
  scales := fun _ => by funext p; cases p <;> simp [swifts, HostArm.swiftTables, z, z₁, state, home, n₁, vec_val]
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, z, z₁, state, n₁, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, z₁, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, z₁, state, slice_val'] at h
  orders := nofun
  store := swift_store h
  lstore := by stores [z₁, comes]
  bare := uncut
  rests := nofun
  held := five (gone (by decide)) (gone (by decide)) (gone (by decide)) (gone (by decide)) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) fun p x y z' w v => by
    rw [show waiting z₁ = [] from rfl]; simp only [z, z₁, swift_entries]
    simp [token', data, waits, answer, comes, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w, Ne.symm v]; exact gone (by simp)

theorem share (p : ℕ) : sent (packets z₁ p) + sent (packets (z₀ h) p) ≤ sent (packets (z h) p) := by
  revert p; exact five (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) fun p x y z' w v => by
    simp only [z, z₀, z₁, swift_entries]; simp [token', data, waits, answer, comes, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w, Ne.symm v, sent]

theorem idle₀ (p : ℕ) (y) (here : packets (z₀ h) p = some y) : y.resident.transmitters = 0 := by
  revert y; revert p; exact five (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) nofun fun p x y z' w v e here => by
    simp only [z₀, swift_entries] at here; simp [token', data, waits, answer, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w] at here

theorem chosen₀ (own : h.roce_selective = none) : Chosen n₀ (z h) := ⟨fun h => (by rw [show (z _).image = swift from rfl, selects_none.1] at h; cases h), fun _ s h => by cases (show (HostArm.states (z _).hosts)[0]? = some _ from rfl).symm.trans h; exact own⟩
theorem chosen₁ : Chosen n₁ (z h) := ⟨fun h => (by rw [show (z _).image = swift from rfl, selects_none.2] at h; cases h), fun _ s h => by cases (show (HostArm.states (z _).hosts)[1]? = some _ from rfl).symm.trans h; rfl⟩

/-- Host 1 has no sender and no receiver of Swift, and its worker uses the common dispatcher. -/
theorem without₁ : Without n₁ (z h) := by
  constructor <;> intro s here <;>
    cases (show (HostArm.states (z h).hosts)[1]? = some _ from rfl).symm.trans here <;>
    exact ⟨rfl, fun x mem q is => by simp [w₁, source', vec_val] at mem; subst mem; cases is⟩
theorem forms : swifted (z₀ h) = true ∧ swifted z₁ = false := ⟨rfl, rfl⟩

/-! ## The cases

Each call returns in both engines with the same events, and leaves the states of both workers as parts of the serial state. -/

theorem line₀ {m : image.HostState} (empty : m = ticks ∨ m = turns) : ∀ p ∈ waiting (z₀ m), p = 9 := by rcases empty with rfl | rfl <;> exact nofun
theorem line₁ : ∀ p ∈ waiting (z₀ queues), p = 9 := fun _ h => by simpa [show waiting (z₀ queues) = [9] from rfl] using h

/-- Flow 0 starts at host 0. -/
theorem roots₀ (own : ∀ v ∈ h.generators.val, v.flow = 0#u64) : Roots (z h).image n₀ (z₀ h).hosts := fun s _ seat v mem => by
  cases (show seats (z₀ h).hosts 0 = some (h, listed 0#u64) from rfl).symm.trans seat
  rw [own v mem]; exact owners.1
theorem own₀ : (∀ v ∈ queues.generators.val, v.flow = 0#u64) ∧ ∀ v ∈ turns.generators.val, v.flow = 0#u64 := by simp [queues, turns, w₀, vec_val, source']

/-- The time of the sender has come, and it asks for its turn at the card. -/
theorem tick_case : ∃ g' l' c, Handles true false false (z ticks) n₀ .HostPacingTimer paces g' c ∧ Handles true false false (z₀ ticks) n₀ .HostPacingTimer paces l' c ∧ told c ≠ [] ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := tick_serial
  obtain ⟨l', c', local', _⟩ := tick_local
  have P := part₀ ticks (line₀ (.inl rfl))
  obtain ⟨rfl, T⟩ := swift_pacing_same (F := true) (S := false) (D := false) (D' := false) P rfl rfl rfl nofun (idle₀ _ _) (by decide) (fun _ => rfl) nofun serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, swift_pacing_elsewhere (F := true) (S := false) (D := false) (D' := false) (part₁ _) P apart₀ (share _) (fun _ => rfl) rfl rfl rfl (lone uncut) (fun _ => rfl) nofun (idle₀ _ _) (by decide) nofun serial local'⟩

/-- The oldest packet of the sender is lost, and it starts again there. -/
theorem timeout_case : ∃ g' l' c, Handles true false false (z ticks) n₀ .HostRetransmissionTimeout expires g' c ∧ Handles true false false (z₀ ticks) n₀ .HostRetransmissionTimeout expires l' c ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := timeout_serial
  obtain ⟨l', c', local', _⟩ := timeout_local
  have P := part₀ ticks (line₀ (.inl rfl))
  obtain ⟨rfl, T⟩ := swift_timeout_same (F := true) (S := false) (D := false) (D' := false) P rfl rfl nofun (chosen₀ _ rfl) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) serial local'
  exact ⟨g', l', c, serial, local', T.part, swift_timeout_elsewhere (F := true) (S := false) (D := false) (D' := false) (part₁ _) P apart₀ (share _) rfl (lone uncut) rfl nofun (chosen₀ _ rfl) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) serial local'⟩

/-- What host 0 has in service, as `Serving` says it. -/
theorem serving {l : scalar.TransitionState} {q : ℕ} (is : sending l = some q) (r : ℕ) : Serving l r ↔ r = q := by
  obtain ⟨⟨s, i⟩, seat, at'⟩ := Option.bind_eq_some_iff.mp is
  obtain ⟨p, serves, rfl⟩ := Option.map_eq_some_iff.mp at'
  refine ⟨fun ⟨p', ⟨s', i', seat', serves'⟩, eq⟩ => ?_, fun eq => ⟨p, ⟨s, i, seat, serves⟩, eq⟩⟩
  cases seat.symm.trans seat'
  cases serves.symm.trans serves'
  exact eq

/-- The link of host 0 starts packet 9. Both tables keep it with the same header, which has the departure time now. -/
theorem start_case : ∃ g' l' c, Handles true false false (z queues) n₀ .HostTxReady serves g' c ∧ Handles true false false (z₀ queues) n₀ .HostTxReady serves l' c ∧ told c ≠ [] ∧
    (∃ x y, packets g' 9 = some x ∧ packets l' 9 = some y ∧ y.descriptor = x.descriptor) ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told, plain⟩ := start_serial
  obtain ⟨l', c', local', _, sends⟩ := start_local
  have P := part₀ queues line₁
  obtain ⟨rfl, y, moved, T, leaves⟩ := swift_ready_same (F := true) (S := false) (D := false) (D' := false) P rfl rfl (by decide) (roots₀ _ own₀.1) (needless rfl) uncut nofun nofun (fun _ => rfl) serial local'
  cases (moved.handed T.whole).bare plain
  obtain ⟨y, moved, Q⟩ := swift_ready_elsewhere (F := true) (S := false) (D := false) (D' := false) (part₁ _) P apart₀ (share _) (fun q h => by rw [(serving sends q).mp h]; rfl) rfl rfl (by decide) (roots₀ _ own₀.1) (needless rfl) uncut nofun nofun (fun _ => rfl) serial local'
  cases (moved.handed Q.whole).bare plain
  exact ⟨g', l', c, serial, local', by rw [told]; simp, (leaves 9 ((serving sends _).mpr rfl)).2, T.part, Q⟩

/-- It is the turn of the sender: the host builds its next frame, and the link starts it. -/
theorem frame_case : ∃ g' l' c, Handles true false false (z turns) n₀ .HostTxReady serves g' c ∧ Handles true false false (z₀ turns) n₀ .HostTxReady serves l' c ∧ told c ≠ [] ∧
    (∃ x y, packets g' 12 = some x ∧ packets l' 12 = some y ∧ y.descriptor = x.descriptor) ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told, plain⟩ := frame_serial
  obtain ⟨l', c', local', _, sends⟩ := frame_local
  have P := part₀ turns (line₀ (.inr rfl))
  obtain ⟨rfl, y, moved, T, leaves⟩ := swift_ready_same (F := true) (S := false) (D := false) (D' := false) P rfl rfl (by decide) (roots₀ _ own₀.2) (needless rfl) uncut nofun nofun (fun _ => rfl) serial local'
  cases (moved.handed T.whole).bare plain
  obtain ⟨y, moved, Q⟩ := swift_ready_elsewhere (F := true) (S := false) (D := false) (D' := false) (part₁ _) P apart₀ (share _) (fun q h => by rw [(serving sends q).mp h]; rfl) rfl rfl (by decide) (roots₀ _ own₀.2) (needless rfl) uncut nofun nofun (fun _ => rfl) serial local'
  cases (moved.handed Q.whole).bare plain
  exact ⟨g', l', c, serial, local', by rw [told]; simp, (leaves 12 ((serving sends _).mpr rfl)).2, T.part, Q⟩

/-- Data arrives, and the receiver of host 0 answers it. -/
theorem data_case : ∃ g' l' c, Handles true false false (z ticks) n₀ .HostRemoteArrival brings g' c ∧ Handles true false false (z₀ ticks) n₀ .HostRemoteArrival brings l' c ∧ told c ≠ [] ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := data_serial
  obtain ⟨l', c', local', _⟩ := data_local
  have P := part₀ ticks (line₀ (.inl rfl))
  obtain ⟨rfl, T⟩ := swift_arrival_same (F := true) (S := false) (D := false) (D' := false) P rfl rfl rfl (unpicked rfl) nofun nofun (chosen₀ _ rfl) (idle₀ _ _) (by decide) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, swift_arrival_elsewhere (F := true) (S := false) (D := false) (D' := false) (part₁ _) P apart₀ (share _) (fun _ h => by cases h) rfl rfl rfl (unpicked rfl) nofun (lone uncut) nofun (chosen₀ _ rfl) (idle₀ _ _) (by decide) serial local'⟩

/-- An acknowledgment arrives, and the sender of host 0 changes its windows and its deadline. -/
theorem ack_case : ∃ g' l' c, Handles true false false (z ticks) n₀ .HostRemoteArrival replies g' c ∧ Handles true false false (z₀ ticks) n₀ .HostRemoteArrival replies l' c ∧ told c ≠ [] ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := ack_serial
  obtain ⟨l', c', local', _⟩ := ack_local
  have P := part₀ ticks (line₀ (.inl rfl))
  obtain ⟨rfl, T⟩ := swift_arrival_same (F := true) (S := false) (D := false) (D' := false) P rfl rfl rfl (unpicked rfl) nofun nofun (chosen₀ _ rfl) (idle₀ _ _) (by decide) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, swift_arrival_elsewhere (F := true) (S := false) (D := false) (D' := false) (part₁ _) P apart₀ (share _) (fun _ h => by cases h) rfl rfl rfl (unpicked rfl) nofun (lone uncut) nofun (chosen₀ _ rfl) (idle₀ _ _) (by decide) serial local'⟩

/-- A packet without a transport arrives at host 1. The serial engine uses the dispatcher of Swift, and the worker the common one. -/
theorem plain_case : ∃ g' l' c, Handles true false false (z ticks) n₁ .HostRemoteArrival reaches g' c ∧ Handles false false false z₁ n₁ .HostRemoteArrival reaches l' c ∧ Part n₁ g' l' ∧ Part n₀ g' (z₀ ticks) := by
  obtain ⟨g', c, serial, _⟩ := plain_serial
  obtain ⟨l', c', local', _⟩ := plain_local
  have fresh : ∀ y, packets z₁ reaches.payload.val = some y → y.resident.transmitters = 0 := fun _ h => by cases h; rfl
  obtain ⟨rfl, T⟩ := swift_arrival_same (F := false) (S := false) (D := false) (D' := false) (part₁ _) rfl rfl rfl (unpicked rfl) nofun (fun _ => without₁ _) (chosen₁ _) fresh (by decide) serial local'
  exact ⟨g', l', c, serial, local', T.part, swift_arrival_elsewhere (F := false) (S := false) (D := false) (D' := false) (part₀ _ (line₀ (.inl rfl))) (part₁ _) apart₁ (fun p => Nat.add_comm _ _ ▸ share _ p) (fun _ h => by cases h) rfl rfl rfl
    (unpicked rfl) nofun (lone uncut) (fun _ => without₁ _) (chosen₁ _) fresh (by decide) serial local'⟩

end LocalCase.Swift
