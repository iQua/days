import Proof.Local.SwiftRuns

/-! # The premises of the theorems on Swift hold in a case

The states and the calls are those of [SwiftRuns.lean](SwiftRuns.lean). Here the serial engine makes the same six calls, the state of each
worker is a part of the serial state, and each case applies a theorem of [SwiftCall.lean](SwiftCall.lean) for the worker of the call
and one for the other worker. -/

namespace LocalCase.Swift

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-! ## The serial runs -/

theorem tick_serial : ∃ g' c, swiftly z n₀ .HostPacingTimer paces (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.PacingTimer, 13000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem timeout_serial : ∃ g' c, swiftly z n₀ .HostRetransmissionTimeout expires (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.RetransmissionTimeout, 21000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem start_serial : ∃ g' c, swiftly z n₀ .HostTxReady serves (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.TxComplete, 14000, 9), (.RemoteArrival, 14000, 9)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem data_serial : ∃ g' c, swiftly z n₀ .HostRemoteArrival brings (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.PacingTimer, 14000, 11)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem ack_serial : ∃ g' c, swiftly z n₀ .HostRemoteArrival replies (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [(.RetransmissionTimeout, 21000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem plain_serial : ∃ g' c, swiftly z n₁ .HostRemoteArrival reaches (alloc.vec.Vec.new _) = ok (.Ok (), g', c) ∧ told c = [] :=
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
  constructor <;> simp [selects, LocalProof.hosts, home, n₀, n₁, swift, w₀, w₁, host, vec_val]

theorem swift_store : StoreProof.StoreInv StoreProof.payloadOf z.packets := by stores [z, token', data, waits, answer, comes]

theorem part₀ : Part n₀ z z₀ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := selects_none.1.symm
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats z₀.hosts 0 = some (w₀, listed 0#u64) from rfl).symm.trans h
    cases sole r; exact owners.1
  level := rfl
  scales := fun _ => by simp [swifts, HostArm.swiftTables, z, z₀, state, home, n₀, vec_val]
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, z, z₀, state, n₀, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, z₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, z₀, state, slice_val'] at h
  orders := nofun
  store := swift_store
  lstore := by stores [z₀, token', data, waits, answer]
  rests := nofun
  held := five (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide))
    (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) (gone (by decide))
    fun p x y z' w v => by
      rw [show waiting z₀ = [9] from rfl]; simp only [z, z₀, swift_entries]
      simp [token', data, waits, answer, comes, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w, Ne.symm v]; exact gone (by simpa using z')

theorem part₁ : Part n₁ z z₁ where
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
  scales := fun _ => by simp [swifts, HostArm.swiftTables, z, z₁, state, home, n₁, vec_val]; funext p; cases p <;> simp
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, z, z₁, state, n₁, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, z₁, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, z₁, state, slice_val'] at h
  orders := nofun
  store := swift_store
  lstore := by stores [z₁, comes]
  rests := nofun
  held := five (gone (by decide)) (gone (by decide)) (gone (by decide)) (gone (by decide)) (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) fun p x y z' w v => by
    rw [show waiting z₁ = [] from rfl]; simp only [z, z₁, swift_entries]
    simp [token', data, waits, answer, comes, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w, Ne.symm v]; exact gone (by simp)

theorem share (p : ℕ) : sent (packets z₁ p) + sent (packets z₀ p) ≤ sent (packets z p) := by
  revert p; exact five (by decide) (by decide) (by decide) (by decide) (by decide) fun p x y z' w v => by
    simp only [z, z₀, z₁, swift_entries]; simp [token', data, waits, answer, comes, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w, Ne.symm v, sent]

theorem idle₀ (p : ℕ) (y) (h : packets z₀ p = some y) : y.resident.transmitters = 0 := by
  revert y; revert p; exact five (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) nofun fun p x y z' w v e h => by
    simp only [z₀, swift_entries] at h; simp [token', data, waits, answer, Ne.symm x, Ne.symm y, Ne.symm z', Ne.symm w] at h

theorem chosen₀ : Chosen n₀ z := ⟨fun h => (by rw [show z.image = swift from rfl, selects_none.1] at h; cases h), fun _ s h => by cases (show (HostArm.states z.hosts)[0]? = some _ from rfl).symm.trans h; rfl⟩
theorem chosen₁ : Chosen n₁ z := ⟨fun h => (by rw [show z.image = swift from rfl, selects_none.2] at h; cases h), fun _ s h => by cases (show (HostArm.states z.hosts)[1]? = some _ from rfl).symm.trans h; rfl⟩

/-- Host 1 has no sender and no receiver of Swift, and its worker uses the common dispatcher. -/
theorem without₁ : Without n₁ z := fun s h => by
  cases (show (HostArm.states z.hosts)[1]? = some _ from rfl).symm.trans h
  exact ⟨rfl, fun x mem q is => by simp [w₁, source', vec_val] at mem; subst mem; cases is⟩
theorem forms : swifted z₀ = true ∧ swifted z₁ = false := ⟨rfl, rfl⟩

/-! ## The cases

Each call returns in both engines with the same events, and leaves the states of both workers as parts of the serial state. -/

/-- The sender emits its next packet. -/
theorem tick_case : ∃ g' l' c, Handles true z n₀ .HostPacingTimer paces g' c ∧ Handles true z₀ n₀ .HostPacingTimer paces l' c ∧ told c ≠ [] ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := tick_serial
  obtain ⟨l', c', local', _⟩ := tick_local
  obtain ⟨rfl, T⟩ := swift_pacing_same (F := true) part₀ rfl rfl rfl nofun chosen₀ (idle₀ _) (by decide) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, swift_pacing_elsewhere (F := true) part₁ part₀ apart₀ share (fun _ => rfl) rfl rfl rfl nofun chosen₀ (idle₀ _) (by decide) serial local'⟩

/-- The oldest packet of the sender is lost, and it starts again there. -/
theorem timeout_case : ∃ g' l' c, Handles true z n₀ .HostRetransmissionTimeout expires g' c ∧ Handles true z₀ n₀ .HostRetransmissionTimeout expires l' c ∧ told c ≠ [] ∧
    Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := timeout_serial
  obtain ⟨l', c', local', _⟩ := timeout_local
  obtain ⟨rfl, T⟩ := swift_timeout_same (F := true) part₀ rfl rfl nofun chosen₀ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, swift_timeout_elsewhere (F := true) part₁ part₀ apart₀ share rfl rfl nofun chosen₀ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) serial local'⟩

/-- The link of host 0 starts packet 9. Both tables keep it with the same header, which has the departure time now. -/
theorem start_case : ∃ g' l' c, Handles true z n₀ .HostTxReady serves g' c ∧ Handles true z₀ n₀ .HostTxReady serves l' c ∧ told c ≠ [] ∧
    (∃ x y, packets g' 9 = some x ∧ packets l' 9 = some y ∧ y.descriptor = x.descriptor) ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := start_serial
  obtain ⟨l', c', local', _⟩ := start_local
  obtain ⟨rfl, T, leaves⟩ := swift_ready_same (F := true) part₀ rfl rfl (by decide) (needless rfl) nofun serial local'
  obtain ⟨e, first, is⟩ : ∃ e, c.val.head? = some e ∧ e.payload.val = 9 := by
    unfold LocalCase.told at told
    cases h : c.val with
    | nil => simp [h] at told
    | cons e es => simp [h] at told; exact ⟨e, rfl, told.2.2.1⟩
  exact ⟨g', l', c, serial, local', by rw [told]; simp, (leaves 9 ⟨e, first, is.symm⟩).2, T.part,
    swift_ready_elsewhere (F := true) part₁ part₀ apart₀ share (fun q ⟨e', h, eq⟩ => by cases first.symm.trans h; subst eq; rw [is]; rfl) rfl rfl (by decide) (needless rfl) nofun serial local'⟩

/-- Data arrives, and the receiver of host 0 answers it. -/
theorem data_case : ∃ g' l' c, Handles true z n₀ .HostRemoteArrival brings g' c ∧ Handles true z₀ n₀ .HostRemoteArrival brings l' c ∧ told c ≠ [] ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := data_serial
  obtain ⟨l', c', local', _⟩ := data_local
  obtain ⟨rfl, T⟩ := swift_arrival_same (F := true) part₀ rfl rfl rfl rfl nofun chosen₀ (idle₀ _) (by decide) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part,
    swift_arrival_elsewhere (F := true) part₁ part₀ apart₀ share (fun _ h => by cases h) rfl rfl rfl rfl nofun chosen₀ (idle₀ _) (by decide) serial local'⟩

/-- An acknowledgment arrives, and the sender of host 0 changes its windows and its deadline. -/
theorem ack_case : ∃ g' l' c, Handles true z n₀ .HostRemoteArrival replies g' c ∧ Handles true z₀ n₀ .HostRemoteArrival replies l' c ∧ told c ≠ [] ∧ Part n₀ g' l' ∧ Part n₁ g' z₁ := by
  obtain ⟨g', c, serial, told⟩ := ack_serial
  obtain ⟨l', c', local', _⟩ := ack_local
  obtain ⟨rfl, T⟩ := swift_arrival_same (F := true) part₀ rfl rfl rfl rfl nofun chosen₀ (idle₀ _) (by decide) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part,
    swift_arrival_elsewhere (F := true) part₁ part₀ apart₀ share (fun _ h => by cases h) rfl rfl rfl rfl nofun chosen₀ (idle₀ _) (by decide) serial local'⟩

/-- A packet without a transport arrives at host 1. The serial engine uses the dispatcher of Swift, and the worker the common one. -/
theorem plain_case : ∃ g' l' c, Handles true z n₁ .HostRemoteArrival reaches g' c ∧ Handles false z₁ n₁ .HostRemoteArrival reaches l' c ∧ Part n₁ g' l' ∧ Part n₀ g' z₀ := by
  obtain ⟨g', c, serial, _⟩ := plain_serial
  obtain ⟨l', c', local', _⟩ := plain_local
  have fresh : ∀ y, packets z₁ reaches.payload.val = some y → y.resident.transmitters = 0 := fun _ h => by cases h; rfl
  obtain ⟨rfl, T⟩ := swift_arrival_same (F := false) part₁ rfl rfl rfl rfl (fun _ => without₁) chosen₁ fresh (by decide) serial local'
  exact ⟨g', l', c, serial, local', T.part, swift_arrival_elsewhere (F := false) part₀ part₁ apart₁ (fun p => Nat.add_comm _ _ ▸ share p) (fun _ h => by cases h) rfl rfl rfl rfl
    (fun _ => without₁) chosen₁ fresh (by decide) serial local'⟩

end LocalCase.Swift
