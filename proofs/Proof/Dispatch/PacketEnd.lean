import Proof.Dispatch.CompletionArm

/-! # An arriving packet ends

Every arrival at a host, and a dropped arrival at a switch, makes its packet terminal.
`Ended` says what remains of the packet table. The store releases the packet only if no
transmitter holds it, and then no LP decodes it. -/

namespace DispatchProof.PacketEnd

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm

variable {H : Type}

/-- The packets `m` after packet `p` of `x` ended, in a machine `before`. -/
structure Ended (image : SimulationImage (family (Role H))) (before : MachineState (family (Role H))) (x : Rust)
    (p : Nat) (m : StoreSpec.Map (StoreSpec.Entry RustTime.image.PacketDescriptor)) : Prop where
  /-- A packet that is still stored is the same packet with the same transmissions. -/
  kept : ∀ q e', m q = some e' → ∃ e, packets x q = some e ∧ e'.descriptor = e.descriptor ∧
    e'.sourceTime = e.sourceTime ∧ e'.resident.transmitters = e.resident.transmitters ∧
    (e'.resident.terminal = true → e.resident.terminal = true ∨ q = p ∧ 0 < e'.resident.transmitters)
  /-- Its entry as an LP decodes it stays, or no LP holds it. -/
  moved : ∀ q, (m q).map resident = (packets x q).map resident ∨
    ∀ n ∈ image.nodes, q ∉ (before.localState n).wireCopies
  /-- The packet itself ended, and a packet that ended before stays ended. -/
  over : ∀ e', m p = some e' → e'.resident.terminal = true
  lasts : ∀ q e', m q = some e' → e'.resident.terminal = false → ∃ e, packets x q = some e ∧ e.resident.terminal = false ∧
    e.sourceTime = e'.sourceTime ∧ e.descriptor = e'.descriptor
  /-- The packet waits nowhere. -/
  away : ∀ n ∈ image.nodes, p ∉ (before.localState n).serviceQueue

/-- **The arriving packet ends.** `drop` is the store's step in `deliver`. -/
theorem ended {S : Storage Rust (Role H)} {image : SimulationImage (family (Role H))}
    {before : MachineState (family (Role H))} {course : Course} {x : Rust} {e : Event}
    {m : StoreSpec.Map (StoreSpec.Entry RustTime.image.PacketDescriptor)}
    (real : Real S x)
    (read : ∀ n ∈ image.nodes, (S.rows x n.kind)[n.stateSlot]?.map (decode (R := Role H) (S.table x)) =
      some (before.localState n))
    (on : OnCourse image course before) (live : e ∈ before.pending) (came : Arrives e)
    (step : StoreSpec.drop (packets x) e.payload false = .ok m) : Ended image before x e.payload m := by
  have away : ∀ n ∈ image.nodes, e.payload ∉ (before.localState n).serviceQueue :=
    fun n mem waits => (on.queued n mem _ waits).2 e live came rfl
  unfold StoreSpec.drop at step
  cases old : packets x e.payload with
  | none => rw [old] at step; cases step
  | some r =>
  rw [old] at step
  obtain rfl := Except.ok.inj step
  have own : ∀ e', StoreSpec.settle (packets x) e.payload { r with resident := r.resident.drop } false e.payload = some e' →
      e'.resident.terminal = true := by
    intro e' now
    unfold StoreSpec.settle at now
    split at now
    · simp [StoreSpec.Map.erase] at now
    · simp only [StoreSpec.Map.put, if_true, Option.some.injEq] at now
      subst now; rfl
  have other : ∀ q, q ≠ e.payload → StoreSpec.settle (packets x) e.payload { r with resident := r.resident.drop } false q = packets x q := by
    intro q ne
    unfold StoreSpec.settle
    split <;> simp [StoreSpec.Map.erase, StoreSpec.Map.put, ne]
  refine ⟨fun q e' now => ?_, fun q => ?_, own, fun q e' now alive => ?_, away⟩
  rotate_right
  · by_cases eq : q = e.payload
    · subst eq; rw [own e' now] at alive; cases alive
    · rw [other q eq] at now; exact ⟨e', now, alive, rfl, rfl⟩
  · unfold StoreSpec.settle at now
    by_cases eq : q = e.payload
    · subst eq
      split at now
      · simp [StoreSpec.Map.erase] at now
      · rename_i kept
        simp only [StoreSpec.Map.put, if_true, Option.some.injEq] at now
        subst now
        refine ⟨r, old, rfl, rfl, rfl, fun _ => .inr ⟨rfl, Nat.pos_of_ne_zero fun free => kept ?_⟩⟩
        have free : r.resident.transmitters = 0 := free
        simp [QueueSpec.Resident.released, QueueSpec.Resident.drop, free]
    · have now : packets x q = some e' := by
        split at now <;> simpa [StoreSpec.Map.erase, StoreSpec.Map.put, eq] using now
      exact ⟨e', now, rfl, rfl, rfl, .inl⟩
  · unfold StoreSpec.settle
    by_cases eq : q = e.payload
    · subst eq
      split
      · rename_i released
        refine .inr fun n mem holds => ?_
        have free : r.resident.transmitters = 0 := by
          by_contra ne
          simp [QueueSpec.Resident.released, QueueSpec.Resident.drop, ne] at released
        have none' := real.counted _ r old
        rw [free] at none'
        have here := read n mem
        obtain ⟨row, at', eq⟩ := Option.map_eq_some_iff.mp here
        have busy : row.busy = some e.payload := by
          rcases List.mem_append.mp holds with waits | serves
          · exact absurd waits (away n mem)
          · rw [← eq] at serves
            simpa [decode] using serves
        have inside := List.mem_of_getElem? at'
        have total : 0 < serving S x e.payload := by
          unfold serving
          clear eq here holds mem
          obtain ⟨i, k, j⟩ := n
          cases k
          · exact Nat.add_pos_left (List.countP_pos_iff.mpr ⟨row, inside, by simpa using busy⟩) _
          · exact Nat.add_pos_right _ (List.countP_pos_iff.mpr ⟨row, inside, by simpa using busy⟩)
        omega
      · left; simp [StoreSpec.Map.put, old, resident]
    · left
      split <;> simp [StoreSpec.Map.erase, StoreSpec.Map.put, eq]

end DispatchProof.PacketEnd
