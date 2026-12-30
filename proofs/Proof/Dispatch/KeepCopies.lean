import Proof.Dispatch.LinkCopy

/-! # Packet updates between services

A host may receive a header while its sender still has a completion.
Ending a packet or adding another packet leaves this transmission alone. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm

variable {x y : Rust} {p : Nat} {d d' : image.PacketDescriptor}
  {S : StateFamily} {image : SimulationImage S} {s : MachineState S}
  {n : NodeDescriptor} {a : Event} {r : TransitionResult S n.kind}

theorem header_iff {k : RustTime.image.PacketKind} :
    kindOf k = .roceTrimmed ↔ ∃ h, k = .RoceTrimmed h := by
  cases k <;> simp [kindOf]

theorem saved_absent (old : packets x p = none) : saved x.packets p = 0#u32 := by
  have off : StoreProof.storeView x.packets p = none := Option.map_eq_none_iff.mp old
  simp [saved, off]

theorem transmitted_saved (same : saved y.packets p = saved x.packets p) (d : RustTime.image.PacketDescriptor) :
    transmitted y p d = transmitted x p d := by
  by_cases zero : saved x.packets p = 0#u32
  · rw [transmitted_zero (same.trans zero), transmitted_zero zero]
  unfold transmitted
  cases left : StoreProof.storeView y.packets p <;> cases right : StoreProof.storeView x.packets p <;>
    simp only [saved, left, right, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at same zero
  · exact False.elim (zero trivial)
  · exact absurd same.symm zero
  · exact False.elim (zero trivial)
  · unfold StoreProof.sent
    cases d.kind <;> simp [same]

theorem active_saved {e : StoreSpec.Entry RustTime.image.PacketDescriptor} :
    active x p e = ((resident e).stamp, transmitted x p (resident e).packet) := by
  simp only [active, transmitted, resident, Resident.seen]
  generalize e.descriptor = d
  obtain ⟨_, _, _, _, k⟩ := d
  cases StoreProof.storeView x.packets p with
  | none => cases k <;> rfl
  | some v =>
    by_cases zero : v.before_trim = 0#u32
    · simp only [StoreProof.sent_plain _ zero]
    · cases k <;> simp only [StoreProof.sent, zero, ite_false]

theorem serving_kept {H : Type} {bits : SentBits} {hosts : Rust → List (Row H)}
    (lengths : saved y.packets p = saved x.packets p)
    (current : (storage bits hosts).table y p = (storage bits hosts).table x p) :
    ((storage bits hosts).table y).serving p = ((storage bits hosts).table x).serving p := by
  let f := fun e : Model.Resident => (e.stamp, transmitted x p e.packet)
  have eq := congrArg (Option.map f) current
  change ((packets y p).map resident).map f = ((packets x p).map resident).map f at eq
  rw [Option.map_map, Option.map_map] at eq
  change (packets y p).map (active y p) = (packets x p).map (active x p)
  simpa only [show active y p = f ∘ resident by
                funext e; rw [active_saved, transmitted_saved lengths]; rfl,
              show active x p = f ∘ resident by funext e; exact active_saved] using eq

/-- The same for a packet that may be gone. Then the table shows none in both states. -/
theorem serving_stored {H : Type} {bits : SentBits} {hosts : Rust → List (Row H)}
    (lengths : packets y p ≠ none → saved y.packets p = saved x.packets p)
    (current : (storage bits hosts).table y p = (storage bits hosts).table x p) :
    ((storage bits hosts).table y).serving p = ((storage bits hosts).table x).serving p := by
  by_cases none' : packets y p = none
  · have eq : (packets y p).map resident = (packets x p).map resident := current
    rw [none', Option.map_none, eq_comm, Option.map_eq_none_iff] at eq
    change (packets y p).map (active y p) = (packets x p).map (active x p)
    rw [none', eq]; rfl
  · exact serving_kept (lengths none') current

theorem Alike.transmitted_copy (alike : Alike d' d) (lengths : saved y.packets p = saved x.packets p) :
    copyOf p (transmitted y p d') = copyOf p (transmitted x p d) := by
  rw [transmitted_saved lengths]
  have base : copyOf p d' = copyOf p d := by rw [copyOf, copyOf, alike.facts]
  by_cases marked : kindOf d.kind = .roceTrimmed
  · obtain ⟨h, kind⟩ := header_iff.mp marked
    obtain ⟨h', kind'⟩ := header_iff.mp (alike.kind.trans marked)
    unfold transmitted StoreProof.sent
    cases StoreProof.storeView x.packets p with
    | none => exact base
    | some v =>
      simp only [kind, kind']
      split
      · exact base
      · simp [copyOf, factsOf, alike.flow, kindOf]
  · have uncut : ∀ q : RustTime.image.PacketDescriptor, kindOf q.kind ≠ .roceTrimmed → transmitted x p q = q := by
      intro q off
      unfold transmitted StoreProof.sent
      split
      · rename_i _ _ _ trimmed
        exact absurd (header_iff.mpr ⟨_, trimmed⟩) off
      · rfl
    rwa [uncut d marked, uncut d' (fun h => marked (alike.kind.symm.trans h))]

/-- Old entries may disappear. New ones have no outstanding service
and cannot already be trimmed. -/
theorem SavedCopies.kept (copies : SavedCopies image x s) (canonical : CanonicalPending s.pending)
    (live : a ∈ s.pending) (idle : a.kind ≠ .txComplete)
    (late : ∀ c ∈ r.children, a.key.timeNs ≤ c.key.timeNs)
    (quiet : ∀ c ∈ r.children, c.kind ≠ .txComplete)
    (lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p)
    (stored : ∀ p e, packets y p = some e →
      (∃ v, packets x p = some v ∧ Alike e.descriptor v.descriptor ∧
        e.resident.transmitters = v.resident.transmitters) ∨
      (packets x p = none ∧ kindOf e.descriptor.kind ≠ .roceTrimmed ∧
        ∀ b ∈ s.pending, b.kind = .txComplete → b.payload ≠ p)) :
    SavedCopies image y (materializeScalarResult image n a r s) := by
  have old : ∀ b ∈ (materializeScalarResult image n a r s).pending, b.kind = .txComplete → b ∈ s.pending := by
    intro b mem kind
    rcases pending_after canonical b mem with child | prev
    · exact absurd kind (quiet b child)
    · exact prev.1
  refine ⟨?_, ?_, fun b mem kind => copies.origin b (old b mem kind) kind, ?_⟩
  · intro p e now nz
    rw [lengths p (by rw [now]; simp)] at nz
    rcases stored p e now with ⟨v, was, alike, count⟩ | ⟨none, _⟩
    · obtain ⟨one, header, due⟩ := copies.single _ _ was nz
      exact ⟨count.trans one, header_iff.mp (alike.kind.trans (header_iff.mpr header)),
        due.step canonical live (fun h => idle h.1) late (fun c mem done => absurd done (quiet c mem))⟩
    · exact absurd (saved_absent none) nz
  · intro b mem kind e now
    rcases stored _ _ now with ⟨v, was, alike, _⟩ | ⟨_, _, free⟩
    · exact (copies.serving b (old b mem kind) kind v was).trans (alike.transmitted_copy (lengths _ (by rw [now]; simp))).symm
    · exact absurd rfl (free b (old b mem kind) kind)
  · intro p e now marked t setting
    rcases stored _ _ now with ⟨v, was, alike, _⟩ | ⟨_, plain, _⟩
    · rw [alike.facts] at marked
      rw [copyOf, alike.facts]
      exact copies.header p v was marked t setting
    · exact absurd marked plain

end DispatchProof.SwitchArm
