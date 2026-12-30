import Proof.Dispatch.LinkCopy
import Proof.Dispatch.ServeResides

/-! # Copies at service

A ready event runs after all simultaneous upstream completions. A service
therefore takes the descriptor in the queue, even at the cut switch. -/

namespace DispatchProof

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Completion ServiceProof

theorem Model.Serves.completes {R : NodeKind → Type} {image : SimulationImage (family R)}
    {port : Port R} {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {s : MachineState (family R)}
    {r : TransitionResult (family R) n.kind}
    (body : Serves image port h n a mark (s.localState n) seq rows req r)
    (b : Event) (child : b ∈ r.children) (done : b.kind = .txComplete) :
    b.key.originNode = n.id ∧ b.payload ∈ (s.localState n).serviceQueue := by
  have owner : n.id = a.target.val := by obtain ⟨_, _, _, _, owner, _⟩ := body; exact owner
  obtain ⟨_, _, _, ⟨none, _⟩ |
    ⟨i, v, d, arr, next, f, rfl, at', _, _, children, _, control, _⟩⟩ := body.shape
  · rw [none] at child; cases child
  rw [children] at child
  rcases List.mem_append.mp child with ahead | pair
  · obtain ⟨x, here, rfl⟩ := List.mem_map.mp ahead
    rw [(control x (Option.mem_toList.mp here)).kind] at done; cases done
  · rcases List.mem_cons.mp pair with rfl | rest
    · exact ⟨owner.symm, List.mem_of_getElem? at'⟩
    · obtain rfl := List.mem_singleton.mp rest; cases done

namespace SwitchArm

variable {H : Type} {image : SimulationImage (family (Role H))} {s : MachineState (family (Role H))}
  {x y : Rust} {n : NodeDescriptor} {a : Event} {r : TransitionResult (family (Role H)) n.kind}

theorem serving_clear (bits : SentBits) (hosts : Rust → List (Row H)) (p : Nat)
    (clean : saved x.packets p = 0#u32) :
    ((storage bits hosts).table x).serving p = (((storage bits hosts).table x) p).map Resident.seen := by
  change (packets x p).map _ = ((packets x p).map _).map _
  rw [Option.map_map]
  exact congrArg (fun f => (packets x p).map f) (funext fun _ => active_zero clean)

/-- The ready handler only starts a transmission. It can change a
timestamp or CE, neither of which changes the physical identity. A switch port can also put a
control packet into the store, which no LP holds and no completion names. -/
theorem SavedCopies.serviced {stop : Nat} {cut : Option Nat} {net : RustTime.image.SimulationImage}
    (copies : SavedCopies image x s) (canonical : CanonicalPending s.pending) (sound : Sound image s)
    (least : IsLeastEligible (FelSpec.Eligible stop cut) a s.pending) (ready : a.kind = .txReady)
    (state : CutState image s (IsHeader x)) (mem : n ∈ image.nodes)
    (identity : ∀ p e, packets x p = some e → image.packetIdentity p =
      let t := (factsOf e.descriptor).original net
      ⟨p, t.flow.val, t.size.val, t.kind⟩)
    (old : ∀ p e, packets y p = some e → (∃ v, packets x p = some v ∧ Alike e.descriptor v.descriptor) ∨
      (factsOf e.descriptor).kind ≠ .roceTrimmed ∧ p ∉ (s.localState n).serviceQueue ∧
        ∀ b ∈ s.pending, b.kind = .txComplete → b.payload ≠ p)
    (lengths : saved y.packets = saved x.packets)
    (started : ∀ b ∈ r.children, b.kind = .txComplete →
      b.key.originNode = n.id ∧ b.payload ∈ (s.localState n).serviceQueue) :
    SavedCopies image y (materializeScalarResult image n a r s) := by
  have clean := copies.ready sound least ready
  refine ⟨fun p _ _ nz => absurd ((congrFun lengths p).trans (clean p)) nz, ?_, ?_, ?_⟩
  · intro b here kind e stored
    rcases old _ _ stored with ⟨v, was, alike⟩ | ⟨_, away, free⟩
    swap
    · rcases pending_after canonical b here with child | prev
      · exact absurd (started b child kind).2 away
      · exact absurd rfl (free b prev.1 kind)
    rw [transmitted_zero ((congrFun lengths _).trans (clean _)), copyOf, alike.facts]
    rcases pending_after canonical b here with child | prev
    · obtain ⟨fromHere, waits⟩ := started b child kind
      unfold SimulationImage.wirePacket
      rw [fromHere]
      exact copies.physical was (state.queued n mem _ waits) (identity _ _ was)
    · have before := copies.serving b prev.1 kind _ was
      rw [transmitted_zero (clean _)] at before
      exact before
  · intro b here kind marked
    rcases pending_after canonical b here with child | prev
    · obtain ⟨fromHere, waits⟩ := started b child kind
      exact ⟨n, mem, fromHere.symm, state.port n mem _ waits (fromHere ▸ marked)⟩
    · exact copies.origin b prev.1 kind marked
  · intro p e held kind t ht
    rcases old _ _ held with ⟨v, was, alike⟩ | ⟨plain, _⟩
    swap; · exact absurd kind plain
    rw [alike.facts] at kind
    rw [copyOf, alike.facts]
    exact copies.header p v was kind t ht

/-- A service without a control packet. -/
theorem SavedCopies.service {stop : Nat} {cut : Option Nat} {net : RustTime.image.SimulationImage}
    (copies : SavedCopies image x s) (canonical : CanonicalPending s.pending) (sound : Sound image s)
    (least : IsLeastEligible (FelSpec.Eligible stop cut) a s.pending) (ready : a.kind = .txReady)
    (state : CutState image s (IsHeader x)) (mem : n ∈ image.nodes)
    (identity : ∀ p e, packets x p = some e → image.packetIdentity p =
      let t := (factsOf e.descriptor).original net
      ⟨p, t.flow.val, t.size.val, t.kind⟩)
    (old : ∀ p e, packets y p = some e → ∃ v, packets x p = some v ∧ Alike e.descriptor v.descriptor)
    (lengths : saved y.packets = saved x.packets)
    (started : ∀ b ∈ r.children, b.kind = .txComplete →
      b.key.originNode = n.id ∧ b.payload ∈ (s.localState n).serviceQueue) :
    SavedCopies image y (materializeScalarResult image n a r s) :=
  copies.serviced (net := net) canonical sound least ready state mem identity (fun p e h => .inl (old p e h)) lengths started

/-- A host builds an intact packet and starts it in the same call. -/
theorem SavedCopies.launched {stop : Nat} {cut : Option Nat} {q : Nat}
    (copies : SavedCopies image x s) (canonical : CanonicalPending s.pending) (sound : Sound image s)
    (least : IsLeastEligible (FelSpec.Eligible stop cut) a s.pending) (ready : a.kind = .txReady)
    (lengths : saved y.packets = saved x.packets) (others : ∀ p, p ≠ q → packets y p = packets x p)
    (made : ∀ e, packets y q = some e → (factsOf e.descriptor).kind ≠ .roceTrimmed ∧ image.packetIdentity q = copyOf q e.descriptor)
    (whole : image.headerAt n.id q = false) (free : ∀ b ∈ s.pending, b.kind = .txComplete → b.payload ≠ q)
    (started : ∀ b ∈ r.children, b.kind = .txComplete → b.key.originNode = n.id ∧ b.payload = q) :
    SavedCopies image y (materializeScalarResult image n a r s) := by
  have clean := copies.ready sound least ready
  refine ⟨fun p _ _ nz => absurd ((congrFun lengths p).trans (clean p)) nz, ?_, ?_, ?_⟩
  · intro b here kind e stored
    rw [transmitted_zero ((congrFun lengths _).trans (clean _))]
    rcases pending_after canonical b here with child | prev
    · obtain ⟨fromHere, rfl⟩ := started b child kind
      rw [← (made e stored).2]
      exact whole_copy (by rw [fromHere]; exact whole)
    · have before := copies.serving b prev.1 kind e (others _ (free b prev.1 kind) ▸ stored)
      rwa [transmitted_zero (clean _)] at before
  · intro b here kind marked
    rcases pending_after canonical b here with child | prev
    · obtain ⟨fromHere, rfl⟩ := started b child kind
      rw [fromHere, whole] at marked; cases marked
    · exact copies.origin b prev.1 kind marked
  · intro p e held kind t ht
    by_cases new : p = q
    · subst new; exact absurd kind (made e held).1
    · exact copies.header p e (others p new ▸ held) kind t ht

end SwitchArm
end DispatchProof
