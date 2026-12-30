import Proof.Dispatch.Target
import Proof.PacketStore.Slab

/-! # Scalar state slots, private updates and the prepared image

The full Scalar run has no per-LP remapping. Its slot indices refer to
the arena of the selected kind. A handler writes the selected slot and
the cursor for that LP. All other declared slots remain unchanged. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof FelProof.Live Aeneas Aeneas.Std Result RustTime

variable {S : StateFamily} (image : SimulationImage S)

def Agrees (arena : StateArena S) (s : MachineState S) : Prop :=
  ∀ n ∈ image.nodes, (arena n.kind)[n.stateSlot]? = some (s.localState n)

def write (arena : StateArena S) (n : NodeDescriptor) (v : RoleState S n.kind) : StateArena S :=
  fun k => if h : n.kind = k then (arena k).set n.stateSlot (h ▸ v) else arena k

/-- This is the complete Scalar path through the slot selector. -/
theorem scalar_slot (n : Descriptor) :
    ∃ slot, scalar.state_slot none n = ok (.Ok slot) ∧ slot.val = (descriptor n).stateSlot :=
  ⟨UScalar.cast .Usize n.state_slot, by simp [scalar.state_slot, lift],
    StoreProof.cast_u32 n.state_slot⟩

variable {image} {arena : StateArena S} {s : MachineState S}

theorem Agrees.read (agree : Agrees image arena s) (n : Descriptor)
    (mem : descriptor n ∈ image.nodes) :
    ∃ slot, scalar.state_slot none n = ok (.Ok slot) ∧
      (arena (descriptor n).kind)[slot.val]? = some (s.localState (descriptor n)) := by
  obtain ⟨slot, call, index⟩ := scalar_slot n
  exact ⟨slot, call, by rw [index]; exact agree _ mem⟩

theorem private_slot (owned : ExactStateOwnership image) {n m : NodeDescriptor}
    (left : n ∈ image.nodes) (right : m ∈ image.nodes) (same : n.kind = m.kind)
    (slot : n.stateSlot = m.stateSlot) : n = m := by
  obtain ⟨owner, _, _, _, sole⟩ := (owned.2 _ _).mp (owned.1 m right)
  exact (sole n left same slot).trans (sole m right rfl rfl).symm

theorem Agrees.store (agree : Agrees image arena s) (owned : ExactStateOwnership image)
    {f : Frame S} (mem : f.node ∈ image.nodes) (b : Reply) :
    Agrees image (write arena f.node f.result.nextState) (commit image s b f) := by
  intro n declared
  have before := agree n declared
  by_cases same : n = f.node
  · subst n
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp before
    simp [write, commit, materializeScalarResult, bound]
  · by_cases role : f.node.kind = n.kind
    · have dif : f.node.stateSlot ≠ n.stateSlot :=
        fun eq => same (private_slot owned mem declared role eq).symm
      simpa [write, role, List.getElem?_set_ne dif, commit, materializeScalarResult, same]
        using before
    · simpa [write, role, commit, materializeScalarResult, same] using before

theorem list_get {T : Type} (xs : List T) (i : Nat) :
    listGet? xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [listGet?]
  | cons a xs ih => cases i <;> simp [listGet?, ih]

/-- The argument is used only outside the declared arena. The scheduling
    semantics asks for a total function even on absent descriptors. -/
def prepared (image : SimulationImage S)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind) : MachineState S where
  localState := fun n => (stateAt? image n).getD (fallback n)
  packetStore := initialPacketStore image
  pending := image.initialEvents
  summary := RunSummary.zero
  observedPackets := []
  departures := []
  arrivals := []
  nextOriginSeq := image.initialNextOriginSeq
  allocatedKeys := image.initialEvents.map Event.key
  emissions := []

/-- Derive every machine invariant from the static admission and initial
    role checks. In particular the packet ownership relation uses the same
    pending list as the queue loader. -/
theorem prepare (static : StaticImageWellFormed image) (roles : InitialEventsRoleCorrect image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind) :
    InitialMachine image (prepared image fallback) ∧
    Agrees image image.stateArena (prepared image fallback) := by
  obtain ⟨_, ownership, _, unique, ordered, _, _, _, keys, _, stores, reserve,
    _, _, _, _, _, _, copies⟩ := static
  have read (n : NodeDescriptor) (mem : n ∈ image.nodes) :
      stateAt? image n = some ((prepared image fallback).localState n) := by
    have bound := ownership.1 n mem
    simp [prepared, stateAt?, list_get, List.getElem?_eq_getElem bound]
  have canonical : canonicalizeEvents image.initialEvents = image.initialEvents := by
    apply canonicalPending_eq_of_perm _ ordered
    · simpa [canonicalizeEvents] using insertEvents_perm_append image.initialEvents []
    · exact canonicalPending_insertEvents _ [] (by simp [CanonicalPending]) unique
        (by simp [FreshEventKeys])
  refine ⟨⟨canonical.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun n h => ⟨read n h, rfl⟩, ⟨ordered, unique, ?_, ?_, stores.1, ?_, ?_⟩, copies⟩, ?_⟩
  · intro key member
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨n, declared, origin⟩ := (keys e mem).2
    exact ⟨by change e.key.originSeq < image.initialNextOriginSeq e.key.originNode
              rw [← origin]; exact reserve.1 n declared e mem origin.symm,
      n, declared, origin.symm⟩
  · exact fun e h => ⟨List.mem_map.mpr ⟨e, h, rfl⟩, roles e h⟩
  · exact fun n h => stores.2 n h _ (read n h)
  · simp [observedListCoherent_iff, prepared]
  · intro n h
    simpa only [stateAt?, list_get] using read n h

end DispatchProof
