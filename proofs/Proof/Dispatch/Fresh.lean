import Proof.Dispatch.Course
import Proof.Time.Key

/-! # A new packet's id is not in use

`PayloadId::from_node_sequence` (`executor/src/event.rs`) makes the id
`sequence * nodes + node`, and each node takes its sequences from one counter:
a host from `next_payload_seq`, a switch from `next_origin_seq`. `Issued` says
that every live id is below the counter of its node. `Issues` is what each
arm owes, `Issued.step` proves once that every arm keeps `Issued`, and
`Issued.unused` gives `Unused`, which `Travels` asks for new packets. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily}

/-- The next sequence that a node will use for a packet id. -/
abbrev Counter (S : StateFamily) := ∀ {k : NodeKind}, RoleState S k → Nat

/-- The id that a node makes from a sequence. -/
def idOf (nodes node sequence : Nat) : Nat := sequence * nodes + node

/-- The shipped `PayloadId::from_node_sequence` returns `idOf`. -/
theorem made {node nodes sequence id : Aeneas.Std.U64}
    (run : RustTime.event.PayloadId.from_node_sequence node nodes sequence = .ok (some id)) :
    id.val = idOf nodes.val node.val sequence.val := by
  have spec := EventProof.from_node_sequence_refines node nodes sequence
  rw [run] at spec
  dsimp only at spec
  split at spec
  · obtain ⟨p, eq, value⟩ := spec
    cases Option.some.inj (Aeneas.Std.Result.ok.injEq.mp eq)
    rw [value, idOf, Nat.mul_comm, Nat.add_comm]
  · simp at spec

/-- The id was made by its node, before that node's counter. -/
def Below (image : SimulationImage S) (next : Counter S) (s : MachineState S) (p : Nat) : Prop :=
  ∀ m ∈ image.nodes, m.id = p % image.nodes.length → p / image.nodes.length < next (s.localState m)

/-- Every id that an LP holds or that is in flight has been issued. -/
structure Issued (image : SimulationImage S) (next : Counter S) (s : MachineState S) : Prop where
  held : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).wireCopies, Below image next s p
  flying : ∀ b ∈ s.pending, Arrives b → Below image next s b.payload

/-- **What each arm owes for one call** about the ids of new packets. -/
structure Issues (image : SimulationImage S) (next : Counter S) (s : MachineState S)
    (n : NodeDescriptor) (r : TransitionResult S n.kind) : Prop where
  grows : next (s.localState n) ≤ next r.nextState
  /-- Every packet that the LP holds or sends was issued before, or is one of
      this LP's ids below its new counter. -/
  own : ∀ p, (p ∈ r.nextState.wireCopies ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p) →
    Below image next s p ∨ p % image.nodes.length = n.id ∧
      p / image.nodes.length < next r.nextState

variable {image : SimulationImage S} {next : Counter S} {s : MachineState S} {n : NodeDescriptor}
  {e : Event} {r : TransitionResult S n.kind}

theorem idOf_mod {nodes node sequence : Nat} (small : node < nodes) :
    idOf nodes node sequence % nodes = node := by
  rw [idOf, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]

theorem idOf_div {nodes node sequence : Nat} (small : node < nodes) :
    idOf nodes node sequence / nodes = sequence := by
  have : 0 < nodes := by omega
  rw [idOf, Nat.mul_comm, Nat.mul_add_div this, Nat.div_eq_of_lt small, Nat.add_zero]

/-- **An id at or above the counter of its node is unused.** One call may
    issue several. -/
theorem Issued.unused (issued : Issued image next s) (member : n ∈ image.nodes)
    (small : n.id < image.nodes.length) {sequence : Nat} (above : next (s.localState n) ≤ sequence) :
    Unused image s (idOf image.nodes.length n.id sequence) := by
  have fresh : ¬Below image next s (idOf image.nodes.length n.id sequence) := by
    intro below
    have := below n member (idOf_mod small).symm
    rw [idOf_div small] at this
    exact Nat.not_lt.mpr above this
  exact ⟨fun m declared held => fresh (issued.held m declared _ held),
    fun b mem came eq => fresh (eq ▸ issued.flying b mem came)⟩

/-- **Every arm keeps `Issued`** once it has its `Issues`. -/
theorem Issued.step (issued : Issued image next s) (canonical : CanonicalPending s.pending)
    (ids : UniqueNodeIds image) (member : n ∈ image.nodes) (issues : Issues image next s n r) :
    Issued image next (materializeScalarResult image n e r s) := by
  have here : (materializeScalarResult image n e r s).localState n = r.nextState := by
    simp [materializeScalarResult]
  have away : ∀ m, m ≠ n → (materializeScalarResult image n e r s).localState m = s.localState m :=
    fun m ne => by simp [materializeScalarResult, ne]
  have keep : ∀ p, Below image next s p → Below image next (materializeScalarResult image n e r s) p := by
    intro p below m declared owner
    by_cases eq : m = n
    · subst eq; rw [here]; exact (below m declared owner).trans_le issues.grows
    · rw [away m eq]; exact below m declared owner
  have mine : ∀ p, (p ∈ r.nextState.wireCopies ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p) →
      Below image next (materializeScalarResult image n e r s) p := by
    intro p used
    rcases issues.own p used with old | ⟨owner, new⟩
    · exact keep p old
    · intro m declared owner'
      obtain rfl : m = n :=
        List.inj_on_of_nodup_map ids declared member (owner'.trans owner)
      rw [here]; exact new
  constructor
  · intro m declared p held
    by_cases eq : m = n
    · subst eq; rw [here] at held; exact mine p (.inl held)
    · rw [away m eq] at held; exact keep p (issued.held m declared p held)
  · intro b mem came
    rcases pending_after canonical b mem with child | ⟨old, _⟩
    · exact mine _ (.inr ⟨b, child, came, rfl⟩)
    · exact keep _ (issued.flying b old came)

end DispatchProof
