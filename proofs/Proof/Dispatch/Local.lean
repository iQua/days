import Proof.Dispatch.Contracts

/-! # The partitioned slot selector

`TransitionState::new` (Scalar) stores the whole image arena and sets
`local_node = None`, so `Arena.scalar_slot` reads the image slot. The
partitioned constructor `new_local` stores one role state for one node
at slot zero and sets `local_node = Some(node)`. Here the extracted
`state_slot` maps exactly that node to slot zero and rejects every other
descriptor with `UnknownNode`, even when another node shares its state
slot or kind. The unpartitioned `Agrees` lemma is therefore never
applied to the one-slot layout. -/

namespace DispatchProof

open DaysExecutor Aeneas Aeneas.Std Result RustTime

private theorem descriptor_ext {a b : Descriptor} (i : a.id = b.id) (k : a.kind = b.kind)
    (s : a.state_slot = b.state_slot) : a = b := by
  cases a; cases b; simp_all

private theorem node_eq_self (l : Descriptor) :
    image.NodeDescriptor.Insts.CoreCmpPartialEqNodeDescriptor.eq l l = ok true := by
  simp only [image.NodeDescriptor.Insts.CoreCmpPartialEqNodeDescriptor.eq,
    event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, decide_true, ite_true, bind_ok]
  cases l.kind <;> simp [model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq]

private theorem node_eq_other {l n : Descriptor} (ne : l ≠ n) :
    image.NodeDescriptor.Insts.CoreCmpPartialEqNodeDescriptor.eq l n = ok false := by
  simp only [image.NodeDescriptor.Insts.CoreCmpPartialEqNodeDescriptor.eq,
    event.NodeId.Insts.CoreCmpPartialEqNodeId.eq]
  by_cases s : l.state_slot = n.state_slot <;> by_cases i : l.id = n.id <;> simp only [s, i,
    decide_true, decide_false, ite_true, ite_false, bind_ok, Bool.false_eq_true]
  cases lk : l.kind <;> cases nk : n.kind <;> try rfl
  all_goals exact absurd (descriptor_ext i (lk.trans nk.symm) s) ne

/-- The local node is mapped to slot zero. -/
theorem local_slot_self (l : Descriptor) :
    scalar.state_slot (some l) l = ok (.Ok 0#usize) := by
  simp [scalar.state_slot, node_eq_self]

/-- Every other descriptor is rejected, whatever its kind or slot. -/
theorem local_slot_other {l n : Descriptor} (ne : l ≠ n) :
    scalar.state_slot (some l) n = ok (.Err (.UnknownNode n.id)) := by
  simp [scalar.state_slot, node_eq_other ne]

/-- Partitioned reads: the local node reads its own state at slot zero.
    No other descriptor reaches the arena. -/
theorem LocalAgrees.read {S : StateFamily} {arena : StateArena S} {s : MachineState S}
    {l : Descriptor} (agree : LocalAgrees arena s l) (n : Descriptor) :
    (l = n ∧ ∃ slot, scalar.state_slot (some l) n = ok (.Ok slot) ∧
      (arena (descriptor n).kind)[slot.val]? = some (s.localState (descriptor n))) ∨
    (l ≠ n ∧ scalar.state_slot (some l) n = ok (.Err (.UnknownNode n.id))) := by
  by_cases same : l = n
  · subst same
    exact .inl ⟨rfl, 0#usize, local_slot_self l, agree⟩
  · exact .inr ⟨same, local_slot_other same⟩

end DispatchProof
